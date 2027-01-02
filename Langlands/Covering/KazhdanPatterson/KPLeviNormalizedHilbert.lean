import Langlands.Covering.KazhdanPatterson.KPLeviParabolicModulus
import Langlands.Covering.KazhdanPatterson.KPLeviProjectionPlace
import Langlands.BaseChange.Unitary.SimilitudeModularCharacter
import Langlands.Analysis.Local.ModularCharacterContinuity

/-! # Normalized Hilbert induction from the covered adelic Levi -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 60000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 8000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson.KPTraceCoverData
open GeneralLinear ClosedSemidirect
open NumberField IsDedekindDomain KTheory Global Covering.GenuineAutomorphic
open GlobalClassFieldTheory.Reciprocity PrimitiveAdelicHeight KPArchRadial
open _root_.MeasureTheory.Measure
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {r : ℕ} (C : KPTraceCoverData hζ (r+1) c)
  (B : BlockShape (r+1))
local notation "G" => C.datum.cocycle.Extension
local notation "q" => kpNumberFieldAdelicProjection C.datum
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace G := C.datum.adelicTopology
private local instance : IsTopologicalGroup G := C.datum.adelic_isTopologicalGroup C.levels
private local instance : T2Space (Adeles K) := adeles_t2Space K
private local instance : T2Space (AdelicGL K (r+1)) := adelicGL_t2Space K (r+1)
local notation "cov" => adelicProjection_cover C.datum C.levels C.proj
private local instance : T2Space G := (cov).t2Space
private local instance : LocallyCompactSpace G := (cov).locallyCompactSpace

open _root_.Topology Aubert.General NormalizedTwoCocycle.Extension
open scoped NNReal
local notation "P" => C.adelicParabolic B
private local instance : LocallyCompactSpace P := (C.isClosed_adelicParabolic B).locallyCompactSpace
open Langlands.Analysis
section General
variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
  (ρ : Representation ℂ (coveredLevi (kpNumberFieldAdelicProjection C.datum) B) Z)
  (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
local notation "π" => C.adelicParabolicLeviProjection B

/-- Inflation of the Levi action multiplied by the positive square root of the
parabolic modular character. -/
def normalizedInducing : ContRepresentation ℂ P Z := ⟨{
  toFun p := ((NNReal.sqrt (modularCharacter p) : ℝ) : ℂ) • boundedAction ρ hρ (π p)
  map_one' := by simp
  map_mul' p p' := by
    simp only [map_mul, NNReal.sqrt_mul, NNReal.coe_mul, Complex.ofReal_mul]
    ext z
    simp only [_root_.smul_apply, mul_apply_eq_comp, map_smul, mul_smul]
    exact smul_comm _ _ _ }⟩

theorem normalizedInducing_apply (p : P) (z : Z) :
    C.normalizedInducing B ρ hρ p z = ((NNReal.sqrt (modularCharacter p) : ℝ) : ℂ) •
      ρ (π p) z := rfl

theorem continuous_normalizedInducing (hc : ∀ z, Continuous fun m => ρ m z) (z : Z) :
    Continuous fun p => C.normalizedInducing B ρ hρ p z :=
  (Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp (NNReal.continuous_sqrt.comp
    Haar.continuous_modularCharacter_of_locallyCompact))).smul
      ((hc z).comp (C.continuous_adelicParabolicLeviProjection B))

theorem norm_normalizedInducing (p : P) (z : Z) :
    ‖C.normalizedInducing B ρ hρ p z‖ ^ 2 = (modularCharacter p : ℝ) * ‖z‖ ^ 2 := by
  rw [normalizedInducing_apply, norm_smul, hρ, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (NNReal.coe_nonneg _), ← NNReal.coe_pow, NNReal.sq_sqrt]

/-- Hilbert realization of normalized adelic induction with continuous sections. -/
def normalizedHilbertInduction : HilbertCoinduction (C.normalizedInducing B ρ hρ) :=
  C.parabolicHilbertCoinduction B _ (C.norm_normalizedInducing B ρ hρ)

theorem normalizedHilbertInduction_central (m : coveredLevi q B)
    (hm : m.val ∈ Subgroup.center G) (a : ℂ) (ha : ∀ z, ρ m z = a • z)
    (x : (C.normalizedHilbertInduction B ρ hρ).space) :
    (C.normalizedHilbertInduction B ρ hρ).action m.val x = a • x := by
  let p : P := (C.adelicTriple B).sectionM m
  have hp : modularCharacter p = 1 :=
    BaseChange.Unitary.modularCharacter_eq_one_of_forall_commute
      (fun h => Subtype.ext (Subgroup.mem_center_iff.mp hm h.val))
  apply (C.normalizedHilbertInduction B ρ hρ).central_scalar p hm a _ x
  intro z
  have he : π p = m := (C.adelicTriple B).projection_sectionM m
  rw [normalizedInducing_apply, hp, he, NNReal.sqrt_one, NNReal.coe_one, Complex.ofReal_one,
    one_smul, ha]
end General

private theorem trivial_inducing {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [LocallyCompactSpace A] (T : Triple A) {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (τ : Representation ℂ T.M Y) (p : T.P) (y : Y) (a : ℂ) (z : Y)
    (ha : a = (T.halfModulus (T.projection p) : ℂ)) (hz : z = τ (T.projection p) y) :
    a • z =
      (trivialRadicalCharacter T).inducingRepresentation τ p y := by
  rw [ha, hz, Character.inducingRepresentation, Character.covariance_apply]
  change _ = ((1 : ℂ) * (T.halfModulus (T.projection p) : ℂ)) • τ (T.projection p) y
  rw [one_mul]

variable {C B} {V : Finset (Global.FinitePlace K)}
section Matching
variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
  (D : C.LeviSectionFamily)
  (ρ : Representation ℂ (coveredLevi (kpNumberFieldAdelicProjection C.datum) D.shape) Z)
  (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (e : Z ≃ₗ[ℂ] D.space)

theorem matchesLocalInduction_normalized (hV : C.IsUniformOutside V)
    (he : ∀ v : {w // w ∉ V}, ∀ m z,
      e (ρ (C.twistedLeviEmbedding v.val D.shape m) z) = D.action v.val m (e z)) :
    MatchesLocalInduction hV D (C.normalizedInducing D.shape ρ hρ) e := by
  intro v L
  let := L.topology
  have := L.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_locallyCompactSpace
    (HeightOneSpectrum.adicAbv K v.val).Completion (r+1)
  have := L.locallyCompactSpace
  intro T p
  refine ⟨C.twistedParabolicEmbedding D.shape v.val p, rfl, ?_⟩
  intro z
  have hδ := C.sqrt_modularCharacter_twistedParabolicEmbedding D.shape v.val L p
  have hπ := C.adelicParabolicLeviProjection_twistedParabolicEmbedding D.shape v.val L p
  have hm := (congrArg (fun m => e (ρ m z)) hπ).trans (he v (T.projection p) z)
  let p₀ := C.twistedParabolicEmbedding D.shape v.val p
  let a := ((NNReal.sqrt (modularCharacter p₀) : ℝ) : ℂ)
  let y := ρ (C.adelicParabolicLeviProjection D.shape p₀) z
  have hh := trivial_inducing T (D.action v.val) p (e z) a (e y) hδ hm
  exact (map_smul e a y).trans hh
end Matching

end Langlands.KazhdanPatterson.KPTraceCoverData
