import Langlands.Shimura.Unitary.KottwitzAmbientWeight
import Langlands.Shimura.Unitary.KottwitzCocharacterWeights
import Langlands.BaseChange.Unitary.SimilitudeNormComparison
import Langlands.Shimura.Unitary.UnitaryRegularFundamentalLemmaOfCoreProof

/-! # The common multiplier Satake identity in relative coordinates -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.BaseChange Langlands.BaseChange.Unitary Langlands.Global
open Langlands.Global.AdelicFunctoriality
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension
open scoped WithZero

open MeasureTheory Langlands.TraceFormula Langlands.HarmonicAnalysis
open Langlands.Shimura.UnitaryFundamentalLemma
set_option linter.unusedSectionVars false
attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace
namespace Langlands.Shimura.KottwitzLocal.RelativeCM
open RelativeProduct Langlands.Hecke.TestFunction
attribute [local instance] scF scL haarF haarL
open Langlands.GeneralLinear Langlands.GeneralLinear.BruhatNormalForm
open private weight_out from Langlands.Shimura.Unitary.UnitaryRegularFundamentalLemmaOfCoreProof
section Weight
variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (d : UnramifiedSimilitudeDatum F n)

/-- The diagonal weight on the image of the base torus inside the upper group. -/
def imageWeight (χ : d.base.UnramifiedCharacter) : d.upper.G → ℂ :=
  Function.extend (fun t : d.base.T => d.baseChange t.val) (d.base.diagonalWeight χ) (fun _ => 0)

private theorem imageWeight_apply (χ : d.base.UnramifiedCharacter) (t : d.base.T) :
    imageWeight d χ (d.baseChange t.val) = d.base.diagonalWeight χ t :=
  (d.baseChange_injective.comp Subtype.val_injective).extend_apply _ _ _

private theorem imageWeight_upper (χ : d.base.UnramifiedCharacter) (t u : d.upper.G)
    (ht : t ∈ d.upper.T) (hu : u ∈ d.upper.N) :
    d.upper.satakeWeight (d.normCharacter χ) (t * u) = imageWeight d χ (d.norm t) := by
  have h2 : IsUnit (2 : d.extension.L) := by
    have h := (IsUnit.mk0 (2 : F) two_ne_zero).map (algebraMap F d.extension.L)
    rwa [map_ofNat] at h
  refine (d.upper.satakeWeight_torus_radical h2 _ ⟨t,ht⟩ ⟨u,hu⟩).trans ?_
  rw [d.diagonalWeight_norm, ← imageWeight_apply, d.baseChange_torusNorm]

private theorem imageWeight_base (χ : d.base.UnramifiedCharacter) (t u : d.base.G)
    (ht : d.baseChange t ∈ d.upper.T) (hu : d.baseChange u ∈ d.upper.N) :
    d.base.satakeWeight χ (t * u) = imageWeight d χ (d.baseChange t) := by
  have ht' := d.mem_T_of_baseChange_mem ht
  have hu' : u ∈ d.base.N := by
    rw [SimilitudeModel.N, Subgroup.mem_comap, mem_upperUnipotent_iff] at hu ⊢
    constructor
    · intro i j h
      apply d.coefficientExtend_closed.injective
      rw [map_zero]
      exact hu.1 i j h
    · intro i
      apply d.coefficientExtend_closed.injective
      rw [map_one]
      exact hu.2 i
  exact (d.base.satakeWeight_torus_radical (IsUnit.mk0 _ two_ne_zero) χ ⟨t,ht'⟩ ⟨u,hu'⟩).trans
    (imageWeight_apply d χ ⟨t,ht'⟩).symm
end Weight

open KottwitzUnramified KottwitzDual
attribute [local instance] splitGeometricBaseAlgebra FrobeniusExtension.scalarAlgebra

universe u v t
variable {E : Type u} {K : Type v} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] {p l : ℕ} [Fact p.Prime]

local notation "P" => rationalPrimePlace p
local notation "V" => FinitePlacesAbove E P
local notation "W" => fun i : V => FinitePlacesAbove K (Subtype.val i)
local notation "Ev" => fun i : V => adicCompletion E (Subtype.val i)

attribute [local instance] cmCharZero cmValRel cmLocal
private local instance : CharZero (BaseField p) := Algebra.charZero_of_charZero ℚ _
private local instance : ValuativeRel (BaseField p) := FiniteCompletion.valuativeRel (rationalPrimePlace p)
private local instance : IsNonarchimedeanLocalField (BaseField p) :=
  FiniteCompletion.isNonarchimedeanLocalField (rationalPrimePlace p)
private local instance (G : PadicField.{t} p) : CharZero G.Carrier := Algebra.charZero_of_charZero (Padic p) _
private local instance : Algebra ℚ (BaseField p) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ (rationalPrimePlace p)

attribute [local instance] liesOverPrime fibreTower
local notation "ChartPlaces" => FinitePlacesAbove K P
universe a
variable {A : Type a} [Ring A] [Algebra K A] [Algebra E A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {σ : SecondKindInvolution E K A} {n : ℕ} [NeZero n]
    (c : UnramifiedChart σ (rationalPrimePlace p) n)
    (hp : IsUnramifiedAt (rationalPrimePlace p) K) (D : FrobeniusExtension.{t} p l)

local notation "R" => chart E n hp D
local notation "L" => D.scalarCoordinates.L
local notation "U" => D.field.Carrier
private local instance scalarTower : IsScalarTower ℚ (BaseField p) (U) :=
  IsScalarTower.of_algebraMap_eq' D.baseMap.comp_algebraMap.symm

attribute [local instance] completionModule FrobeniusExtension.upperScalarModule
  FrobeniusExtension.tensorReduced' FrobeniusExtension.tensorArtinian'

private local instance extensionTopology : TopologicalSpace (U) := D.localData.topology
private local instance extensionValuation : ValuativeRel (U) := D.localData.valuativeRel
private local instance extensionLocal : IsNonarchimedeanLocalField (U) := D.localData.localField

variable [Module.Finite ℚ A]
variable [IsScalarTower E K A] {θ : ℂ →+* PadicAlgCl p}
  (X : UnramifiedExtensionDatum.{u,v,a,t} c θ l)

local notation "D'" => X.extension
local notation "R'" => chart E n hp X.extension
local notation "e₀" => baseEquivalence c hp X.extension
local notation "eₑ" => upperEquivalence c hp X.extension
local notation "G" => LocalPoints σ P
local notation "idG" => MonoidHom.id G
open scoped Classical
local notation "d" => SimilitudeChartDatum.relative (R')
local notation "e" => X.extension.embedding.restrictScalars ℚ
local notation "C" => X.geometric
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}

private theorem entry_zero (x : X.ExtensionPoints) (j k : Fin n)
    (hx : ∀ r, pointMatrices C (e) x r j k = 0) (i : V) :
    (d i).upper.linearMatrix (((eₑ) x).val i) j k = 0 := by
  have he : (fun i w => upperMatrix c hp X.extension x.val.1.val i w j k) =
      (0 : ∀ i, (d i).upper.M) := by
    apply geometricEvaluation_injective hp X.extension C
    funext r
    exact (geometricEvaluation_entry hp X.extension C r x.val.1.val j k).trans
      ((hx r).trans (map_zero (geometricEvaluation hp X.extension C r)).symm)
  exact congrFun he i

private theorem upper_diagonal {a : Cocharacter E n} {t : X.ExtensionPoints}
    (ht : IsCocharacterPoint hΦ C (e) a t) (i : V) :
    ((eₑ) t).val i ∈ (d i).upper.T := by
  apply ((d i).upper.mem_T_iff _).mpr
  intro j k hjk
  exact entry_zero c hp X t j k (fun r => by
    rw [cocharacterPoint_coordinates hΦ C (e) ht, Matrix.diagonal_apply_ne _ hjk]) i

private theorem upper_unipotent {u : X.ExtensionPoints} (hu : IsUpperUnipotent C (e) u) (i : V) :
    ((eₑ) u).val i ∈ (d i).upper.N := by
  rw [SimilitudeModel.N, Subgroup.mem_comap, mem_upperUnipotent_iff]
  refine ⟨fun j k h => entry_zero c hp X u j k (fun r => hu.2.2 r j k h) i, fun j => ?_⟩
  have he : (fun i w => upperMatrix c hp X.extension u.val.1.val i w j j) =
      (1 : ∀ i, (d i).upper.M) := by
    apply geometricEvaluation_injective hp X.extension C
    funext r
    exact (geometricEvaluation_entry hp X.extension C r u.val.1.val j j).trans
      ((hu.2.1 r j).trans (map_one (geometricEvaluation hp X.extension C r)).symm)
  exact congrFun he i

private theorem extended_matrices (x : G) : pointMatrices C (e) (extendPoint X.extension x) =
    pointMatrices C (baseEmbedding p) x := by
  have hb : (e).comp X.extension.baseMap = baseEmbedding p :=
    AlgHom.ext fun s => X.extension.embedding.commutes (baseFieldEquiv p s)
  change (C).coordinates (AlgebraInvolution.changeCoefficients (e)
    (AlgebraInvolution.changeCoefficients X.extension.baseMap (x.1.1 : BaseField p ⊗[ℚ] A))) = _
  rw [← AlgHom.comp_apply, ← AlgebraInvolution.changeCoefficients_comp, hb]
  rfl

private theorem base_diagonal {a : Cocharacter E n} {t : G}
    (ht : IsCocharacterPoint hΦ C (baseEmbedding p) a t) (i : V) :
    (d i).baseChange (((e₀) t).val i) ∈ (d i).upper.T := by
  rw [← extension_component]
  apply ((d i).upper.mem_T_iff _).mpr
  intro j k hjk
  exact entry_zero c hp X _ j k (fun r => by
    rw [extended_matrices, cocharacterPoint_coordinates hΦ C (baseEmbedding p) ht,
      Matrix.diagonal_apply_ne _ hjk]) i

private theorem base_unipotent {u : G} (hu : IsUpperUnipotent C (baseEmbedding p) u) (i : V) :
    (d i).baseChange (((e₀) u).val i) ∈ (d i).upper.N := by
  rw [← extension_component]
  apply upper_unipotent
  refine ⟨?_, ?_, ?_⟩
  · change Units.map X.extension.baseMap.toMonoidHom
      (AlgebraInvolution.Points.multiplier σ.rationalInvolution (BaseField p) u) = 1
    rw [hu.1, map_one]
  · rw [extended_matrices]; exact hu.2.1
  · rw [extended_matrices]; exact hu.2.2

/-- The Kottwitz Satake pushforward gives the normalized relative weighted sums. -/
theorem relative_weighted (B : X.SphericalBaseChange hΦ)
    (φ : LevelHecke.LevelHeckeAlgebra ℚ X.extensionSubgroup) :
    WeightedIdentity (R') .common (e₀) (eₑ) (B.hom φ) φ := by
  intro χ
  let w (x : X.ExtensionPoints) := ∏ i : V, imageWeight (d i) (χ i) (((eₑ) x).val i)
  let Wt := X.cocharacterWeight hΦ w
  refine Eq.trans ?_ ((UnramifiedExtensionDatum.SphericalBaseChange.sum_weight X B φ Wt).trans ?_)
  · apply Finset.sum_congr rfl
    intro q _
    apply congrArg (_ * ·)
    obtain ⟨t,u,ht,hu,hq⟩ := (B.baseIwasawa.exponent_spec q _).mp rfl
    refine (weight_out (e₀) (baseEquivalence_level c hp X.extension) _
      (productWeight_right _ χ) q t u hq).trans ?_
    refine Eq.trans ?_ (X.cocharacterWeight_base w ht).symm
    apply Finset.prod_congr rfl
    intro i _
    refine (imageWeight_base (d i) (χ i) (((e₀) t).val i) (((e₀) u).val i)
      (base_diagonal c hp X ht i) (base_unipotent c hp X hu i)).trans ?_
    exact congrArg (imageWeight (d i) (χ i)) (extension_component c hp X.extension t i).symm
  · symm
    apply Finset.sum_congr rfl
    intro q _
    apply congrArg (_ * ·)
    obtain ⟨t,u,ht,hu,hq⟩ := (B.extensionIwasawa.exponent_spec q _).mp rfl
    let χ' := fun i => (d i).normCharacter (χ i)
    refine (weight_out (eₑ) (upperEquivalence_level hp X.extension C) _
      (productWeight_right _ χ') q t u hq).trans ?_
    refine Eq.trans ?_ (X.cocharacterWeight_norm w ht).symm
    apply Finset.prod_congr rfl
    intro i _
    refine (imageWeight_upper (d i) (χ i) (((eₑ) t).val i) (((eₑ) u).val i)
      (upper_diagonal c hp X ht i) (upper_unipotent c hp X hu i)).trans ?_
    exact congrArg (imageWeight (d i) (χ i)) (norm_component c hp X t i).symm

end Langlands.Shimura.KottwitzLocal.RelativeCM
