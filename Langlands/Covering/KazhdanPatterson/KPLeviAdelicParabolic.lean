import Langlands.Covering.KazhdanPatterson.KPLeviHilbertCoinduction
import Langlands.Global.AdelicGLIwasawa
import Langlands.Group.GL.TriangularParabolic

/-! # Compact factorization for the covered adelic parabolic -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 480000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson.KPTraceCoverData
open GeneralLinear NumberField IsDedekindDomain KTheory Global Covering.GenuineAutomorphic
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

/-- The full preimage of a standard adelic parabolic. -/
def adelicParabolic : Subgroup G := (B.parabolic (Adeles K)).comap q

/-- The full preimage of the standard adelic compact. -/
def adelicStandardCompact : Subgroup G := (standardCompact K (r+1)).comap q
local notation "P" => C.adelicParabolic B
local notation "U" => C.adelicStandardCompact

theorem isClosed_adelicParabolic : IsClosed (P : Set G) :=
  (B.isClosed_parabolic _).preimage (cov).isLocalHomeomorph.continuous

theorem isCompact_adelicStandardCompact : IsCompact (U : Set G) :=
  (cov).isProperMap.isCompact_preimage (isCompact_standardCompact K (r+1))

theorem adelicParabolic_iwasawa :
    Function.Surjective fun a : P × U => (a.1 : G) * (a.2 : G) := by
  intro g
  obtain ⟨β,κ,he,hβ,hκ⟩ := exists_isStandardIwasawaFactorization K (r+1) (q g)
  obtain ⟨k,hk⟩ := (cov).surjective κ
  have hp : g * k⁻¹ ∈ P := by
    change q (g * k⁻¹) ∈ B.parabolic (Adeles K)
    rw [map_mul, map_inv, he, hk, mul_inv_cancel_right]
    exact B.upperTriangularSubgroup_le_parabolic _ hβ
  have hu : k ∈ U := by
    change q k ∈ standardCompact K (r+1)
    rwa [hk]
  exact ⟨(⟨g * k⁻¹,hp⟩,⟨k,hu⟩), inv_mul_cancel_right g k⟩

private local instance : LocallyCompactSpace P := (C.isClosed_adelicParabolic B).locallyCompactSpace

/-- A Hilbert realization on the covered adelic parabolic given the modular norm law. -/
def parabolicHilbertCoinduction {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    (σ : ContRepresentation ℂ P Z)
    (hmod : ∀ (p : P) (z : Z), ‖σ p z‖ ^ 2 = (modularCharacter p : ℝ) * ‖z‖ ^ 2) :
    HilbertCoinduction σ :=
  hilbertCoinduction σ (C.isClosed_adelicParabolic B) C.isCompact_adelicStandardCompact
    (C.adelicParabolic_iwasawa B) hmod

variable (v : Global.FinitePlace K)
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "L" => (B.parabolic (HeightOneSpectrum.adicAbv K v).Completion).comap
  (NormalizedTwoCocycle.Extension.projection σ)

/-- A twisted local parabolic maps into the adelic parabolic at the same block shape. -/
def twistedParabolicEmbedding : L →* P :=
  ((C.twistedEmbedding v).comp (L).subtype).codRestrict _ (by
    intro x
    change q (C.twistedEmbedding v x.val) ∈ B.parabolic (Adeles K)
    apply (B.mem_parabolic_iff _ _).mpr
    intro i j a b hij
    apply kpAdele_ext
    intro w
    rw [← kpAdelicGLEval_apply_val, kpAdelicGLEval_kpNumberFieldAdelicProjection, map_zero]
    apply (B.mem_parabolic_iff _ _).mp _ i j a b hij
    by_cases hw : w = Sum.inl v
    · subst w
      rw [twistedEmbedding_right_self]
      exact x.property
    · rw [twistedEmbedding_right_of_ne _ v _ hw]
      exact one_mem _)

end Langlands.KazhdanPatterson.KPTraceCoverData
