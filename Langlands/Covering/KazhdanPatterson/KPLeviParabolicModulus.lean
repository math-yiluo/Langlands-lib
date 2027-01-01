import Langlands.Covering.KazhdanPatterson.KPLeviAdelicParabolic
import Langlands.Covering.KazhdanPatterson.CoverNormalizedInductionUnitarity
import Langlands.Analysis.Local.ProductModularCharacter

/-! # Restriction of the adelic modular character to a covered local parabolic -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 480000
set_option maxRecDepth 8192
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
variable (v : Global.FinitePlace K)
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "hn" => kpFinitePlace_natCast_ne_zero (n := n) v
local notation "L" => (B.parabolic Fv).comap (projection σ)
local notation "j" => C.twistedParabolicEmbedding B v

private theorem twistedEmbedding_mem_parabolic (x : (σ).Extension)
    (hx : C.twistedEmbedding v x ∈ P) : x ∈ L := by
  change q (C.twistedEmbedding v x) ∈ B.parabolic (Adeles K) at hx
  change x.right ∈ B.parabolic Fv
  rw [← C.twistedEmbedding_right_self v x, ← kpAdelicGLEval_kpNumberFieldAdelicProjection]
  apply (B.mem_parabolic_iff _ _).mpr
  intro i k a b h
  rw [kpAdelicGLEval_apply_val,(B.mem_parabolic_iff _ _).mp hx i k a b h,map_zero]
  rfl

theorem normal_twistedParabolicEmbedding : (j).range.Normal := by
  constructor
  rintro _ ⟨x,rfl⟩ g
  obtain ⟨z,hz,y,hy⟩ := C.twistedEmbedding_factor v g.val
  let t := y * x.val * y⁻¹
  have he : C.twistedEmbedding v t = (g * j x * g⁻¹).val := by
    change _ = g.val * C.twistedEmbedding v x.val * g.val⁻¹
    rw [hy, mul_inv_rev, mul_assoc z, ← mul_assoc _ _ (z⁻¹), mul_assoc z _ _]
    have ht : C.twistedEmbedding v t =
        C.twistedEmbedding v y * C.twistedEmbedding v x.val * (C.twistedEmbedding v y)⁻¹ := by
      unfold t; rw [map_mul, map_mul, map_inv]
    rw [← ht, (hz t).eq,
      mul_assoc, mul_inv_cancel, mul_one]
  have ht : t ∈ L := C.twistedEmbedding_mem_parabolic B v t (he.symm ▸ (g * j x * g⁻¹).property)
  exact ⟨⟨t,ht⟩,Subtype.ext he⟩

variable (D : LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ)))

theorem isClosedEmbedding_twistedParabolicEmbedding :
    letI := D.topology
    IsClosedEmbedding (j) := by
  let := D.topology
  let T := kpParabolicTriple σ D hn B
  have hi : Function.Injective (j) := by
    intro a b h
    have h' : C.twistedEmbedding v a.val = C.twistedEmbedding v b.val := congrArg Subtype.val h
    unfold twistedEmbedding at h'
    rw [C.traceLocalEquiv_embedding, C.traceLocalEquiv_embedding] at h'
    classical
    exact Subtype.ext ((C.traceLocalEquiv v).injective (C.datum.localEmbedding_injective _ h'))
  have hj : Continuous (j) :=
    ((C.continuous_twistedEmbedding v D).comp continuous_subtype_val).subtype_mk _
  have he : Continuous (kpAdelicGLEval (r+1) (.inl v)) := by
    have hc := (RestrictedProduct.continuous_eval (Sum.inl v)).comp
      (kpNumberFieldAdelicLinearHomeomorph (K := K) 1 (r+1)).symm.continuous
    exact hc.congr fun g => kpNumberFieldAdelicLinearHomeomorph_symm_apply 1 (r+1) _ g
  let f (x : P) := kpAdelicGLEval (r+1) (.inl v) (q x.val)
  have hf : Continuous f := he.comp ((cov).isLocalHomeomorph.continuous.comp continuous_subtype_val)
  have hp : IsProperMap (f ∘ (j)) := by
    have eq : f ∘ (j) = (projection σ) ∘ (Subtype.val : L → (σ).Extension) := by
      funext a
      change kpAdelicGLEval (r+1) (.inl v) (q (C.twistedEmbedding v a.val)) = _
      rw [kpAdelicGLEval_kpNumberFieldAdelicProjection, twistedEmbedding_right_self]
      rfl
    rw [eq]
    exact (isProperMap_projection σ D hn).comp T.closed_P.isClosedEmbedding_subtypeVal.isProperMap
  exact .of_continuous_injective_isClosedMap hj hi (isProperMap_of_comp_of_t2 hj hf hp).isClosedMap

/-- The local covered parabolic as a closed normal subgroup of the adelic parabolic. -/
def twistedParabolicEquiv :
    letI := D.topology
    L ≃ₜ* (j).range := by
  letI := D.topology
  have he := C.isClosedEmbedding_twistedParabolicEmbedding B v D
  exact { MonoidHom.ofInjective he.injective with
    continuous_toFun := he.continuous.subtype_mk _
    continuous_invFun := he.isEmbedding.continuous_iff.mpr
      (continuous_subtype_val.congr fun x => (MonoidHom.apply_ofInjective_symm he.injective x).symm) }

local notation "T" => kpParabolicTriple σ D hn B

theorem modularCharacter_twistedParabolicEmbedding :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
    letI := D.locallyCompactSpace
    letI := (T).closed_P.locallyCompactSpace
    ∀ p : (T).P, modularCharacter (j p) = modularCharacter p := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
  have := D.locallyCompactSpace
  have : LocallyCompactSpace L := (T).closed_P.locallyCompactSpace
  have := C.normal_twistedParabolicEmbedding B v
  exact QuotientIntegration.modularCharacter_subgroupEquiv (j).range
    (C.isClosedEmbedding_twistedParabolicEmbedding B v D).isClosed_range
    (C.twistedParabolicEquiv B v D)

theorem sqrt_modularCharacter_twistedParabolicEmbedding :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
    letI := D.locallyCompactSpace
    ∀ p : (T).P, ((NNReal.sqrt (modularCharacter (j p)) : ℝ) : ℂ) =
      ((T).halfModulus ((T).projection p) : ℂ) := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
  have := D.locallyCompactSpace
  have := (T).closed_P.locallyCompactSpace
  have := LocalFieldTopology.generalLinear_nonarchimedean Fv (r+1)
  have := D.nonarchimedeanGroup
  have hU := isUnimodularModulus_of_isLimitOfCompactSubgroups (T).U (T).closed_U
    (isLimitOfCompactSubgroups_kpRadical σ D hn B)
  intro p
  rw [C.modularCharacter_twistedParabolicEmbedding B v D, kpParabolic_modularCharacter_eq σ D hn B]
  rw [← (T).semidirectProjection_eq]
  exact congrArg (fun a : ℂˣ => (a : ℂ)) (DFunLike.congr_fun
    (closedHalfCharacter_eq_comp_projection (T).isSemidirectDecomposition (T).closed_U hU) p)

end Langlands.KazhdanPatterson.KPTraceCoverData
