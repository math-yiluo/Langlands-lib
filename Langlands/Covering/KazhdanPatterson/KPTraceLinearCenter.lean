import Langlands.Covering.KazhdanPatterson.KPTraceSplitRational
import Langlands.Covering.KazhdanPatterson.KPTraceRationalAverage
import Langlands.BaseChange.CentralTestNorm

/-! # The norm-one scalar center and its characters -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.TraceFormula NumberField
open GeneralLinear (scalar)

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "H" => AdelicGL.determinantNormOne K r
local notation "Z" => Subgroup.center H
local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "ι" => kpTraceNormOneEmbedding K r
local notation "I" => NormOneIdeleClass.normOneIdeles K

variable (K) in
/-- The center in determinant norm one, parametrized by ideles of norm one. -/
def kpTraceNormOneCenter (hr : 0 < r) :
    NormOneIdeleClass.normOneIdeles K ≃ₜ* Subgroup.center (AdelicGL.determinantNormOne K r) := by
  let j := (kpTraceNormalizedScalar K hr.ne').toMonoidHom.comp (I).subtype
  have hj (a : I) : (j a).val = AdelicGL.scalar K r a.val :=
    kpTraceNormalizedScalar_val hr.ne' _ a.property
  have hz (a : I) : j a ∈ Z := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, hj]
    exact (AdelicGL.scalar_commute K r _ _).symm.eq
  let e := j.codRestrict Z hz
  have hi : Function.Injective e := by
    intro a b hab
    have he : (j a).val = (j b).val := congrArg (fun z : Z => z.val.val) hab
    rw [hj, hj] at he
    exact Subtype.ext ((GeneralLinear.scalarEmbedding hr).injective he)
  have hs : Function.Surjective e := by
    intro z
    obtain ⟨a, ha, he⟩ := kpTrace_normOne_center_scalar hr.ne' z.val z.property
    exact ⟨⟨a, ha⟩, Subtype.ext (Subtype.ext ((hj ⟨a, ha⟩).trans he))⟩
  let E := MulEquiv.ofBijective e ⟨hi, hs⟩
  refine { E with
    continuous_toFun := ((kpTraceNormalizedScalar K hr.ne').continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := ?_ }
  apply continuous_induced_rng.mpr
  have hemb : _root_.Topology.IsEmbedding (GeneralLinear.scalar (R := Adeles K) (n := r)) :=
    _root_.Topology.IsEmbedding.subtypeVal.comp
      (GeneralLinear.scalarCenterContinuousEquiv hr).toHomeomorph.isEmbedding
  apply hemb.continuous_iff.mpr
  have he : (fun z : Z => AdelicGL.scalar K r (E.symm z).val) = fun z : Z => z.val.val := by
    funext z
    exact (hj (E.symm z)).symm.trans (congrArg (fun y : Z => y.val.val) (E.apply_symm_apply z))
  exact Continuous.congr (continuous_subtype_val.comp continuous_subtype_val) (fun z => (congrFun he z).symm)

theorem kpTraceNormOneCenter_val (hr : 0 < r) (a : I) :
    (kpTraceNormOneCenter K hr a).val.val = AdelicGL.scalar K r a.val :=
  kpTraceNormalizedScalar_val hr.ne' _ a.property

theorem kpTraceNormOneCenter_symm (hr : 0 < r) (z : Z) :
    AdelicGL.scalar K r ((kpTraceNormOneCenter K hr).symm z).val = z.val.val := by
  rw [← kpTraceNormOneCenter_val hr, ContinuousMulEquiv.apply_symm_apply]

/-- Restrict an idele character to the norm-one scalar center. -/
def kpTraceLinearCharacter (hr : 0 < r) (χ : Ideles K →* ℂˣ) : Z →* ℂˣ :=
  χ.comp ((I).subtype.comp (kpTraceNormOneCenter K hr).symm.toMulEquiv.toMonoidHom)

theorem kpTraceLinearCharacter_continuous (hr : 0 < r) {χ : Ideles K →* ℂˣ} (hc : Continuous χ) :
    Continuous (kpTraceLinearCharacter hr χ) :=
  hc.comp (continuous_subtype_val.comp (kpTraceNormOneCenter K hr).symm.continuous)

theorem kpTraceLinearCharacter_apply (hr : 0 < r) (χ : Ideles K →* ℂˣ) (z : Z)
    {a : Ideles K} (ha : AdelicGL.scalar K r a = z.val.val) : kpTraceLinearCharacter hr χ z = χ a :=
  congrArg χ ((GeneralLinear.scalarEmbedding hr).injective ((kpTraceNormOneCenter_symm hr z).trans ha.symm))

theorem kpTraceLinearCharacter_trivial (hr : 0 < r) {χ : Ideles K →* ℂˣ}
    (ht : ∀ a : Kˣ, χ (diagonalUnits K a) = 1) (z : Z) (hz : z.val ∈ Δ) :
    kpTraceLinearCharacter hr χ z = 1 := by
  let e := kpTraceRationalScalarEquiv Δ ι ⊤ hr kpTraceNormOneEmbedding_injective
    kpTraceNormOneEmbedding_range (fun a => iff_of_true (Subgroup.mem_top _) (kpTraceNormOneEmbedding_center a))
  obtain ⟨a, ha⟩ := e.surjective ⟨z, hz⟩
  have he : ι (scalar a.val) = z.val := congrArg (fun y : (Δ).subgroupOf Z => y.val.val) ha
  exact (kpTraceLinearCharacter_apply hr χ z ((kpTraceNormOneEmbedding_scalar a.val).symm.trans
    (congrArg Subtype.val he))).trans (ht a.val)

end Langlands.KazhdanPatterson
