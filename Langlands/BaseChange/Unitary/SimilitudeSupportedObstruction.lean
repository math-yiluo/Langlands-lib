import Langlands.BaseChange.Unitary.SimilitudePlaceObstruction

/-! # The obstruction of a change at one finite place -/

noncomputable section

open NumberField Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.AdelicFunctoriality
open scoped TensorProduct NumberField NumberField.LiesOver

namespace Langlands.BaseChange.Unitary.SimilitudeTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k K P : Type} [Field k] [NumberField k] [Field K] [NumberField K]
  [Field P] [NumberField P] [Algebra k K] [Algebra K P] [FiniteDimensional k K]
  [FiniteDimensional K P]

local notation "V" => Langlands.Global.FinitePlace k
local notation "ea" => normQuotientEquivAdelic k K P
local notation "el[" v "]" => normQuotientEquivLocal k K P (FiniteCompletion k v)
local notation "loc[" v "]" => normQuotientMap (K := K) (P := P) (adeleProjection k v)

omit [FiniteDimensional k K] in
open scoped AdelicFunctoriality.FiniteExtension in
theorem tensor_eq_one_away {v : V} {u : Ideles K} (h : IsSimilitudeIdeleAt k K v u)
    (w : Place k) (hw : w ≠ .inr v) :
    fixedMap K (adeleProjection k w) ((numberFieldAdeleTensorEquiv k K).symm u.val) = 1 := by
  let z := (numberFieldAdeleTensorEquiv k K).symm u.val
  have hz : numberFieldAdeleTensorMap k K z = u.val :=
    (numberFieldAdeleTensorEquiv k K).apply_symm_apply _
  cases w with
  | inl p =>
    apply (Algebra.TensorProduct.comm k K p.Completion).injective
    apply (infiniteTensorEquiv (L := K) p).injective
    rw [map_one, map_one]
    funext q
    exact (infiniteTensorEvaluation k K p z q).trans
      (by rw [hz]; exact congrArg Units.val (h.1 q.val))
  | inr p =>
    apply (Algebra.TensorProduct.comm k K (FiniteCompletion k p)).injective
    apply ((completedTensorComparison k K).1 p).injective
    rw [map_one, map_one]
    funext q
    have hq : q.val.under (𝓞 k) ≠ v := fun e =>
      hw (congrArg Sum.inr ((finitePlacesAbove_under p q).symm.trans e))
    exact (finiteTensorEvaluation k K p z q).trans
      (by rw [hz]; exact congrArg Units.val (h.2 q.val hq))

omit [FiniteDimensional k K] in
theorem normQuotientMap_eq_one_away (P : Type) [Field P] [NumberField P] [Algebra K P]
    [FiniteDimensional K P] {v : V} {u : Ideles K} (h : IsSimilitudeIdeleAt k K v u)
    (w : Place k) (hw : w ≠ .inr v) :
    loc[w] ((ea).symm (QuotientGroup.mk u)) = 1 := by
  let z := Units.map (numberFieldAdeleTensorEquiv k K).symm.toMonoidHom u
  have hu : (ea).symm (QuotientGroup.mk u) = QuotientGroup.mk z := by
    apply (ea).injective
    rw [MulEquiv.apply_symm_apply]
    exact congrArg QuotientGroup.mk (Units.ext ((numberFieldAdeleTensorEquiv k K).apply_symm_apply u.val).symm)
  rw [hu]
  have he : Units.map (fixedMap K (adeleProjection k w)).toMonoidHom z = 1 :=
    Units.ext (tensor_eq_one_away h w hw)
  unfold normQuotientMap
  rw [QuotientGroup.map_mk, he, QuotientGroup.mk_one]

variable {M : Type} [Field M] [NumberField M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  {n l : ℕ} (a : SimilitudeNormCohomologyMaps k K P M n l)

include a in
theorem obstruction_mul_of_supported_change {v : V} {u : Ideles K}
    (hu : IsSimilitudeIdeleAt k K v u) (c d : NormQuotient k K P (Adeles k))
    (haway : ∀ w : Place k, w ≠ .inr v → loc[w] c = loc[w] d)
    (hv : el[v] (loc[.inr v] d) = QuotientGroup.mk (similitudeFiniteIdeleCoordinate k K v u) *
      el[v] (loc[.inr v] c)) :
    normObstructionQuotient k K P (ea d) = similitudeObstructionOfIdele k K P u *
      normObstructionQuotient k K P (ea c) := by
  let e := (ea).symm (QuotientGroup.mk u)
  have h : ∀ w : Place k, loc[w] d = loc[w] (e * c) := by
    intro w
    rw [map_mul]
    by_cases hw : w = .inr v
    · subst w
      apply (el[v]).injective
      rw [map_mul, hv, show el[v] (loc[.inr v] e) = _ from normQuotientMap_adelic_finite k K P v u]
    · rw [show loc[w] e = 1 from normQuotientMap_eq_one_away P hu w hw]
      exact (haway w hw).symm.trans (one_mul (loc[w] c)).symm
  rw [obstruction_eq_of_local a d _ h, map_mul, map_mul, show ea e = _ from (ea).apply_symm_apply _,
    normObstructionQuotient_mk]

end Langlands.BaseChange.Unitary.SimilitudeTorus
