import Langlands.Covering.KazhdanPatterson.KPTraceLevelCorrection
import Langlands.Covering.KazhdanPatterson.KPTracePlaceMatch
import Langlands.Covering.KazhdanPatterson.KPTraceInsertionWord

/-! # Changes of local coordinates fixing the determinant power subgroup -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory GeneralLinear
open NormalizedTwoCocycle.Extension (projection inl projection_inl)
open Subgroup (center)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

/-- Pulling a word of convolutions back along a homomorphism. -/
theorem kpTraceInsertWord.comp_hom {Y Z W : Type*} [Group Y] [Group Z]
    {X : W → Type*} [∀ w, MeasurableSpace (X w)] (ν : ∀ w, Measure (X w))
    (e : Y →* Z) (j : ∀ w, X w → Y) (b : ∀ w, X w → ℂ) (l : List W) (u : Z → ℂ) :
    kpTraceInsertWord ν (fun w => e ∘ j w) b l u ∘ e = kpTraceInsertWord ν j b l (u ∘ e) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [kpTraceInsertWord, List.foldr_cons] at *
    rw [← ih]
    funext y
    simp only [Function.comp_apply, kpTraceInsert, map_mul, map_inv]

variable {F : Type} [Field F] {r n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
set_option quotPrecheck false
local notation "E" => σ.Extension

/-- A change of coordinates over the identity which is pointwise the identity
on the preimage of the determinant power subgroup. -/
def PreservesPowerCoordinates (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (e : σ.Extension ≃* σ.Extension) : Prop :=
  (∀ x, projection σ (e x) = projection σ x) ∧ ∀ x ∈ determinantPowerPreimage σ n, e x = x

variable {e : σ.Extension ≃* σ.Extension}

theorem PreservesPowerCoordinates.over_pow (h : PreservesPowerCoordinates σ e)
    {x : E} {y : GeneralLinear r F} (hx : projection σ x = y ^ n) : e x = x := by
  apply h.2
  change determinant (projection σ x) ∈ (powMonoidHom (α := Fˣ) n).range
  rw [hx, map_pow]
  exact ⟨_,rfl⟩

theorem PreservesPowerCoordinates.coeff (h : PreservesPowerCoordinates σ e) (a : rootsOfUnity n F) :
    e (inl σ a) = inl σ a :=
  h.over_pow ((projection_inl σ a).trans (one_pow n).symm)

theorem PreservesPowerCoordinates.scalar (h : PreservesPowerCoordinates σ e) (a : Fˣ) :
    e (scalarPowerLift σ n a) = scalarPowerLift σ n a :=
  h.over_pow ((projection_scalarPowerLift σ n a).trans (map_pow GeneralLinear.scalar a n))

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem PreservesPowerCoordinates.matching (h : PreservesPowerCoordinates σ e)
    {x : E} {y : GeneralLinear r F} (hx : projection σ x = y ^ n)
    {f : GeneralLinear r F → ℂ} {u : E → ℂ} (hm : KPHeckeIntegralIdentity σ f (u ∘ e) y x) :
    KPHeckeIntegralIdentity σ f u y x := by
  intro ν hν ht
  have he := kpTrace_coverOrbitalIntegral_equiv e h.1 y x ν (u ∘ e)
  rw [h.over_pow hx, Function.comp_assoc, MulEquiv.self_comp_symm, Function.comp_id] at he
  rw [he]
  exact hm ν hν ht

namespace IsLevelCorrection
variable {D : LocalSplitData (projection σ)}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {Ω : center σ.Extension →* ℂˣ}
  {δ : σ.Extension →* rootsOfUnity n F} (h : IsLevelCorrection σ D ε Ω δ)

include h in
theorem coeff (a : rootsOfUnity n F) : δ (inl σ a) = 1 := by
  apply h.2.1
  change determinant (projection σ (inl σ a)) ∈ (powMonoidHom (α := Fˣ) n).range
  rw [projection_inl, map_one]
  exact Subgroup.one_mem _

/-- Move the lifted level by the coefficient character. -/
def equiv (h : IsLevelCorrection σ D ε Ω δ) : E ≃* E where
  toFun x := inl σ (δ x) * x
  invFun x := (inl σ (δ x))⁻¹ * x
  left_inv x := by simp only [map_mul δ, h.coeff, one_mul, inv_mul_cancel_left]
  right_inv x := by simp only [map_mul δ, map_inv δ, h.coeff, inv_one, one_mul, mul_inv_cancel_left]
  map_mul' x y := by
    rw [map_mul, map_mul, mul_assoc, mul_assoc (inl σ (δ x)) x, ← mul_assoc x,
      Subgroup.mem_center_iff.mp (σ.inl_mem_center (δ y)) x,
      mul_assoc]

theorem preserves : PreservesPowerCoordinates σ h.equiv := by
  constructor
  · intro x
    change projection σ (inl σ (δ x) * x) = _
    rw [map_mul, projection_inl, one_mul]
  · intro x hx
    change inl σ (δ x) * x = x
    rw [h.2.1 x hx, map_one, one_mul]

theorem homeomorph : letI := D.topology
    IsHomeomorph h.equiv := by
  let := D.topology
  let := D.isTopologicalGroup
  have hc : Continuous (fun x : E => inl σ (δ x)) := (h.1.comp (inl σ)).continuous
  let a : E ≃ₜ E := { h.equiv.toEquiv with
    continuous_toFun := hc.mul continuous_id
    continuous_invFun := hc.inv.mul continuous_id }
  exact a.isHomeomorph

theorem unramified (hε : ∀ a, Ω ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a)
    (z : center E) (hz : z.val ∈ D.lift.range) : Ω (Subgroup.centerCongr h.equiv z) = 1 := by
  change Ω (⟨inl σ (δ z.val), σ.inl_mem_center _⟩ * z) = 1
  rw [map_mul, hε]
  exact h.2.2 z hz

end IsLevelCorrection
end Langlands.KazhdanPatterson
