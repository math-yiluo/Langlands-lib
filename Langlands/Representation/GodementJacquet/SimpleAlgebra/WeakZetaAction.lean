import Langlands.Representation.Smooth.Contragredient.AdmissibleDualityProof
import Langlands.Representation.Smooth.Contragredient.LawsProof
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-! # Weak integration of smooth representation coefficients -/

noncomputable section

set_option autoImplicit false

namespace Langlands.GodementJacquet.SimpleAlgebra

open MeasureTheory

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [AddCommGroup V] [Module ℂ V]

/-- Weak integration represents the weighted integrals of all smooth coefficient pairings
by one endomorphism. The group argument can be inverted before acting. -/
def HasWeakAction (ρ : Representation ℂ G V) (μ : Measure G) (m : G → ℂ)
    (a : G → G) (P : Module.End ℂ V) : Prop :=
  ∀ (ℓ : SmoothDual ρ) (v : V), ℓ.val (P v) = ∫ g, m g * ℓ.val (ρ (a g) v) ∂μ

omit [MeasurableSpace G] in
/-- The smooth dual separates vectors when compact open subgroups are cofinal. -/
theorem eq_of_smoothDual_eval_eq (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    (hcofinal : ∀ K : OpenSubgroup G, ∃ L : OpenSubgroup G, IsCompact (L : Set G) ∧ L ≤ K)
    {v w : V} (h : ∀ ℓ : SmoothDual ρ, ℓ.val v = ℓ.val w) : v = w := by
  apply smoothBidual_injective_of_compact_cofinal hcofinal ρ hρ
  apply Subtype.ext
  apply LinearMap.ext
  exact h

/-- The weighted integrals come from an endomorphism when the weight is left invariant by
an open subgroup and each individual coefficient integral converges absolutely. -/
theorem exists_weakAction (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
    (hcofinal : ∀ K : OpenSubgroup G, ∃ L : OpenSubgroup G, IsCompact (L : Set G) ∧ L ≤ K)
    (μ : Measure G) [MeasurableMul G] [μ.IsMulLeftInvariant] (m : G → ℂ)
    (hm : ∀ (ℓ : SmoothDual ρ) (v : V), Integrable (fun g => m g * ℓ.val (ρ g v)) μ)
    (K : OpenSubgroup G) (hK : ∀ k ∈ K, ∀ g, m (k * g) = m g) :
    ∃ P : Module.End ℂ V, HasWeakAction ρ μ m id P := by
  let β (v : V) : Module.Dual ℂ (SmoothDual ρ) :=
    { toFun := fun ℓ => ∫ g, m g * ℓ.val (ρ g v) ∂μ
      map_add' := by
        intro ℓ ℓ'
        change (∫ g, m g * (ℓ.val (ρ g v) + ℓ'.val (ρ g v)) ∂μ) = _
        simp_rw [mul_add]
        exact integral_add (hm ℓ v) (hm ℓ' v)
      map_smul' := by
        intro c ℓ
        change (∫ g, m g * (c * ℓ.val (ρ g v)) ∂μ) = c * ∫ g, m g * ℓ.val (ρ g v) ∂μ
        simp_rw [mul_left_comm (m _) c, integral_const_mul] }
  have hβ (v : V) : β v ∈ smoothVectors (smoothContragredient ρ).dual := by
    refine ⟨K, fun k => ?_⟩
    apply LinearMap.ext
    intro ℓ
    change β v (smoothContragredient ρ (k.val)⁻¹ ℓ) = β v ℓ
    change (∫ g, m g * smoothDualPairing ρ (smoothContragredient ρ (k.val)⁻¹ ℓ) (ρ g v) ∂μ) = _
    simp_rw [smoothDualPairing_action, inv_inv]
    have he (g : G) : m g * smoothDualPairing ρ ℓ (ρ k.val (ρ g v)) =
        m (k.val * g) * ℓ.val (ρ (k.val * g) v) := by
      rw [hK k.val k.property, map_mul, Module.End.mul_apply]
      rfl
    simp_rw [he]
    exact integral_mul_left_eq_self (fun g => m g * ℓ.val (ρ g v)) k.val
  let A : V →ₗ[ℂ] SmoothDual (smoothContragredient ρ) :=
    { toFun := fun v => ⟨β v, hβ v⟩
      map_add' := by
        intro v w
        apply Subtype.ext
        apply LinearMap.ext
        intro ℓ
        change (∫ g, m g * ℓ.val (ρ g (v + w)) ∂μ) =
          (∫ g, m g * ℓ.val (ρ g v) ∂μ) + ∫ g, m g * ℓ.val (ρ g w) ∂μ
        simp_rw [map_add, mul_add]
        exact integral_add (hm ℓ v) (hm ℓ w)
      map_smul' := by
        intro c v
        apply Subtype.ext
        apply LinearMap.ext
        intro ℓ
        change (∫ g, m g * ℓ.val (ρ g (c • v)) ∂μ) = c * ∫ g, m g * ℓ.val (ρ g v) ∂μ
        simp_rw [map_smul, smul_eq_mul, mul_left_comm (m _) c, integral_const_mul] }
  let e := LinearEquiv.ofBijective (smoothBidual hρ.1).toLinearMap
    ⟨smoothBidual_injective_of_compact_cofinal hcofinal ρ hρ.1,
      smoothBidual_surjective_of_compact_cofinal hcofinal ρ hρ⟩
  refine ⟨e.symm.toLinearMap.comp A, fun ℓ v => ?_⟩
  change smoothDualPairing (smoothContragredient ρ) (e (e.symm (A v))) ℓ = _
  rw [e.apply_symm_apply]
  rfl

/-- Composition of two weak actions is the integrated product coefficient when the product
kernel is integrable. -/
theorem HasWeakAction.comp_apply (ρ : Representation ℂ G V) (μ : Measure G) [SFinite μ]
    (m m' : G → ℂ) (a b : G → G) {P Q : Module.End ℂ V}
    (hP : HasWeakAction ρ μ m a P) (hQ : HasWeakAction ρ μ m' b Q)
    (ℓ : SmoothDual ρ) (v : V)
    (hi : Integrable (fun x : G × G => m x.1 * m' x.2 * ℓ.val (ρ (a x.1 * b x.2) v))
      (μ.prod μ)) :
    ℓ.val (P (Q v)) = ∫ x : G × G, m x.1 * m' x.2 * ℓ.val (ρ (a x.1 * b x.2) v) ∂μ.prod μ := by
  rw [hP ℓ (Q v), integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [] with g
  let ℓg := smoothContragredient ρ (a g)⁻¹ ℓ
  have he (w : V) : ℓ.val (ρ (a g) w) = ℓg.val w := by
    change _ = smoothDualPairing ρ (smoothContragredient ρ (a g)⁻¹ ℓ) w
    rw [smoothDualPairing_action, inv_inv]
    rfl
  rw [he, hQ ℓg v, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with h
  rw [← he, ← mul_assoc, map_mul, Module.End.mul_apply]

end Langlands.GodementJacquet.SimpleAlgebra
