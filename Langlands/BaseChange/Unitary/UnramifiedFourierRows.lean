import Langlands.BaseChange.Unitary.UnramifiedFourierSections
/-! # Laurent families of functionals as group algebra rows -/
noncomputable section

namespace Langlands.BaseChange.Unitary.PrincipalSeries.FourierImage

open CompactSections

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}
variable [IsTopologicalGroup G] [LocallyCompactSpace G]
variable {M : RationalBorelModel k B} {H : OpenSubgroup G}
variable {χ₀ : B.UnitaryParameters} (e : ∀ χ : B.UnitaryParameters, Fixed H χ₀ ≃ₗ[ℂ] Fixed H χ)
  (he : ∀ χ κ f, row H χ κ (e χ f) = row H χ₀ κ f)

theorem ev_translate (χ : B.UnramifiedCharacter) (g x : G) (v : B.principalSeries χ) :
    ev χ x ((B.principalSeries χ).representation g v) = ev χ (x * g) v := rfl

/-- Evaluate a common group algebra element on the flat sections at the identity. -/
def transform : MonoidAlgebra ℂ G →ₗ[ℂ] B.UnitaryParameters → Fixed H χ₀ → ℂ where
  toFun c χ f := ev χ.val 1 ((B.principalSeries χ.val).representation.asAlgebraHom c
    (sectionMap e χ f))
  map_add' c d := by funext χ f; simp only [map_add, LinearMap.add_apply, Pi.add_apply]
  map_smul' a c := by funext χ f; simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply,
    RingHom.id_apply]

include he in
theorem realize_product (hI : UnramifiedBorelIwasawaDecomposition M)
    [Module.Finite ℂ (Fixed H χ₀)] (ℓ : Module.Dual ℂ (Fixed H χ₀))
    {p : B.UnitaryParameters → ℂ} (hp : p ∈ laurent B) :
    (fun χ f => p χ * ℓ f) ∈ LinearMap.range (transform e) := by
  change p ∈ B.laurentRows at hp
  have hl := span_rows hI χ₀ ℓ
  let N := LinearMap.range (transform e)
  induction hp, hl using Submodule.span_induction₂ with
  | mem_mem p l hp hl =>
    obtain ⟨t, rfl⟩ := hp
    obtain ⟨κ, rfl⟩ := hl
    refine ⟨MonoidAlgebra.single ((t : G) * κ) (B.borel.halfModulus t : ℂ)⁻¹, ?_⟩
    funext χ f
    simp only [transform, LinearMap.coe_mk, AddHom.coe_mk, Representation.asAlgebraHom_single,
      LinearMap.smul_apply, map_smul, smul_eq_mul]
    rw [map_mul, Module.End.mul_apply, ev_M, ev_translate, one_mul]
    rw [← he χ κ f, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul]
    rfl
  | zero_left => simp only [Pi.zero_apply, zero_mul]; exact N.zero_mem
  | zero_right => simp only [LinearMap.zero_apply, mul_zero]; exact N.zero_mem
  | add_left _ _ _ _ _ _ hi hj => simpa only [Pi.add_apply, add_mul, Pi.add_def] using N.add_mem hi hj
  | add_right _ _ _ _ _ _ hi hj => simpa only [LinearMap.add_apply, mul_add, Pi.add_def] using N.add_mem hi hj
  | smul_left a _ _ _ _ hi => simpa only [Pi.smul_apply, smul_mul_assoc, Pi.smul_def] using N.smul_mem a hi
  | smul_right a _ _ _ _ hi => simpa only [LinearMap.smul_apply, mul_smul_comm, Pi.smul_def] using N.smul_mem a hi

set_option maxHeartbeats 800000 in
include he in
theorem realize (hI : UnramifiedBorelIwasawaDecomposition M)
    [Module.Finite ℂ (Fixed H χ₀)] (L : B.UnitaryParameters → Module.Dual ℂ (Fixed H χ₀))
    (hL : ∀ f, (fun χ => L χ f) ∈ laurent B) :
    ∃ c : MonoidAlgebra ℂ G, ∀ (χ : B.UnitaryParameters) (f : Fixed H χ₀), ev χ.val 1
      ((B.principalSeries χ.val).representation.asAlgebraHom c (sectionMap e χ f)) = L χ f := by
  classical
  let b := Module.finBasis ℂ (Fixed H χ₀)
  have h := (LinearMap.range (transform e)).sum_mem (t := Finset.univ)
    (fun i _ => realize_product e he hI (b.coord i) (hL (b i)))
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun χ f => (congrFun (congrFun hc χ) f).trans ?_⟩
  simp only [Finset.sum_apply, Module.Basis.coord_apply, mul_comm (L χ _)]
  simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (L χ) (b.sum_repr f)

/-- A finite sum of translates has a common open level for all parameters. -/
theorem common_level (V : B.UnitaryParameters → Fixed H χ₀) (c : MonoidAlgebra ℂ G) :
    ∃ J : OpenSubgroup G, ∀ χ : B.UnitaryParameters,
      (B.principalSeries χ.val).representation.asAlgebraHom c (sectionMap e χ (V χ)) ∈ Fixed J χ := by
  induction c using MonoidAlgebra.induction_linear with
  | zero => exact ⟨H, fun χ => by rw [map_zero, LinearMap.zero_apply]; exact (Fixed H χ).zero_mem⟩
  | add c d hc hd =>
    obtain ⟨J, hJ⟩ := hc
    obtain ⟨K, hK⟩ := hd
    refine ⟨J ⊓ K, fun χ x => ?_⟩
    rw [map_add, LinearMap.add_apply, map_add]
    exact congrArg₂ (· + ·) (hJ χ ⟨x, x.property.1⟩) (hK χ ⟨x, x.property.2⟩)
  | single g a =>
    have hc : Continuous (MulAut.conj g⁻¹).toMonoidHom :=
      (continuous_const.mul continuous_id).mul continuous_const
    refine ⟨H.comap _ hc, fun χ => ?_⟩
    rw [Representation.asAlgebraHom_single, LinearMap.smul_apply]
    apply Submodule.smul_mem
    intro x
    let y : H := ⟨(MulAut.conj g⁻¹) x, x.property⟩
    have hxy : (x : G) * g = g * y := by simp [y, ← mul_assoc]
    let ρ := (B.principalSeries χ.val).representation
    change ρ x (ρ g (sectionMap e χ (V χ))) = _
    rw [← Module.End.mul_apply, ← map_mul, hxy, map_mul, Module.End.mul_apply]
    exact congrArg (ρ g) ((e χ (V χ)).property y)

include he in
theorem eval_algebra (hI : UnramifiedBorelIwasawaDecomposition M)
    (V : B.UnitaryParameters → Fixed H χ₀)
    (hV : ∀ κ, (fun χ => row H χ₀ κ (V χ)) ∈ laurent B) (c : MonoidAlgebra ℂ G) (x : G) :
    (fun χ : B.UnitaryParameters => ev χ.val x
      ((B.principalSeries χ.val).representation.asAlgebraHom c (sectionMap e χ (V χ)))) ∈ laurent B := by
  induction c using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply]; exact (laurent B).zero_mem
  | add c d hc hd =>
    simp only [map_add, LinearMap.add_apply]
    exact (laurent B).add_mem hc hd
  | single g a =>
    simp only [Representation.asAlgebraHom_single, LinearMap.smul_apply, map_smul, ev_translate]
    exact (laurent B).smul_mem (eval_section e he hI V hV (x * g)) a

end Langlands.BaseChange.Unitary.PrincipalSeries.FourierImage
