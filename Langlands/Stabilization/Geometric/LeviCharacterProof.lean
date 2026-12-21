import Langlands.Stabilization.Geometric.LeviCharacter
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Finite

/-! # Simultaneous cosets and the product character in Levi vanishing -/

set_option autoImplicit false

universe u v

namespace Langlands.Stabilization.Geometric

private theorem simultaneousCosets {H : Type u} [CommGroup H] {ι : Type v} [Fintype ι]
    {C A : ι → Subgroup H} {Z : Subgroup H} (hZ : Z ≤ ⨅ i, C i) (hA : ∀ i, A i ≤ C i)
    (hsep : ∀ i, Z ≤ A i ⊔ ⨅ j, ⨅ (_ : j ≠ i), A j) (z : ι → Z) :
    ∃ x : ↥(⨅ i, C i : Subgroup H), ∀ i, x.val * (z i).val⁻¹ ∈ A i := by
  classical
  have separate (i : ι) : ∃ b : H, b * (z i).val⁻¹ ∈ A i ∧ ∀ j, j ≠ i → b ∈ A j := by
    obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup.mp (hsep i (z i).property)
    refine ⟨b, ?_, fun j hj => Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hb j) hj⟩
    rw [← hab, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    exact (A i).inv_mem ha
  obtain ⟨b, hb⟩ := Classical.axiomOfChoice separate
  have hx (i : ι) : (∏ j, b j) * (z i).val⁻¹ ∈ A i := by
    rw [← Finset.prod_erase_mul Finset.univ b (Finset.mem_univ i), mul_assoc]
    exact (A i).mul_mem ((A i).prod_mem fun j hj =>
      (hb j).2 i (Finset.mem_erase.mp hj).1.symm) (hb i).1
  refine ⟨⟨∏ j, b j, Subgroup.mem_iInf.mpr ?_⟩, hx⟩
  intro i
  have hzi := (hZ.trans (iInf_le C i)) (z i).property
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using (C i).mul_mem (hA i (hx i)) hzi

private theorem sum_eq_zero_of_translation {G : Type u} [Group G] [Fintype G]
    (ψ : G →* ℂˣ) (t : G) (ht : ψ t ≠ 1) (f : G → ℂ)
    (hf : ∀ s, f s = (ψ s : ℂ) * f 1) : ∑ s, f s = 0 := by
  have h : (ψ t : ℂ) * ∑ s, f s = ∑ s, f s := by
    rw [Finset.mul_sum]
    refine Fintype.sum_bijective (t * ·) (Group.mulLeft_bijective t) _ _ ?_
    intro s
    rw [hf s, hf (t * s), map_mul, Units.val_mul, mul_assoc]
  by_contra hn
  apply ht
  apply Units.ext
  exact mul_right_cancel₀ hn (h.trans (one_mul _).symm)

/-- Simultaneous representatives isolate a nontrivial local value of the descended
product character. Translation by its class forces the finite sum to vanish. -/
theorem leviCharacter (H : Type u) [CommGroup H] (ι : Type v) [Fintype ι]
    (C A : ι → Subgroup H) (D Z : Subgroup H)
    (hD : D ≤ ⨅ i, C i) (hZ : Z ≤ D) (hA : ∀ i, A i ≤ C i)
    (hsep : ∀ i, Z ≤ A i ⊔ ⨅ j, ⨅ (_ : j ≠ i), A j)
    (χ : ∀ i, C i →* ℂˣ)
    (hker : ∀ i (a : A i), χ i ⟨a.val, hA i a.property⟩ = 1)
    (hglobal : ∀ d : D,
      ∏ i, χ i ⟨d.val, (hD.trans (iInf_le C i)) d.property⟩ = 1)
    (hlocal : ∃ i, ∃ z : Z,
      χ i ⟨z.val, (hZ.trans (hD.trans (iInf_le C i))) z.property⟩ ≠ 1) :
    LeviCharacterStatement H ι C A D Z hD hZ hA hsep χ hker hglobal hlocal := by
  classical
  have realize := simultaneousCosets (hZ.trans hD) hA hsep
  let T : Subgroup H := ⨅ i, C i
  let res (i : ι) : T →* ℂˣ := (χ i).comp (Subgroup.inclusion (iInf_le C i))
  let ρ : T →* ℂˣ := ∏ i, res i
  have hρ (x : T) : ρ x = ∏ i, χ i ⟨x.val, (iInf_le C i) x.property⟩ :=
    MonoidHom.finsetProd_apply res Finset.univ x
  have hdesc : D.subgroupOf T ≤ ρ.ker := by
    intro x hx
    exact MonoidHom.mem_ker.mpr ((hρ x).trans (hglobal ⟨x.val, hx⟩))
  let ψ : LeviCharacterQuotient C D →* ℂˣ := QuotientGroup.lift _ ρ hdesc
  have hψ (x : T) : ψ (QuotientGroup.mk x) = ∏ i, χ i ⟨x.val, (iInf_le C i) x.property⟩ :=
    (QuotientGroup.lift_mk' _ hdesc x).trans (hρ x)
  let inc (i : ι) : Z →* C i := Subgroup.inclusion (hZ.trans (hD.trans (iInf_le C i)))
  have values (z : ι → Z) : ∃ x : T, ψ (QuotientGroup.mk x) = ∏ i, χ i (inc i (z i)) := by
    obtain ⟨x, hx⟩ := realize z
    refine ⟨x, (hψ x).trans (Finset.prod_congr rfl ?_)⟩
    intro i _
    apply eq_of_mul_inv_eq_one
    rw [← map_inv, ← map_mul]
    exact hker i ⟨_, hx i⟩
  obtain ⟨k, z, hz⟩ := hlocal
  obtain ⟨x, hx⟩ := values (fun i => if i = k then z else 1)
  have ht : ψ (QuotientGroup.mk x) ≠ 1 := by
    rw [hx, Fintype.prod_eq_single k]
    · rw [ite_eq_left rfl]
      exact hz
    · intro i hi
      rw [ite_eq_right hi, map_one, map_one]
  refine ⟨realize, ψ, ?_, hψ, fun f => sum_eq_zero_of_translation ψ _ ht f⟩
  intro h
  exact ht (DFunLike.congr_fun h (QuotientGroup.mk x))

end Langlands.Stabilization.Geometric
