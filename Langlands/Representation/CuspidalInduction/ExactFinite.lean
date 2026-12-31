import Langlands.Representation.CuspidalInduction.ExactLayer

noncomputable section
namespace CuspidalInduction.Cover
variable {G E Q L : Type*} [Group G] [Group E] [Group Q] [Group L]
    {q : E →* G} {ι : q.ker →* L} {d : L →* Q}

theorem CentralExact.finite [Finite q.ker] [Finite Q] (a : CentralExact ι d) :
    Finite L := by
  let s := Function.surjInv a.2.1
  apply Finite.of_surjective (fun b : q.ker × Q => ι b.1 * s b.2)
  intro x
  have h : x * (s (d x))⁻¹ ∈ d.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,
      show d (s (d x)) = d x from Function.rightInverse_surjInv a.2.1 _,mul_inv_cancel]
  rw [← a.2.2.1] at h
  obtain ⟨z,hz⟩ := h
  exact ⟨(z,d x),mul_inv_eq_iff_eq_mul.mp hz.symm |>.symm⟩

end CuspidalInduction.Cover
