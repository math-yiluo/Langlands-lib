import Langlands.Covering.BrylinskiDeligne.TypeARankOneUniversalCentralExtensionStatement
import Langlands.Covering.BrylinskiDeligne.TypeARankOneSteinbergPresentationProof
import Langlands.Covering.BrylinskiDeligne.SteinbergRankOneUniversalProof

/-! # Universality of the Steinberg projection onto `SL₂(F)` -/

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupTheory Langlands.KazhdanPatterson

universe w u

/-- Composing a universal central extension with an isomorphism of the base group gives a
universal central extension. -/
private theorem universal_mulEquiv_comp {E G G' : Type*} [Group E] [Group G] [Group G']
    {p : E →* G} (h : IsUniversalCentralExtension.{w} p) (e : G ≃* G') :
    IsUniversalCentralExtension.{w} (e.toMonoidHom.comp p) := by
  refine ⟨h.isCentralExtension.postcomp e, ?_⟩
  intro H _ q hq
  obtain ⟨f, hf, huniq⟩ := h.2 H (e.symm.toMonoidHom.comp q) (hq.postcomp e.symm)
  refine ⟨f, ?_, fun g hg => huniq g ?_⟩
  · ext x
    have hx := DFunLike.congr_fun hf x
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hx ⊢
    rw [← hx, MulEquiv.apply_symm_apply]
  · ext x
    have hx := DFunLike.congr_fun hg x
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hx ⊢
    rw [hx, MulEquiv.symm_apply_apply]

/-- The rank-one Steinberg projection onto `SL₂(F)` is universal for infinite fields and for
finite fields of order greater than four and different from nine. -/
theorem typeARankOneUniversalCentralExtension :
    TypeARankOneUniversalCentralExtensionStatement.{w, u} := by
  intro F _ hSize
  have hRoots : ∃ α : TypeARoot 2, (typeASteinbergData 1).opposite α ≠ α ∧
      ∀ β, β = α ∨ β = (typeASteinbergData 1).opposite α :=
    ⟨TypeARoot.simple (m := 1) 0, by decide, TypeARankOne.root_eq_positive_or_opposite⟩
  have hQuotient := steinbergRankOneUniversal.{w, u, 0} F (typeASteinbergData 1) rfl hRoots hSize
  rw [typeASteinbergProjection_eq_comp]
  exact universal_mulEquiv_comp hQuotient
    (MulEquiv.ofBijective (typeATorusQuotientProjection 1 F)
      (typeARankOneSteinbergPresentation F))

end Langlands.Covering.BrylinskiDeligne
