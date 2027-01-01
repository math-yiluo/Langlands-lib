import Langlands.Stabilization.Local.WeightedPadic.IntermediateApartmentLevi
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.GroupScheme.SubgroupFunctor.CentralizerBaseChange
import Langlands.GroupScheme.RelativeLevi.SplitCentralizerComparison

/-! # Factoring through the centralizer of an apartment direction -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme

universe u

private theorem centralizerAction {S : Scheme.{u}} {G H : GroupScheme S} {j : H ⟶ G}
    {ψ : (Gm S).toGrp ⟶ G} (hj : (Dynamic.centralizer ψ).IsRepresentedBy j)
    (δ : G ≅ G) (hδ : ψ ≫ δ.hom = ψ) : ∃ e : H ≅ H, e.hom ≫ j = j ≫ δ.hom := by
  have hinv : ψ ≫ δ.inv = ψ := by
    calc
      _ = (ψ ≫ δ.hom) ≫ δ.inv := by rw [hδ]
      _ = ψ := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have he := Dynamic.centralizer_eq_comap_of_iso ψ δ.symm
  rw [Iso.symm_hom, hinv] at he
  have hj' := hj.comp_iso δ
  rw [← he] at hj'
  exact ⟨hj'.isoOfIsRepresentedBy hj, hj'.isoOfIsRepresentedBy_hom_comp hj⟩

/-- Take the rational dynamic Levi and restrict to it both the torus and
any automorphism preserving the defining cocharacter. -/
theorem intermediateApartmentLevi : IntermediateApartmentLeviStatement.{u} := by
  intro F _ G M T i t m hG hi htm ζ hζ
  let ψ := CommGroupScheme.groupHom ζ ≫ i
  let d := Dynamic.rationalParabolicModel hG ψ
  let j := d.m ≫ d.p
  have hj : (Dynamic.centralizer ψ).IsRepresentedBy j := d.centralizer_rep
  have hjc : IsClosedSubgroup j := d.levi.isClosedSubgroup.comp d.parabolic.isClosedSubgroup
  have hle : SubgroupFunctor.range m ≤ Dynamic.centralizer ψ := by
    have h := Dynamic.centralizer_le_comap (CommGroupScheme.groupHom ζ ≫ t) m
    rw [Dynamic.centralizer_eq_top_of_isCentral _ hζ, Category.assoc, htm] at h
    intro V x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    exact h V (Subgroup.mem_top y)
  let l := hj.factorHom m hle
  have hl : l ≫ j = m := hj.factorHom_comp m hle
  let s := t ≫ l
  have hs : s ≫ j = i := by rw [show s = t ≫ l from rfl, Category.assoc, hl, htm]
  have hmax : IsMaximalSplitTorus s := IsMaximalSplitTorus.of_comp hjc (by rwa [hs])
  refine ⟨⟨d.M, d.levi.isConnectedReductive, j, l, s, hjc, hmax, hl, rfl, hs, hj,
    ?_, centralizerAction hj⟩⟩
  intro ξ hm
  let : Mono j.hom.hom := hj.1
  rw [Dynamic.centralizer_eq_comap_of_mono _ j, Category.assoc, hs]
  exact hj.comap_of_comp hm l hl

end Langlands.Stabilization.Local.WeightedPadic
