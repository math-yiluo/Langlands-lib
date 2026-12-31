import Langlands.GroupScheme.InnerCentralizerCenterStatement
import Langlands.GroupScheme.LocalGroupIsoCenter
import Langlands.GroupScheme.LocalGroupIsoKilling

/-! # The common central summand for corresponding centralizers -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme
open GaloisCocycle

/-- An inner discrepancy in a represented subgroup restricts to the
corresponding inner discrepancy for the induced local isomorphism. -/
theorem LocalGroupIso.discrepancy_on_restriction {K L : Type u} [Field K] [Field L] [Algebra K L]
    {G H M N : GroupScheme (Spec (CommRingCat.of K))} {i : M ⟶ G} {j : N ⟶ H}
    {F : SubgroupFunctor G} {F' : SubgroupFunctor H}
    (φ : LocalGroupIso G H (cover K L)) (ψ : LocalGroupIso M N (cover K L))
    (hi : F.IsRepresentedBy i) (hj : F'.IsRepresentedBy j)
    (hp : ∀ {V : Over (Spec (CommRingCat.of K))} (a : V ⟶ cover K L) (x : V ⟶ M.X),
      ψ.toFun a x ≫ j.hom.hom = φ.toFun a (x ≫ i.hom.hom))
    (hφ : ∀ σ : L ≃ₐ[K] L, ∃ g : cover K L ⟶ G.X, g ∈ F.carrier (cover K L) ∧
      ∀ {V : Over (Spec (CommRingCat.of K))} (a : V ⟶ cover K L) (x : V ⟶ G.X),
        φ.toFun a ((a ≫ g) * x * (a ≫ g)⁻¹) = φ.toFun (a ≫ arrow K L σ) x) :
    ∀ σ : L ≃ₐ[K] L, ∃ g : cover K L ⟶ M.X,
      ∀ {V : Over (Spec (CommRingCat.of K))} (a : V ⟶ cover K L) (x : V ⟶ M.X),
        ψ.toFun a ((a ≫ g) * x * (a ≫ g)⁻¹) = ψ.toFun (a ≫ arrow K L σ) x := by
  intro σ
  obtain ⟨g, hg, h⟩ := hφ σ
  rw [← hi.2, SubgroupFunctor.mem_range] at hg
  obtain ⟨u, rfl⟩ := hg
  refine ⟨u, ?_⟩
  intro V a x
  apply hj.1.right_cancellation
  rw [hp, hp, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
/-- Corresponding centralizers have globally isomorphic centers, with equal
pullbacks of the ambient Killing forms through that identification. -/
theorem innerCentralizerCenter : InnerCentralizerCenterStatement.{u} := by
  intro K L _ _ _ _ _ G H M N Z W _ _ _ _ _ T ν m i j z w hi hj hz hw φ ht hφ
  obtain ⟨ψ, hp⟩ := φ.exists_restriction hi hj (φ.preserves_torusCentralizer ht)
  obtain ⟨d, hd⟩ := ψ.exists_center_iso hz hw (φ.discrepancy_on_restriction ψ hi hj hp hφ)
  refine ⟨ψ, d, hp, hd, ?_⟩
  apply φ.killing_of_match (z ≫ i) (d.hom ≫ w ≫ j)
  intro V a x
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← hp, hd]
  simp only [Category.assoc]

end Langlands.GroupScheme
