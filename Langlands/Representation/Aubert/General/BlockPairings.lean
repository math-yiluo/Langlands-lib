import Langlands.Representation.Aubert.General.BlockComparison
import Mathlib.CategoryTheory.Preadditive.Opposite

/-! # Matrices of pairings along a finite category decomposition -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
open CategoryTheory Opposite
universe uG uI uV uC vC

namespace Langlands.SmoothRep

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {I : Type uI} [Fintype I] [DecidableEq I]
  {P : I → ObjectProperty (SmoothRep.{0,uG,uV} ℂ G)} (hP : Renard.IsCategoryDecomposition P)

/-- Restriction to the summands determines a morphism out of the image
of a decomposed object under any additive functor. -/
def mapBlockHomEquiv {D : Type uC} [Category.{vC} D] [Preadditive D]
    (F : SmoothRep.{0,uG,uV} ℂ G ⥤ D) [F.Additive] (X : SmoothRep.{0,uG,uV} ℂ G) (Z : D) :
    (F.obj X ⟶ Z) ≃ ∀ i, F.obj (blockObject hP i X) ⟶ Z where
  toFun f i := F.map (blockIn hP i X) ≫ f
  invFun b := ∑ i, F.map (blockProj hP i X) ≫ b i
  left_inv f := by
    have he : ∑ i, F.map (blockProj hP i X) ≫ F.map (blockIn hP i X) = 𝟙 (F.obj X) := by
      simpa only [Functor.map_sum, Functor.map_comp, F.map_id] using
        congrArg F.map (sum_blockProj_in hP X)
    simp only [← Category.assoc, ← Preadditive.sum_comp, he, Category.id_comp]
  right_inv b := by
    funext i
    dsimp only
    rw [Preadditive.comp_sum, Finset.sum_eq_single i, ← Category.assoc, ← Functor.map_comp,
      blockIn_proj, F.map_id, Category.id_comp]
    · intro j _ hji
      rw [← Category.assoc, ← Functor.map_comp, show blockIn hP i X ≫ blockProj hP j X = 0 from
        inj_cofanProjection_ne (hP.1 X).choose_spec.choose_spec.2.some hji.symm,
        Functor.map_zero, Limits.zero_comp]
    · simp

variable (H : (SmoothRep.{0,uG,uV} ℂ G)ᵒᵖ ⥤ SmoothRep.{0,uG,uV} ℂ G) [H.Additive]
  (K : ℕ → (SmoothRep.{0,uG,uV} ℂ G)ᵒᵖ ⥤ SmoothRep.{0,uG,uV} ℂ G) (n : I → ℕ)
  (e : ∀ (i : I) (X : SmoothRep.{0,uG,uV} ℂ G),
    H.obj (op (blockObject hP i X)) ≅ (K (n i)).obj (op (blockObject hP i X)))

/-- A pairing on `X, Y` amounts to one pairing for each ordered pair of summands.
The comparison on a summand of `Y` allows the second functor to depend on its index. -/
def blockPairingEquiv (X Y : SmoothRep.{0,uG,uV} ℂ G) : (X ⟶ H.obj (op Y)) ≃
    ∀ i j, blockObject hP i X ⟶ (K (n j)).obj (op (blockObject hP j Y)) :=
  (mapBlockHomEquiv hP (𝟭 (SmoothRep.{0,uG,uV} ℂ G)) X (H.obj (op Y))).trans (Equiv.piCongrRight (fun i =>
    (opEquiv (H.rightOp.obj Y) (op (blockObject hP i X))).symm.trans
      ((mapBlockHomEquiv hP H.rightOp Y (op (blockObject hP i X))).trans
        (Equiv.piCongrRight (fun j =>
          (opEquiv (H.rightOp.obj (blockObject hP j Y)) (op (blockObject hP i X))).trans {
            toFun := fun f => f ≫ (e j Y).hom
            invFun := fun g => g ≫ (e j Y).inv
            left_inv := fun f => by simp
            right_inv := fun g => by simp })))))

theorem blockPairingEquiv_apply {X Y : SmoothRep.{0,uG,uV} ℂ G} (f : X ⟶ H.obj (op Y)) (i j : I) :
    blockPairingEquiv hP H K n e X Y f i j =
      blockIn hP i X ≫ f ≫ H.map (blockIn hP j Y).op ≫ (e j Y).hom := by
  change ((blockIn hP i X ≫ f) ≫ H.map (blockIn hP j Y).op) ≫ (e j Y).hom = _
  simp only [Category.assoc]

theorem blockPairingEquiv_pre {X Y Z : SmoothRep.{0,uG,uV} ℂ G} (a : Z ⟶ X) (f : X ⟶ H.obj (op Y)) (i j : I) :
    blockPairingEquiv hP H K n e Z Y (a ≫ f) i j =
      (blockFunctor hP i).map a ≫ blockPairingEquiv hP H K n e X Y f i j := by
  erw [blockPairingEquiv_apply, blockPairingEquiv_apply, blockIn_natural_assoc,
    Category.assoc, Category.assoc]
  rfl

theorem blockPairingEquiv_post
    (he : ∀ (j : I) {X Y : SmoothRep.{0,uG,uV} ℂ G} (f : X ⟶ Y),
      H.map ((blockFunctor hP j).map f).op ≫ (e j X).hom =
        (e j Y).hom ≫ (K (n j)).map ((blockFunctor hP j).map f).op)
    {X Y Z : SmoothRep.{0,uG,uV} ℂ G} (b : Z ⟶ Y) (f : X ⟶ H.obj (op Y)) (i j : I) :
    blockPairingEquiv hP H K n e X Z (f ≫ H.map b.op) i j =
      blockPairingEquiv hP H K n e X Y f i j ≫ (K (n j)).map ((blockFunctor hP j).map b).op := by
  simp only [blockPairingEquiv_apply, Category.assoc, ← he]
  erw [← Category.assoc (H.map b.op), ← Functor.map_comp, ← op_comp, ← blockIn_natural hP j b,
    op_comp, Functor.map_comp, Category.assoc]
  rfl

end Langlands.SmoothRep
