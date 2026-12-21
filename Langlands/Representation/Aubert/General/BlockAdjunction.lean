import Langlands.Representation.Aubert.General.BlockPairings
import Mathlib.CategoryTheory.Adjunction.Basic

/-! # Assembling right self-adjunctions on a full subcategory -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000
open CategoryTheory Opposite
universe uG uI uV uC vC

namespace Langlands.SmoothRep

section Entry
variable {D : Type uC} [Category.{vC} D] [Preadditive D]
  (K : ℕ → Dᵒᵖ ⥤ D) (a : ∀ t, (K t).rightOp ⊣ K t)
  (s t : ℕ) (X Y : D)
  (h : s ≠ t → Subsingleton (X ⟶ (K t).obj (op Y)))
  (h' : t ≠ s → Subsingleton (Y ⟶ (K s).obj (op X)))

/-- Transpose an entry by the adjunction at equal indices, or by uniqueness
if the two indices are distinct. -/
def transposeEntry : (X ⟶ (K t).obj (op Y)) ≃ (Y ⟶ (K s).obj (op X)) :=
  if he : s = t then by
    subst t
    exact (opEquiv ((K s).rightOp.obj Y) (op X)).symm.trans ((a s).homEquiv Y (op X))
  else {
    toFun := fun _ => 0
    invFun := fun _ => 0
    left_inv := fun _ => (h he).elim _ _
    right_inv := fun _ => (h' (Ne.symm he)).elim _ _ }

theorem transposeEntry_pre {Z : D} (b : Z ⟶ X) (f : X ⟶ (K t).obj (op Y))
    (g : s ≠ t → Subsingleton (Z ⟶ (K t).obj (op Y)))
    (g' : t ≠ s → Subsingleton (Y ⟶ (K s).obj (op Z))) :
    transposeEntry K a s t Z Y g g' (b ≫ f) =
      transposeEntry K a s t X Y h h' f ≫ (K s).map b.op := by
  by_cases he : s = t
  · subst t
    simp only [transposeEntry]
    exact (a s).homEquiv_naturality_right f.op b.op
  · exact (g' (Ne.symm he)).elim _ _

theorem transposeEntry_post {Z : D} (b : Z ⟶ Y) (f : X ⟶ (K t).obj (op Y))
    (g : s ≠ t → Subsingleton (X ⟶ (K t).obj (op Z)))
    (g' : t ≠ s → Subsingleton (Z ⟶ (K s).obj (op X))) :
    transposeEntry K a s t X Z g g' (f ≫ (K t).map b.op) =
      b ≫ transposeEntry K a s t X Y h h' f := by
  by_cases he : s = t
  · subst t
    simp only [transposeEntry]
    exact (a s).homEquiv_naturality_left b f.op
  · exact (g' (Ne.symm he)).elim _ _

end Entry

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {I : Type uI} [Fintype I] [DecidableEq I]
  {P : I → ObjectProperty (SmoothRep.{0,uG,uV} ℂ G)} (hP : Renard.IsCategoryDecomposition P)

variable (H : (SmoothRep.{0,uG,uV} ℂ G)ᵒᵖ ⥤ SmoothRep.{0,uG,uV} ℂ G) [H.Additive]
  (K : ℕ → (SmoothRep.{0,uG,uV} ℂ G)ᵒᵖ ⥤ SmoothRep.{0,uG,uV} ℂ G) (n : I → ℕ)
  (e : ∀ (i : I) (X : SmoothRep.{0,uG,uV} ℂ G),
    H.obj (op (blockObject hP i X)) ≅ (K (n i)).obj (op (blockObject hP i X)))
  (a : ∀ t, (K t).rightOp ⊣ K t)
  (Q : ObjectProperty (SmoothRep.{0,uG,uV} ℂ G))
  (hz : ∀ (X Y : Q.FullSubcategory) (i j : I), n i ≠ n j →
    Subsingleton (blockObject hP i X.obj ⟶ (K (n j)).obj (op (blockObject hP j Y.obj))))

/-- Transpose a pairing on the full subcategory by passing to matrices. -/
def blockTranspose (X Y : Q.FullSubcategory) :
    (X.obj ⟶ H.obj (op Y.obj)) ≃ (Y.obj ⟶ H.obj (op X.obj)) :=
  (blockPairingEquiv hP H K n e X.obj Y.obj).trans
    ((Equiv.piCongrRight fun i => Equiv.piCongrRight fun j =>
      transposeEntry K a (n i) (n j) _ _ (hz X Y i j) (hz Y X j i)).trans
      ((Equiv.piComm _).trans (blockPairingEquiv hP H K n e Y.obj X.obj).symm))

theorem blockTranspose_entry {X Y : Q.FullSubcategory} (f : X.obj ⟶ H.obj (op Y.obj)) (i j : I) :
    blockPairingEquiv hP H K n e Y.obj X.obj (blockTranspose hP H K n e a Q hz X Y f) j i =
      transposeEntry K a (n i) (n j) _ _ (hz X Y i j) (hz Y X j i)
        (blockPairingEquiv hP H K n e X.obj Y.obj f i j) := by
  unfold blockTranspose
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

variable (he : ∀ (j : I) {X Y : SmoothRep.{0,uG,uV} ℂ G} (f : X ⟶ Y),
      H.map ((blockFunctor hP j).map f).op ≫ (e j X).hom =
        (e j Y).hom ≫ (K (n j)).map ((blockFunctor hP j).map f).op)

include he in
theorem blockTranspose_pre {X Y Z : Q.FullSubcategory} (b : Z ⟶ X) (f : X.obj ⟶ H.obj (op Y.obj)) :
    blockTranspose hP H K n e a Q hz Z Y (b.hom ≫ f) =
      blockTranspose hP H K n e a Q hz X Y f ≫ H.map b.hom.op := by
  apply (blockPairingEquiv hP H K n e Y.obj Z.obj).injective
  funext j i
  rw [blockTranspose_entry, blockPairingEquiv_pre, blockPairingEquiv_post hP H K n e he,
    blockTranspose_entry]
  exact transposeEntry_pre K a (n i) (n j) _ _ _ _ ((blockFunctor hP i).map b.hom) _ _ _

include he in
theorem blockTranspose_post {X Y Z : Q.FullSubcategory} (b : Z ⟶ Y) (f : X.obj ⟶ H.obj (op Y.obj)) :
    blockTranspose hP H K n e a Q hz X Z (f ≫ H.map b.hom.op) =
      b.hom ≫ blockTranspose hP H K n e a Q hz X Y f := by
  apply (blockPairingEquiv hP H K n e Z.obj X.obj).injective
  funext j i
  rw [blockTranspose_entry, blockPairingEquiv_post hP H K n e he, blockPairingEquiv_pre,
    blockTranspose_entry]
  exact transposeEntry_post K a (n i) (n j) _ _ _ _ ((blockFunctor hP j).map b.hom) _ _ _


/-- If `H` preserves `Q`, its restriction is right self-adjoint whenever the
comparison with each `K t` is natural, the latter are right self-adjoint and
the pairings between different sizes vanish for objects of `Q`. -/
def blockAdjunction (hQ : ∀ X : Q.FullSubcategory, Q (H.obj (op X.obj))) :
    let A := Q.lift (Q.ι.op ⋙ H) (fun X => hQ X.unop)
    A.rightOp ⊣ A := by
  let A := Q.lift (Q.ι.op ⋙ H) (fun X => hQ X.unop)
  let τ := blockTranspose hP H K n e a Q hz
  change A.rightOp ⊣ A
  refine Adjunction.mkOfHomEquiv {
    homEquiv := fun X Y => {
      toFun := fun f => ObjectProperty.homMk (τ Y.unop X f.unop.hom)
      invFun := fun g => (ObjectProperty.homMk ((τ Y.unop X).symm g.hom) (X := Y.unop) (Y := A.obj (op X))).op
      left_inv := fun f => by
        apply Quiver.Hom.unop_inj
        apply Q.ι.map_injective
        exact (τ Y.unop X).symm_apply_apply f.unop.hom
      right_inv := fun g => by
        apply Q.ι.map_injective
        exact (τ Y.unop X).apply_symm_apply g.hom }
    homEquiv_naturality_left_symm := ?_
    homEquiv_naturality_right := ?_ }
  · intro Z X Y b g
    apply Quiver.Hom.unop_inj
    apply Q.ι.map_injective
    change (τ Y.unop Z).symm (b.hom ≫ g.hom) = (τ Y.unop X).symm g.hom ≫ H.map b.hom.op
    apply (τ Y.unop Z).injective
    rw [Equiv.apply_symm_apply]
    exact ((blockTranspose_post hP H K n e a Q hz he (X := Y.unop) b
      ((τ Y.unop X).symm g.hom)).trans (congrArg (b.hom ≫ ·) ((τ Y.unop X).apply_symm_apply _))).symm
  · intro X Y Z f b
    apply Q.ι.map_injective
    exact blockTranspose_pre hP H K n e a Q hz he (Y := X) b.unop f.unop.hom

end Langlands.SmoothRep
