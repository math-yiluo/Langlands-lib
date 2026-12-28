import Langlands.Ngo.Nonstandard.ColumnAction

/-! # Residue actions on pulled support columns -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber)
open scoped CategoryTheory.Obj CategoryTheory.Functor DirectSum

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Langlands.AlgebraicGeometry

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y U : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y]
    [TopologicalSpace.NoetherianSpace U] {x : X} {y : Y} {b : U}
    {g : Y ⟶ X} {j : U ⟶ Y}
    {θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y y}
    {φ : ResidueGalois Y y →* ResidueGalois X x}

/-- The fibre comparison transports the residue action by restriction
along the homomorphism of the chosen Galois groups. -/
def RespectsResidue (g : Y ⟶ X)
    (θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y y)
    (φ : ResidueGalois Y y →* ResidueGalois X x) : Prop :=
  ∀ (M : Modules ℓ X) (σ : ResidueGalois Y y) z,
    θ.hom.app M (residueRepresentation x M (φ σ) z) =
      residueRepresentation y ((upperStar (Profinite.padicAlgClRingObj ℓ) g).obj M) σ
        (θ.hom.app M z)

/-- The inverse comparison on ordinary stalks intertwines residue actions. -/
theorem RespectsResidue.compare_inv (hc : RespectsResidue g θ φ)
    (m : ℤ) (A : Db ℓ X) (σ : ResidueGalois Y y)
    (z : stalkSpace ℓ ((pull ℓ g).obj A) y m) :
    (compareStalk ℓ g θ m).inv.app A
      (ordinaryResidueRepresentation y m ((pull ℓ g).obj A) σ z) =
      ordinaryResidueRepresentation x m A (φ σ) ((compareStalk ℓ g θ m).inv.app A z) := by
  let e := (compareStalk ℓ g θ m).app A
  have eq (w : stalkSpace ℓ A x m) :
      e.hom (ordinaryResidueRepresentation x m A (φ σ) w) =
        ordinaryResidueRepresentation y m ((pull ℓ g).obj A) σ (e.hom w) := by
    let f := derivedCap.pullOrdinary g A m
    exact (congrArg ((fiber ℓ Y y).map f) (hc ((ordinary ℓ X m).obj A) σ w)).trans
      (residueRepresentation_map y f σ _)
  apply e.toLinearEquiv.injective
  change e.hom (e.inv _) = e.hom (ordinaryResidueRepresentation x m A (φ σ) (e.inv z))
  rw [eq, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]

private theorem shift_hom (x : X) (σ : ResidueGalois X x) (A : Db ℓ X)
    (t m l : ℤ) (h : t + m = l) (z : stalkSpace ℓ (A⟦t⟧) x m) :
    (capColumnShift ℓ x t m l h).hom.app A (ordinaryResidueRepresentation x m (A⟦t⟧) σ z) =
      ordinaryResidueRepresentation x l A σ ((capColumnShift ℓ x t m l h).hom.app A z) := by
  let I := (ProEtale.boundedConstructible (coeff ℓ X)).ι
  let H := DerivedCategory.homologyFunctor (Modules ℓ X) 0
  exact residueRepresentation_map x (((I ⋙ H).shiftIso t m l h).hom.app A) σ z

private theorem shift_inv (x : X) (σ : ResidueGalois X x) (A : Db ℓ X)
    (t m l : ℤ) (h : t + m = l) (z : stalkSpace ℓ A x l) :
    (capColumnShift ℓ x t m l h).inv.app A (ordinaryResidueRepresentation x l A σ z) =
      ordinaryResidueRepresentation x m (A⟦t⟧) σ ((capColumnShift ℓ x t m l h).inv.app A z) := by
  let I := (ProEtale.boundedConstructible (coeff ℓ X)).ι
  let H := DerivedCategory.homologyFunctor (Modules ℓ X) 0
  exact residueRepresentation_map x (((I ⋙ H).shiftIso t m l h).inv.app A) σ z

variable {B : ℤ → Heart ℓ X} {K : ℤ → Heart ℓ Y} {n : ℤ}
    (δ : ∀ i, (K i).obj⟦n - i⟧ ≅ (pull ℓ g).obj ((B i).obj⟦-i⟧))

theorem RespectsResidue.column (hc : RespectsResidue g θ φ)
    (k i : ℤ) (σ : ResidueGalois Y y) (z : (heartStalk ℓ y (-k + n)).obj (K i)) :
    (pullColumnIso g δ θ k i).hom (heartResidueRepresentation y (-k + n) (K i) σ z) =
      heartResidueRepresentation x (-k) (B i) (φ σ) ((pullColumnIso g δ θ k i).hom z) := by
  let m := i - k
  let r := (capColumnShift ℓ y (n - i) m (-k + n) (by dsimp [m]; omega)).inv.app (K i).obj
  let d := (stalk ℓ Y y m).map (δ i).hom
  let u := (compareStalk ℓ g θ m).inv.app ((B i).obj⟦-i⟧)
  let v := (capColumnShift ℓ x (-i) m (-k) (by dsimp [m]; omega)).hom.app (B i).obj
  have a := shift_inv y σ (K i).obj (n - i) m (-k + n) (by dsimp [m]; omega) z
  have b := residueRepresentation_map y ((ordinary ℓ Y m).map (δ i).hom) σ (r z)
  have c := hc.compare_inv m ((B i).obj⟦-i⟧) σ (d (r z))
  exact (congrArg v ((congrArg u ((congrArg d a).trans b)).trans c)).trans
    (shift_hom x (φ σ) (B i).obj (-i) m (-k) (by dsimp [m]; omega) (u (d (r z))))

/-- Restricting to the open before taking the stalk gives the same evaluation. -/
def openColumnStalk (j : U ⟶ Y) (h : PreservesHeart ℓ j)
    (η : fiber ℓ Y y ≅ upperStar (Profinite.padicAlgClRingObj ℓ) j ⋙ fiber ℓ U b) (m : ℤ) :
    restrictHeart ℓ j h ⋙ heartStalk ℓ b m ≅ heartStalk ℓ y m :=
  Functor.isoWhiskerLeft (heart ℓ Y).ι (compareStalk ℓ j η m).symm

theorem RespectsResidue.open_column (hc : RespectsResidue g θ φ)
    {η : fiber ℓ Y y ≅ upperStar (Profinite.padicAlgClRingObj ℓ) j ⋙ fiber ℓ U b}
    {ψ : ResidueGalois U b →* ResidueGalois Y y} (hj : RespectsResidue j η ψ)
    (h : PreservesHeart ℓ j) (k : ℤ) (τ : ResidueGalois U b) (i : ℤ)
    (z : (heartStalk ℓ b (-k + n)).obj ((restrictHeart ℓ j h).obj (K i))) :
    let e := pullColumnEquiv g δ θ k (openColumnStalk j h η (-k + n)) i
    e (heartResidueRepresentation b (-k + n) ((restrictHeart ℓ j h).obj (K i)) τ z) =
      heartResidueRepresentation x (-k) (B i) (φ (ψ τ)) (e z) := by
  exact (congrArg (pullColumnIso g δ θ k i).hom (hj.compare_inv (-k + n) (K i).obj τ z)).trans
    (hc.column δ k i (ψ τ) _)

end Langlands.Ngo.Nonstandard
