import Langlands.Ngo.Nonstandard.CapMapLeft
import Langlands.Ngo.Nonstandard.StrictCapAction
import WeilConjectures.AlgebraicGeometry.SectionTotalOplaxComparisonData

/-! # Ordinary cohomology products and geometric pullback -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory MonoidalCategory AlgebraicGeometry
open CategoryTheory.Functor.LaxMonoidal
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Ngo.Nonstandard.derivedCap
open Geometry.Perverse Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal capPullMonoidal

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    [TopologicalSpace.NoetherianSpace Y] {H A : Db ℓ X}

/-- The ordinary cross product on bounded constructible complexes. -/
def ordinaryProduct (i j n : ℤ) (h : i + j = n) (B C : Db ℓ X) :
    (ordinary ℓ X i).obj B ⊗ (ordinary ℓ X j).obj C ⟶ (ordinary ℓ X n).obj (B ⊗ C) :=
  CapDerived.product i j n h B.obj C.obj

variable (g : Y ⟶ X)

/-- The monoidal structure obtained from the internal adjunction agrees with
that used to construct the tensor comparison of derived pullback. -/
theorem upperStar_monoidal_eq (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] {S T : Scheme.{u}} (f : S ⟶ T) :
    ProEtale.ModuleRingedComparison.internalPullMonoidal Λ f = monoidal_upperStar Λ f := by
  apply Functor.Monoidal.toOplaxMonoidal_injective
  unfold ProEtale.ModuleRingedComparison.internalPullMonoidal
  exact ProEtale.ModuleRingedComparison.totalInternalOplax_eq Λ f

/-- Geometric pullback transports the ordinary product via its two tensor
comparisons, on sheaves and on bounded constructible complexes. -/
theorem ordinaryProduct_pull (i j n : ℤ) (h : i + j = n) (B C : Db ℓ X) :
    (pullOrdinary g B i ⊗ₘ pullOrdinary g C j) ≫
      ordinaryProduct i j n h ((pull ℓ g).obj B) ((pull ℓ g).obj C) ≫
        (ordinary ℓ Y n).map (μ (pull ℓ g) B C) =
    μ (upperStar (Profinite.padicAlgClRingObj ℓ) g) ((ordinary ℓ X i).obj B)
        ((ordinary ℓ X j).obj C) ≫
      (upperStar (Profinite.padicAlgClRingObj ℓ) g).map (ordinaryProduct i j n h B C) ≫
        pullOrdinary g (B ⊗ C) n := by
  rw [upperStar_monoidal_eq]
  let := monoidal_upperStar (Profinite.padicAlgClRingObj ℓ) g
  refine CapDerived.left_map_product (upperStar (Profinite.padicAlgClRingObj ℓ) g)
    ?_ i j n h B.obj C.obj
  intro P K
  exact leftDerivedUpperStarTensor_laxSquare (Profinite.padicAlgClRingObj ℓ) g
    ((HomotopyCategory.quotient _ _).obj P) ((HomotopyCategory.quotient _ _).obj K)

omit [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y] in
theorem pullOrdinary_naturality (n : ℤ) (c : H ⟶ A) :
    pullOrdinary g H n ≫ (ordinary ℓ Y n).map ((pull ℓ g).map c) =
    (upperStar (Profinite.padicAlgClRingObj ℓ) g).map ((ordinary ℓ X n).map c) ≫
      pullOrdinary g A n :=
  ((leftDerivedUpperStarHomologyIso (Profinite.padicAlgClRingObj ℓ) g n).hom.naturality c.hom).symm

/-- The ordinary cap pairing commutes with pullback for every scheme morphism
between the Noetherian bases. -/
theorem preservesPairing (c : H ⊗ A ⟶ A) : PreservesPairing g c := by
  intro m
  let F := upperStar (Profinite.padicAlgClRingObj ℓ) g
  change (pullOrdinary g H (-1) ⊗ₘ pullOrdinary g A m) ≫
      ordinaryProduct (-1) m (m - 1) (by omega) _ _ ≫
        (ordinary ℓ Y (m - 1)).map (μ (pull ℓ g) H A ≫ (pull ℓ g).map c) =
    μ F _ _ ≫ F.map (ordinaryProduct (-1) m (m - 1) (by omega) H A ≫
      (ordinary ℓ X (m - 1)).map c) ≫ pullOrdinary g A (m - 1)
  rw [Functor.map_comp, F.map_comp, reassoc_of% (ordinaryProduct_pull g (-1) m (m - 1)
    (by omega) H A), pullOrdinary_naturality, Category.assoc]

end Langlands.Ngo.Nonstandard.derivedCap
