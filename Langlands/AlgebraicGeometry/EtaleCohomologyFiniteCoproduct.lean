import WeilConjectures.AlgebraicGeometry.EtaleCohomologyPullbackDegreeZero
import WeilConjectures.AlgebraicGeometry.EtaleSheafHExtDerivedComparison
import WeilConjectures.AlgebraicGeometry.FiniteCoproductCohomologyAssembly
import WeilConjectures.SixFunctors.BaseChange.GlobalSections
import Mathlib.Algebra.Category.Grp.Zero

/-! # Étale sections and vanishing on finite coproducts -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

open Etale

private noncomputable def globalSectionsEquivHZero {X : Scheme.{u}}
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj F ≃ Sheaf.H F 0 :=
  (Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso
    ((Sheaf.ΓNatIsoSheafSections _ _ terminalIsTerminal).hom.app F))).trans
    (Sheaf.H.equiv₀ F terminalIsTerminal).symm.toEquiv

/-- The restriction maps identify sections on a finite coproduct with the product of
sections on its summands. -/
theorem bijective_globalSectionsUpperStarMap_of_finiteCoproduct {I : Type u} [Finite I]
    {X : Scheme.{u}} {U : I → Scheme.{u}} (ι : ∀ i, U i ⟶ X)
    (hX : IsColimit (Cofan.mk X ι)) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    Function.Bijective (fun s : (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj F =>
      fun i : I => globalSectionsUpperStarMap AddCommGrpCat.{u + 1} (ι i) F s) := by
  let e := globalSectionsEquivHZero F
  let e' := Equiv.piCongrRight fun i =>
    globalSectionsEquivHZero ((upperStar AddCommGrpCat.{u + 1} (ι i)).obj F)
  have he : (fun s => fun i => cohomologyMap (ι i) F 0 s) ∘ e =
      e' ∘ (fun s => fun i => globalSectionsUpperStarMap AddCommGrpCat.{u + 1} (ι i) F s) := by
    funext s i
    exact cohomologyMap_zero_eq_globalSectionsUpperStarMap (ι i) F s
  exact (e'.bijective.of_comp_iff' _).1
    (he ▸ (finiteCoproductCohomologyAssembly U X ι hX F 0).comp e.bijective)

/-- For a map respecting two finite coproduct decompositions, the pullback of sections
is an isomorphism if its restriction to each summand is. -/
theorem isIso_globalSectionsUpperStarMap_of_finiteCoproduct {I : Type u} [Finite I]
    {X Y : Scheme.{u}} {U V : I → Scheme.{u}} (r : Y ⟶ X)
    (ι : ∀ i, U i ⟶ X) (j : ∀ i, V i ⟶ Y) (r' : ∀ i, V i ⟶ U i)
    (sq : ∀ i, CommSq (j i) (r' i) r (ι i))
    (hX : IsColimit (Cofan.mk X ι)) (hY : IsColimit (Cofan.mk Y j))
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (h : ∀ i, IsIso (globalSectionsUpperStarMap AddCommGrpCat.{u + 1} (r' i)
      ((upperStar AddCommGrpCat.{u + 1} (ι i)).obj F))) :
    IsIso (globalSectionsUpperStarMap AddCommGrpCat.{u + 1} r F) := by
  let A := AddCommGrpCat.{u + 1}
  let resX := fun s : (Sheaf.Γ X.smallEtaleTopology A).obj F =>
    fun i : I => globalSectionsUpperStarMap A (ι i) F s
  let resY := fun s : (Sheaf.Γ Y.smallEtaleTopology A).obj ((upperStar A r).obj F) =>
    fun i : I => globalSectionsUpperStarMap A (j i) ((upperStar A r).obj F) s
  let component (i : I) := globalSectionsUpperStarMap A (r' i) ((upperStar A (ι i)).obj F) ≫
    (Sheaf.Γ (V i).smallEtaleTopology A).map ((squareUpperStarIso A (sq i)).hom.app F)
  have hcomp (i : I) : Function.Bijective (component i) := by
    have := h i
    exact ConcreteCategory.bijective_of_isIso (component i)
  have he : resY ∘ (globalSectionsUpperStarMap A r F) =
      Pi.map (fun i => (component i : _ → _)) ∘ resX := by
    funext s i
    exact (ConcreteCategory.congr_hom (globalSectionsUpperStarMap_comp_squareUpperStarIso A
      (sq i) F) s).symm
  have hresX : Function.Bijective resX :=
    bijective_globalSectionsUpperStarMap_of_finiteCoproduct ι hX F
  have hresY : Function.Bijective resY :=
    bijective_globalSectionsUpperStarMap_of_finiteCoproduct j hY ((upperStar A r).obj F)
  have hprod : Function.Bijective (Pi.map (fun i => (component i : _ → _))) :=
    Function.Bijective.piMap hcomp
  have hcomposite : Function.Bijective (resY ∘ (globalSectionsUpperStarMap A r F)) :=
    he.symm ▸ hprod.comp hresX
  exact (ConcreteCategory.isIso_iff_bijective (globalSectionsUpperStarMap A r F)).2
    ((hresY.of_comp_iff' (globalSectionsUpperStarMap A r F)).1 hcomposite)

private theorem isZero_cohomology_iff_subsingleton_sheafH {X : Scheme.{u}}
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℕ) :
    IsZero ((cohomology AddCommGrpCat.{u + 1} X (q : ℤ)).obj
      ((DerivedCategory.singleFunctor _ 0).obj F)) ↔ Subsingleton (Sheaf.H F q) := by
  let e := (Classical.choice (Scheme.nonempty_sheafH_extDerivedIso X q)).app F
  exact ⟨fun h => AddCommGrpCat.isZero_iff_subsingleton.1 (h.of_iso e),
    fun h => (AddCommGrpCat.isZero_iff_subsingleton.2 h).of_iso e.symm⟩

/-- Étale cohomology in a fixed degree vanishes on a finite coproduct if it vanishes on
all its summands. This also applies to the empty coproduct. -/
theorem isZero_cohomology_of_finiteCoproduct {I : Type u} [Finite I]
    {X : Scheme.{u}} {U : I → Scheme.{u}} (ι : ∀ i, U i ⟶ X)
    (hX : IsColimit (Cofan.mk X ι)) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (q : ℕ) (h : ∀ i, IsZero ((cohomology AddCommGrpCat.{u + 1} (U i) (q : ℤ)).obj
      ((DerivedCategory.singleFunctor _ 0).obj ((upperStar AddCommGrpCat.{u + 1} (ι i)).obj F)))) :
    IsZero ((cohomology AddCommGrpCat.{u + 1} X (q : ℤ)).obj
      ((DerivedCategory.singleFunctor _ 0).obj F)) := by
  apply (isZero_cohomology_iff_subsingleton_sheafH F q).2
  constructor
  intro a b
  apply (finiteCoproductCohomologyAssembly U X ι hX F q).injective
  funext i
  exact ((isZero_cohomology_iff_subsingleton_sheafH _ q).1 (h i)).elim _ _

end Langlands.AlgebraicGeometry
