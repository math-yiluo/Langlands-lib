import Langlands.Correspondence.Laumon.RelativeClassPullback
import Langlands.Correspondence.Laumon.RelativeSupportedSpecialization
import WeilConjectures.TraceFormula.ExceptionalKunnethRestriction

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "D" V => Dᵇc(Over.left V)⟦Λ⟧
local notation "L" => boundedConstructibleUpperStar Λ ℓ
local notation "R" => boundedConstructibleUpperShriek ℓ
local notation "Rcomp" => boundedConstructibleUpperShriekComp_padicAlgCl ℓ
local notation "ε" f => pullbackUnitIso ℓ f
local notation "δ" f => boundedConstructibleUpperShriekUnitIso_padicAlgCl ℓ f
local notation "τ" f => boundedConstructibleUpperShriekIsoUpperStar_padicAlgCl ℓ f

variable {W X W' X' : Over (Spec (.of k))}
  [LocallyOfFiniteType W.hom] [QuasiCompact W.hom] [IsSeparated W.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType W'.hom] [QuasiCompact W'.hom] [IsSeparated W'.hom]
  [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
  {j : W ⟶ X} {g : X' ⟶ X} {j' : W' ⟶ X'} {v : W' ⟶ W}
  [IsOpenImmersion j.left] [IsOpenImmersion j'.left]

private theorem upperShriekBaseChange_open_formula (sq : IsPullback v j' j g) (K : D X) :
    upperShriekBaseChange ℓ sq K =
      (L v).map ((τ j).hom.app K) ≫
        (boundedConstructiblePullbackSquareComparison Λ ℓ sq.toCommSq.flip).hom.app K ≫
        (τ j').inv.app ((L g).obj K) := by
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
  rw [upperShriekBaseChange_eq_exceptionalBaseChange]
  have h := Adjunction.exceptionalBaseChange_eq_of_exchangeLeft
    (boundedConstructibleUpperShriekAdjunction ℓ j)
    (boundedConstructibleUpperShriekAdjunction ℓ j')
    (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction Λ ℓ j)
    (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction Λ ℓ j')
    (boundedConstructibleLowerShriekIsoOpenImmersionLowerShriek_padicAlgCl ℓ j)
    (boundedConstructibleLowerShriekIsoOpenImmersionLowerShriek_padicAlgCl ℓ j')
    (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq)
    (boundedConstructiblePullbackSquareComparison Λ ℓ sq.toCommSq.flip)
    (boundedConstructibleOpenImmersionLowerShriekBaseChange' Λ ℓ sq.toCommSq)
    (boundedConstructibleOpenImmersionLowerShriekBaseChange'_eq_exchangeLeft Λ ℓ sq.toCommSq)
    (boundedConstructibleLowerShriekBaseChange_padicAlgCl_of_isOpenImmersion ℓ sq) K
  simpa only [boundedConstructibleUpperShriekIsoUpperStar_padicAlgCl_eq_conjugate] using h

/-- The inverse open-purity unit `ℚ̄_ℓ,W ⟶ Rj^! ℚ̄_ℓ,X` of an open immersion `j`, written as the
unit of the monoidal pullback followed by the identification `j^* ≅ Rj^!`. -/
def openUnitClass (j : W ⟶ X) [IsOpenImmersion j.left] : 𝟙_ (D W) ⟶ (R j).obj (𝟙_ (D X)) :=
  (ε j).hom ≫ (τ j).inv.app (𝟙_ (D X))

/-- The class `openUnitClass` is the inverse of the open-purity isomorphism of weil-conjectures. -/
theorem openUnitIso_inv (j : W ⟶ X) [IsOpenImmersion j.left] :
    (δ j).inv = openUnitClass ℓ j :=
  rfl

/-- In a cartesian square of open immersions the inverse open-purity unit
pulls back to the inverse open-purity unit on the new support. -/
theorem pullbackRelativeClass_openUnitClass (sq : IsPullback v j' j g) :
    pullbackRelativeClass ℓ sq (openUnitClass ℓ j) =
      openUnitClass ℓ j' ≫ (R j').map (ε g).hom := by
  have hn := (τ j').inv.naturality (ε g).hom
  simp only [pullbackRelativeClass, upperShriekBaseChange_open_formula, openUnitClass,
    Functor.map_comp, Category.assoc]
  rw [← (L v).map_comp_assoc ((τ j).inv.app (𝟙_ (D X))) ((τ j).hom.app (𝟙_ (D X))),
    Iso.inv_hom_id_app, (L v).map_id, Category.id_comp,
    reassoc_of% (pullbackUnitIso_square_hom ℓ sq.toCommSq.flip), hn]

variable {T T' : Over (Spec (.of k))}
  [LocallyOfFiniteType T.hom] [QuasiCompact T.hom] [IsSeparated T.hom]
  [LocallyOfFiniteType T'.hom] [QuasiCompact T'.hom] [IsSeparated T'.hom]

/-- Restriction of a relative class along an open immersion of its source. -/
def restrictRelativeClass (j : W ⟶ X) [IsOpenImmersion j.left] (f : X ⟶ T) {C : D T}
    (γ : 𝟙_ (D X) ⟶ (R f).obj C) : 𝟙_ (D W) ⟶ (R (j ≫ f)).obj C :=
  openUnitClass ℓ j ≫ (R j).map γ ≫ (Rcomp j f).inv.app C

/-- Restriction of a relative class along an open immersion commutes with
cartesian base change. -/
theorem pullback_restrictRelativeClass
    {f : X ⟶ T} {f' : X' ⟶ T'} {a : T' ⟶ T}
    (sf : IsPullback g f' f a) (sj : IsPullback v j' j g) {C : D T}
    (γ : 𝟙_ (D X) ⟶ (R f).obj C) :
    pullbackRelativeClass ℓ (sj.paste_vert sf) (restrictRelativeClass ℓ j f γ) =
      restrictRelativeClass ℓ j' f' (pullbackRelativeClass ℓ sf γ) := by
  rw [← cancel_mono ((Rcomp j' f').hom.app ((L a).obj C))]
  simp only [restrictRelativeClass, Category.assoc, Iso.inv_hom_id_app]
  rw [← Category.assoc (openUnitClass ℓ j) ((R j).map γ)]
  erw [pullbackRelativeClass_paste_vert ℓ sf sj (openUnitClass ℓ j ≫ (R j).map γ)]
  rw [pullbackRelativeClass_naturality ℓ sj (openUnitClass ℓ j) γ,
    pullbackRelativeClass_openUnitClass ℓ sj]
  simp only [pullbackRelativeClass, Category.assoc, Functor.map_comp, Functor.comp_obj,
    Category.comp_id]

/-- On a rational fibre the restriction of the relative class is the Borel–Moore
restriction to the fibre of the open support. -/
theorem relativeFibreSection_restrictOpen
    {f : X ⟶ T} {a : RationalPoint T}
    (sf : IsPullback g (toPoint X') f a) (sj : IsPullback v j' j g)
    (st : IsPullback v (toPoint W') (j ≫ f) a)
    (γ : 𝟙_ (D X) ⟶ (R f).obj (𝟙_ (D T))) :
    relativeFibreSection ℓ st (restrictRelativeClass ℓ j f γ) =
      (relativeFibreSection ℓ sf γ).restrict j' := by
  rw [relativeFibreSection_paste_vert ℓ sf sj st, pullback_restrictRelativeClass ℓ sf sj,
    BorelMooreSection.restrict, dualizingComplexComp_hom_eq, openUnitIso_inv]
  simp only [restrictRelativeClass, openUnitClass, relativeFibreSection, pullbackRelativeClass,
    Functor.map_comp, Category.assoc, Iso.inv_hom_id_app_assoc]
  rfl

end Langlands.Henniart.Laumon
