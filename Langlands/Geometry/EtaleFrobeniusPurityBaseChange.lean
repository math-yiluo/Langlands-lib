import Langlands.Geometry.EtaleFrobeniusContractingStalk
import WeilConjectures.TraceFormula.PurityBaseChange
import WeilConjectures.TraceFormula.PurityBaseChangeRestriction

/-! # Base change for the étale purity comparison -/

noncomputable section

universe u

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory Limits MonoidalCategory Functor.OplaxMonoidal
open _root_.AlgebraicGeometry.ProEtale
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open LambdaAdicRealization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Ω : Type u} [Field Ω] {ℓ : ℕ} [Fact ℓ.Prime]
  [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

local notation "U[" f "]" => boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f
local notation "H[" f "]" => boundedConstructibleUpperShriek ℓ f
local notation "E[" f "]" => boundedConstructibleUpperStarIsoUpperShriekOfEtale ℓ f
local notation "EUnit[" f "]" => boundedConstructibleUpperShriekUnitIsoOfEtale ℓ f
local notation "O[" f "]" => boundedConstructibleUpperShriekIsoUpperStar_padicAlgCl ℓ f
local notation "C[" s "]" =>
  boundedConstructiblePullbackSquareComparison (Profinite.padicAlgClRingObj ℓ) ℓ
    (IsPullback.toCommSq s)

/-- The point-fibre counit is exceptional base change followed by the identity comparison. -/
theorem pointFibreCounit_eq_upperShriekBaseChange {X Y : SeparatedFiniteType Ω}
    (g : Y.base ⟶ X.base) (z : RationalPoint Y.base)
    (sq : IsPullback z (𝟙 (point Ω)) g (z ≫ g)) (M : Realized ℓ X.base.left) :
    pointFibreCounit (ℓ := ℓ) (X := X) (Y := Y) g z sq M =
      upperShriekBaseChange ℓ sq M ≫
        (boundedConstructibleUpperShriekId ℓ (point Ω)).hom.app ((U[z ≫ g]).obj M) := by
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
  unfold pointFibreCounit upperShriekBaseChange
  rw [show (asIso (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq)).inv.app
      ((H[g]).obj M) =
        inv ((boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq).app
          ((H[g]).obj M)) from NatIso.isIso_inv_app _ _]
  rfl

private theorem etalePurity_hom_app {X Y : SeparatedFiniteType Ω}
    (f : X.base ⟶ Y.base) [Etale f.left] (M : Realized ℓ Y.base.left) :
    (E[f]).hom.app M = (ρ_ ((U[f]).obj M)).inv ≫
      ((U[f]).obj M ◁ (EUnit[f]).inv) ≫ upperShriekUnitTensorMap ℓ f M := by
  simp only [boundedConstructibleUpperStarIsoUpperShriekOfEtale, Iso.trans_hom,
    NatTrans.comp_app, Iso.symm_hom, Functor.rightUnitor_inv_app, Functor.leftUnitor_hom_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.mapIso_hom,
    rightUnitorNatIso, asIso_hom, Category.id_comp]
  change (ρ_ ((U[f]).obj M)).inv ≫
    ((U[f]).obj M ◁ (EUnit[f]).inv) ≫ upperShriekUnitTensorMap ℓ f M ≫ 𝟙 _ = _
  rw [Category.comp_id]

/-- For a cartesian square of étale maps, preservation of the normalized orientation of
the tensor unit implies preservation of the purity comparison at every coefficient. -/
def EtalePurityBaseChangeStatement {X Y X' Y' : SeparatedFiniteType Ω}
    {f : X.base ⟶ Y.base} {g : Y'.base ⟶ Y.base}
    {f' : X'.base ⟶ Y'.base} {g' : X'.base ⟶ X.base}
    [Etale f.left] [Etale f'.left] (sq : IsPullback g' f' f g) : Prop :=
  ((U[g']).map (EUnit[f]).inv ≫ upperShriekBaseChange ℓ sq (𝟙_ _) ≫
    (H[f']).map (η (U[g])) = η (U[g']) ≫ (EUnit[f']).inv) →
  ∀ M : Realized ℓ Y.base.left,
    (U[g']).map ((E[f]).hom.app M) ≫ upperShriekBaseChange ℓ sq M =
      (C[sq]).inv.app M ≫ (E[f']).hom.app ((U[g]).obj M)

set_option maxHeartbeats 650000 in
/-- The projection formula base change transports the purity comparison at each coefficient. -/
theorem etalePurity_baseChange_of_unit {X Y X' Y' : SeparatedFiniteType Ω}
    {f : X.base ⟶ Y.base} {g : Y'.base ⟶ Y.base}
    {f' : X'.base ⟶ Y'.base} {g' : X'.base ⟶ X.base}
    [Etale f.left] [Etale f'.left] (sq : IsPullback g' f' f g)
    (hUnit : (U[g']).map (EUnit[f]).inv ≫ upperShriekBaseChange ℓ sq (𝟙_ _) ≫
      (H[f']).map (η (U[g])) = η (U[g']) ≫ (EUnit[f']).inv)
    (M : Realized ℓ Y.base.left) :
    (U[g']).map ((E[f]).hom.app M) ≫ upperShriekBaseChange ℓ sq M =
      (C[sq]).inv.app M ≫ (E[f']).hom.app ((U[g]).obj M) := by
  let c : (U[g']).obj ((U[f]).obj M) ⟶ (U[f']).obj ((U[g]).obj M) :=
    (C[sq]).inv.app M
  rw [etalePurity_hom_app (X := X) (Y := Y), etalePurity_hom_app (X := X') (Y := Y'),
    Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    map_upperShriekUnitTensorMap_comp_upperShriekBaseChange]
  change (U[g']).map (ρ_ ((U[f]).obj M)).inv ≫ _
      ≫ δ (U[g']) _ _ ≫ (c ▷ _) ≫ _ ≫ _ = c ≫ _
  rw [← δ_natural_right_assoc, whisker_exchange_assoc c ((U[g']).map (EUnit[f]).inv),
    ← whiskerLeft_comp_assoc, hUnit, whiskerLeft_comp_assoc,
    ← whisker_exchange_assoc c (η (U[g'])), ← Functor.OplaxMonoidal.right_unitality_assoc,
    ← rightUnitor_inv_naturality_assoc]

set_option maxHeartbeats 650000 in
/-- Base change carries the exceptional comparison for an open immersion to the ordinary
pullback comparison and the open comparison on the fibre. -/
theorem openPurity_baseChange {X Y X' Y' : SeparatedFiniteType Ω}
    {j : X.base ⟶ Y.base} {g : Y'.base ⟶ Y.base}
    {j' : X'.base ⟶ Y'.base} {g' : X'.base ⟶ X.base}
    [IsOpenImmersion j.left] [IsOpenImmersion j'.left] (sq : IsPullback g' j' j g)
    (M : Realized ℓ Y.base.left) :
    (U[g']).map ((O[j]).inv.app M) ≫ upperShriekBaseChange ℓ sq M =
      (C[sq]).inv.app M ≫ (O[j']).inv.app ((U[g]).obj M) := by
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
  have h := Adjunction.exceptionalBaseChange_eq_of_exchangeLeft
    (boundedConstructibleUpperShriekAdjunction ℓ j)
    (boundedConstructibleUpperShriekAdjunction ℓ j')
    (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction
      (Profinite.padicAlgClRingObj ℓ) ℓ j)
    (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction
      (Profinite.padicAlgClRingObj ℓ) ℓ j')
    (boundedConstructibleLowerShriekIsoOpenImmersionLowerShriek_padicAlgCl ℓ j)
    (boundedConstructibleLowerShriekIsoOpenImmersionLowerShriek_padicAlgCl ℓ j')
    (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq)
    (boundedConstructiblePullbackSquareComparison (Profinite.padicAlgClRingObj ℓ) ℓ
      sq.toCommSq.flip)
    (boundedConstructibleOpenImmersionLowerShriekBaseChange' (Profinite.padicAlgClRingObj ℓ) ℓ
      sq.toCommSq)
    (boundedConstructibleOpenImmersionLowerShriekBaseChange'_eq_exchangeLeft _ ℓ sq.toCommSq)
    (boundedConstructibleLowerShriekBaseChange_padicAlgCl_of_isOpenImmersion ℓ sq) M
  rw [upperShriekBaseChange_eq_exceptionalBaseChange ℓ sq M, h,
    boundedConstructiblePullbackSquareComparison_flip ℓ sq.toCommSq]
  change (U[g']).map ((O[j]).inv.app M) ≫
    (U[g']).map ((O[j]).hom.app M) ≫ (C[sq]).inv.app M ≫
      (O[j']).inv.app ((U[g]).obj M) = _
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, (U[g']).map_id, Category.id_comp]

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
