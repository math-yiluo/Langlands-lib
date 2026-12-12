import Langlands.Geometry.EtaleFrobeniusPurityBaseChange

/-! # Purity base change through an open restriction -/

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
local notation "UC[" j ", " f "]" =>
  boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ j f
local notation "HC[" j ", " f "]" => boundedConstructibleUpperShriekComp_padicAlgCl ℓ j f
local notation "E[" f "]" => boundedConstructibleUpperStarIsoUpperShriekOfEtale ℓ f
local notation "EUnit[" f "]" => boundedConstructibleUpperShriekUnitIsoOfEtale ℓ f
local notation "O[" f "]" => boundedConstructibleUpperShriekIsoUpperStar_padicAlgCl ℓ f
local notation "C[" s "]" =>
  boundedConstructiblePullbackSquareComparison (Profinite.padicAlgClRingObj ℓ) ℓ
    (IsPullback.toCommSq s)

/-- The purity map for an étale exceptional leg preceded by an open immersion. -/
def openEtalePurity {X Y Z : SeparatedFiniteType Ω} (j : Z.base ⟶ Y.base) (f : Y.base ⟶ X.base)
    [IsOpenImmersion j.left] [Etale f.left] (M : Realized ℓ X.base.left) :
    (U[j ≫ f]).obj M ⟶ (H[j ≫ f]).obj M :=
  (UC[j, f]).hom.app M ≫ (U[j]).map ((E[f]).hom.app M) ≫
    (O[j]).inv.app ((H[f]).obj M) ≫ (HC[j, f]).inv.app M

private theorem commSq_paste_four {D : Type*} [Category D]
    {A B C E F G H I J : D}
    {a : A ⟶ B} {b : B ⟶ C} {c : C ⟶ F} {d : F ⟶ J}
    {e : B ⟶ E} {f : E ⟶ F} {g : A ⟶ G} {h : G ⟶ E}
    {i : E ⟶ H} {j : H ⟶ J} {k : G ⟶ I} {l : I ⟶ H}
    (topLeft : CommSq a g e h) (topRight : CommSq b e c f)
    (bottomLeft : CommSq h k i l) (bottomRight : CommSq f i d j) :
    a ≫ b ≫ c ≫ d = g ≫ k ≫ l ≫ j := by
  have outer := (topLeft.horiz_comp topRight).vert_comp (bottomLeft.horiz_comp bottomRight)
  simpa only [Category.assoc] using outer.w

section Pasting

variable {X Y Z X' Y' Z' : SeparatedFiniteType Ω}
    {f : Y.base ⟶ X.base} {g : X'.base ⟶ X.base}
    {f' : Y'.base ⟶ X'.base} {g' : Y'.base ⟶ Y.base}
    {j : Z.base ⟶ Y.base} {j' : Z'.base ⟶ Y'.base} {gZ : Z'.base ⟶ Z.base}
    [Etale f.left] [Etale f'.left] [IsOpenImmersion j.left] [IsOpenImmersion j'.left]

omit [Etale f'.left] [IsOpenImmersion j'.left] in
set_option maxHeartbeats 650000 in
private theorem openEtalePurity_paste_left
    (sf : IsPullback g' f' f g) (sj : IsPullback gZ j' j g') (M : Realized ℓ X.base.left) :
    (U[gZ]).map (openEtalePurity (X := X) (Y := Y) (Z := Z) j f M) ≫
        upperShriekBaseChange ℓ (sj.paste_vert sf) M ≫
          (HC[j', f']).hom.app ((U[g]).obj M) =
      (U[gZ]).map ((UC[j, f]).hom.app M) ≫
        (U[gZ]).map ((U[j]).map ((E[f]).hom.app M)) ≫
        (U[gZ]).map ((O[j]).inv.app ((H[f]).obj M)) ≫
        upperShriekBaseChange ℓ sj ((H[f]).obj M) ≫
        (H[j']).map (upperShriekBaseChange ℓ sf M) := by
  rw [upperShriekBaseChange_paste_vert ℓ sf sj M]
  simp only [openEtalePurity, Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc (U[gZ]) ((HC[j, f]).inv.app M),
    Iso.inv_hom_id_app (HC[j, f]), (U[gZ]).map_id, Category.id_comp]

omit [Etale f.left] [IsOpenImmersion j.left] in
set_option maxHeartbeats 650000 in
private theorem openEtalePurity_paste_right
    (sf : IsPullback g' f' f g) (sj : IsPullback gZ j' j g') (M : Realized ℓ X.base.left) :
    (C[sj.paste_vert sf]).inv.app M ≫
        openEtalePurity (X := X') (Y := Y') (Z := Z') j' f' ((U[g]).obj M) ≫
          (HC[j', f']).hom.app ((U[g]).obj M) =
      (U[gZ]).map ((UC[j, f]).hom.app M) ≫
        (C[sj]).inv.app ((U[f]).obj M) ≫ (U[j']).map ((C[sf]).inv.app M) ≫
        (U[j']).map ((E[f']).hom.app ((U[g]).obj M)) ≫
        (O[j']).inv.app ((H[f']).obj ((U[g]).obj M)) := by
  have hStar := boundedConstructiblePullbackSquareComparison_inv_app_paste_vert ℓ
    (sj.paste_vert sf).toCommSq sj.toCommSq sf.toCommSq rfl rfl M
  rw [boundedConstructibleUpperStarCompOfEq_rfl,
    boundedConstructibleUpperStarCompOfEq_rfl] at hStar
  rw [hStar]
  simp only [openEtalePurity, Category.assoc]
  have hEnd : (O[j']).inv.app ((H[f']).obj ((U[g]).obj M)) ≫
      (HC[j', f']).inv.app ((U[g]).obj M) ≫ (HC[j', f']).hom.app ((U[g]).obj M) =
      (O[j']).inv.app ((H[f']).obj ((U[g]).obj M)) := by
    rw [Iso.inv_hom_id_app (HC[j', f'])]
    exact Category.comp_id _
  rw [hEnd, Iso.inv_hom_id_app_assoc (UC[j', f'])]

omit [Etale f.left] [Etale f'.left] [IsOpenImmersion j.left] [IsOpenImmersion j'.left] in
private theorem ordinaryPullback_naturality_square (sj : IsPullback gZ j' j g')
    {L N : Realized ℓ Y.base.left} (e : L ⟶ N) :
    CommSq ((U[gZ]).map ((U[j]).map e)) ((C[sj]).inv.app L)
      ((C[sj]).inv.app N) ((U[j']).map ((U[g']).map e)) :=
  ⟨(C[sj]).inv.naturality e⟩

omit [Etale f.left] [Etale f'.left] [IsOpenImmersion j.left] in
private theorem openPurity_naturality_square {L N : Realized ℓ Y'.base.left} (e : L ⟶ N) :
    CommSq ((O[j']).inv.app L) ((U[j']).map e) ((H[j']).map e) ((O[j']).inv.app N) :=
  ⟨((O[j']).inv.naturality e).symm⟩

omit [Etale f.left] [Etale f'.left] in
set_option maxHeartbeats 650000 in
private theorem openEtalePurity_paste_middle
    (sj : IsPullback gZ j' j g') {L N : Realized ℓ Y.base.left}
    {L' N' : Realized ℓ Y'.base.left} {e : L ⟶ N} {e' : L' ⟶ N'}
    {r : (U[g']).obj L ⟶ L'} {b : (U[g']).obj N ⟶ N'}
    (hEtale : CommSq ((U[g']).map e) r b e') :
    (U[gZ]).map ((U[j]).map e) ≫ (U[gZ]).map ((O[j]).inv.app N) ≫
        upperShriekBaseChange ℓ sj N ≫ (H[j']).map b =
      (C[sj]).inv.app L ≫ (U[j']).map r ≫ (U[j']).map e' ≫ (O[j']).inv.app N' := by
  have hOpen := openPurity_baseChange (X := Z) (Y := Y)
    (X' := Z') (Y' := Y') sj N
  exact commSq_paste_four
    (ordinaryPullback_naturality_square (Y := Y) (Z := Z) (Y' := Y') (Z' := Z') sj e)
    ⟨hOpen⟩ ((U[j']).map_commSq hEtale)
    (openPurity_naturality_square (Y' := Y') (Z' := Z') (j' := j') b)

omit [IsOpenImmersion j.left] [IsOpenImmersion j'.left] in
private theorem etalePurity_baseChange_square_of_unit (sf : IsPullback g' f' f g)
    (hUnit : (U[g']).map (EUnit[f]).inv ≫ upperShriekBaseChange ℓ sf (𝟙_ _) ≫
      (H[f']).map (η (U[g])) = η (U[g']) ≫ (EUnit[f']).inv)
    (M : Realized ℓ X.base.left) :
    CommSq ((U[g']).map ((E[f]).hom.app M)) ((C[sf]).inv.app M)
      (upperShriekBaseChange ℓ sf M) ((E[f']).hom.app ((U[g]).obj M)) :=
  ⟨etalePurity_baseChange_of_unit (X := Y) (Y := X) (X' := Y') (Y' := X') sf hUnit M⟩

/-- Compatibility of an étale purity comparison with base change at the unit also gives
compatibility after preceding the exceptional leg by an open immersion. -/
def OpenEtalePurityBaseChangeStatement {X Y Z X' Y' Z' : SeparatedFiniteType Ω}
    {f : Y.base ⟶ X.base} {g : X'.base ⟶ X.base}
    {f' : Y'.base ⟶ X'.base} {g' : Y'.base ⟶ Y.base}
    {j : Z.base ⟶ Y.base} {j' : Z'.base ⟶ Y'.base} {gZ : Z'.base ⟶ Z.base}
    [Etale f.left] [Etale f'.left] [IsOpenImmersion j.left] [IsOpenImmersion j'.left]
    (sf : IsPullback g' f' f g) (sj : IsPullback gZ j' j g') : Prop :=
  ((U[g']).map (EUnit[f]).inv ≫ upperShriekBaseChange ℓ sf (𝟙_ _) ≫
    (H[f']).map (η (U[g])) = η (U[g']) ≫ (EUnit[f']).inv) →
  ∀ M : Realized ℓ X.base.left,
    (U[gZ]).map (openEtalePurity (X := X) (Y := Y) (Z := Z) j f M) ≫
        upperShriekBaseChange ℓ (sj.paste_vert sf) M =
      (C[sj.paste_vert sf]).inv.app M ≫
        openEtalePurity (X := X') (Y := Y') (Z := Z') j' f' ((U[g]).obj M)

set_option maxHeartbeats 650000 in
/-- The two vertical pasting formulas and naturality give the open-restriction comparison. -/
theorem openEtalePurity_baseChange_of_unit
    (sf : IsPullback g' f' f g) (sj : IsPullback gZ j' j g')
    (hUnit : (U[g']).map (EUnit[f]).inv ≫ upperShriekBaseChange ℓ sf (𝟙_ _) ≫
      (H[f']).map (η (U[g])) = η (U[g']) ≫ (EUnit[f']).inv)
    (M : Realized ℓ X.base.left) :
    (U[gZ]).map (openEtalePurity (X := X) (Y := Y) (Z := Z) j f M) ≫
        upperShriekBaseChange ℓ (sj.paste_vert sf) M =
      (C[sj.paste_vert sf]).inv.app M ≫
        openEtalePurity (X := X') (Y := Y') (Z := Z') j' f' ((U[g]).obj M) := by
  apply (cancel_mono ((HC[j', f']).hom.app ((U[g]).obj M))).1
  simp only [Category.assoc]
  rw [openEtalePurity_paste_left (X := X) (Y := Y) (Z := Z) (X' := X')
    (Y' := Y') (Z' := Z') sf sj M,
    openEtalePurity_paste_right (X := X) (Y := Y) (Z := Z) (X' := X')
      (Y' := Y') (Z' := Z') sf sj M]
  have h := openEtalePurity_paste_middle (Y := Y) (Z := Z) (Y' := Y') (Z' := Z') sj
    (etalePurity_baseChange_square_of_unit (X := X) (Y := Y) (X' := X') (Y' := Y') sf hUnit M)
  exact congrArg ((U[gZ]).map ((UC[j, f]).hom.app M) ≫ ·) h

end Pasting

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
