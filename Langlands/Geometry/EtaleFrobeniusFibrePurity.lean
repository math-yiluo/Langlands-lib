import Langlands.Geometry.EtaleFrobeniusOpenPurityPasting

/-! # Purity at a point fibre -/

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
local notation "UC[" j ", " f "]" =>
  boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ j f
local notation "H[" f "]" => boundedConstructibleUpperShriek ℓ f
local notation "HC[" j ", " f "]" => boundedConstructibleUpperShriekComp_padicAlgCl ℓ j f
local notation "EUnit[" f "]" => boundedConstructibleUpperShriekUnitIsoOfEtale ℓ f
local notation "C[" s "]" =>
  boundedConstructiblePullbackSquareComparison (Profinite.padicAlgClRingObj ℓ) ℓ
    (IsPullback.toCommSq s)
-- Use the base projection of the same bundle as in the two-square comparison.
local notation "S" => SeparatedFiniteType.of (point Ω)

/-- The ordinary inverse image of a point endomorphism is the identity functor. -/
def pointUpperStarId (k : (S).base ⟶ (S).base) :
    (U[k]) ≅ 𝟭 (Realized ℓ (S).base.left) :=
  eqToIso (congrArg (fun q => (U[q])) (toPoint_ext k (𝟙 _))) ≪≫
    boundedConstructibleUpperStarId (Profinite.padicAlgClRingObj ℓ) ℓ (S).base

/-- The exceptional inverse image of a point endomorphism is the identity functor. -/
def pointUpperShriekId (k : (S).base ⟶ (S).base) :
    (H[k]) ≅ 𝟭 (Realized ℓ (S).base.left) :=
  eqToIso (congrArg (fun q => (H[q])) (toPoint_ext k (𝟙 _))) ≪≫
    boundedConstructibleUpperShriekId ℓ (S).base

/-- Purity on a point section of an étale morphism to the base point, compared with the
identity pullbacks. -/
def PointSheetPurityStatement {Y : SeparatedFiniteType Ω} (f : Y.base ⟶ (S).base)
    [Etale f.left] (j : (S).base ⟶ Y.base) [IsOpenImmersion j.left]
    (L : Realized ℓ (S).base.left) : Prop :=
  openEtalePurity (X := S) (Y := Y) (Z := S) j f L ≫
      (pointUpperShriekId (ℓ := ℓ) (j ≫ f)).hom.app L =
    (pointUpperStarId (ℓ := ℓ) (j ≫ f)).hom.app L

/-- Exceptional base change carries one étale purity orientation at the tensor unit to
the other, using the ordinary inverse images of tensor units. -/
def EtaleUnitBaseChangeStatement {X Y X' Y' : SeparatedFiniteType Ω}
    {f : Y.base ⟶ X.base} {g : X'.base ⟶ X.base}
    {f' : Y'.base ⟶ X'.base} {g' : Y'.base ⟶ Y.base}
    [Etale f.left] [Etale f'.left] (sf : IsPullback g' f' f g) : Prop :=
  (U[g']).map (EUnit[f]).inv ≫ upperShriekBaseChange ℓ sf (𝟙_ _) ≫
    (H[f']).map (η (U[g])) = η (U[g']) ≫ (EUnit[f']).inv

set_option maxHeartbeats 650000 in
private theorem pointFibreCounit_eq_baseChange_toPoint {X Y : SeparatedFiniteType Ω}
    (f : Y.base ⟶ X.base) (z : (S).base ⟶ Y.base) (k : (S).base ⟶ (S).base)
    (sq : IsPullback z (𝟙 (S).base) f (z ≫ f)) (q : IsPullback z k f (z ≫ f))
    (M : Realized ℓ X.base.left) :
    pointFibreCounit (ℓ := ℓ) (X := X) (Y := Y) f z sq M =
      upperShriekBaseChange ℓ q M ≫ (pointUpperShriekId (ℓ := ℓ) k).hom.app ((U[z ≫ f]).obj M) := by
  have hk : k = 𝟙 (S).base := toPoint_ext _ _
  subst k
  simp only [pointUpperShriekId, eqToIso_refl, Iso.refl_trans]
  exact pointFibreCounit_eq_upperShriekBaseChange (X := X) (Y := Y) f z sq M

set_option maxHeartbeats 650000 in
private theorem ordinaryBaseChange_toPoint {X Y : SeparatedFiniteType Ω}
    (f : Y.base ⟶ X.base) (z : (S).base ⟶ Y.base) (k : (S).base ⟶ (S).base)
    (q : IsPullback z k f (z ≫ f)) (M : Realized ℓ X.base.left) :
    (C[q]).inv.app M ≫ (pointUpperStarId (ℓ := ℓ) k).hom.app ((U[z ≫ f]).obj M) =
      (UC[z, f]).inv.app M := by
  have hk : k = 𝟙 (S).base := toPoint_ext _ _
  subst k
  simp only [pointUpperStarId, eqToIso_refl, Iso.refl_trans,
    boundedConstructiblePullbackSquareComparison_inv_app, Category.assoc]
  rw [boundedConstructibleUpperStarComp_id_left_app,
    eqToHom_trans, eqToHom_refl, Category.comp_id]

set_option maxHeartbeats 650000 in
private theorem etaleFibrePurity_iff_openEtalePurity {X Y Z : SeparatedFiniteType Ω}
    (f : Y.base ⟶ X.base) [Etale f.left] (j : Z.base ⟶ Y.base) [IsOpenImmersion j.left]
    (z : (S).base ⟶ Z.base) (sq : IsPullback z (𝟙 (S).base) (j ≫ f) (z ≫ (j ≫ f)))
    (M : Realized ℓ X.base.left) :
    EtaleFibrePurityStatement (X := X) (Y := Y) (Z := Z) f j z sq M ↔
      (U[z]).map (openEtalePurity (X := X) (Y := Y) (Z := Z) j f M) ≫
          pointFibreCounit (X := X) (Y := Z) (j ≫ f) z sq M =
        (UC[z, j ≫ f]).inv.app M := by
  constructor
  · intro h
    rw [openEtalePurity, (U[z]).map_comp, Category.assoc]
    rw [EtaleFibrePurityStatement] at h
    rw [h, ← (U[z]).map_comp_assoc, Iso.hom_inv_id_app, (U[z]).map_id, Category.id_comp]
  · intro h
    rw [EtaleFibrePurityStatement]
    apply (cancel_epi ((U[z]).map ((UC[j, f]).hom.app M))).1
    rw [← (U[z]).map_comp_assoc ((UC[j, f]).hom.app M) ((UC[j, f]).inv.app M),
      Iso.hom_inv_id_app, (U[z]).map_id, Category.id_comp, ← (U[z]).map_comp_assoc]
    exact h

private theorem pointFibre_comp {D : Type*} [Category D] {A B C E F : D}
    {a : A ⟶ B} {b : B ⟶ C} {c : C ⟶ F} {d : A ⟶ E} {e : E ⟶ C}
    {f : B ⟶ F} {g : E ⟶ F} {t : A ⟶ F}
    (hex : f = b ≫ c) (hp : a ≫ b = d ≫ e)
    (hs : e ≫ c = g) (ho : d ≫ g = t) :
    a ≫ f = t := by
  rw [hex, ← Category.assoc a b, hp, Category.assoc, hs, ho]

set_option maxHeartbeats 650000 in
private theorem etaleFibrePurity_of_paste {X Y Z Y' : SeparatedFiniteType Ω}
    (f : Y.base ⟶ X.base) [Etale f.left] (j : Z.base ⟶ Y.base) [IsOpenImmersion j.left]
    (z : (S).base ⟶ Z.base) (sq : IsPullback z (𝟙 (S).base) (j ≫ f) (z ≫ (j ≫ f)))
    {f' : Y'.base ⟶ (S).base} [Etale f'.left]
    {j' : (S).base ⟶ Y'.base} [IsOpenImmersion j'.left]
    (q : IsPullback z (j' ≫ f') (j ≫ f) (z ≫ (j ≫ f)))
    (M : Realized ℓ X.base.left)
    (hPaste : (U[z]).map (openEtalePurity (X := X) (Y := Y) (Z := Z) j f M) ≫
        upperShriekBaseChange ℓ q M =
      (C[q]).inv.app M ≫ openEtalePurity (X := S) (Y := Y') (Z := S) j' f'
        ((U[z ≫ (j ≫ f)]).obj M))
    (hSheet : PointSheetPurityStatement (Y := Y') f' j' ((U[z ≫ (j ≫ f)]).obj M)) :
    EtaleFibrePurityStatement (X := X) (Y := Y) (Z := Z) f j z sq M :=
  (etaleFibrePurity_iff_openEtalePurity (X := X) (Y := Y) (Z := Z) f j z sq M).2
    (pointFibre_comp
      (pointFibreCounit_eq_baseChange_toPoint (X := X) (Y := Z) (j ≫ f) z (j' ≫ f') sq q M)
      hPaste hSheet
      (ordinaryBaseChange_toPoint (X := X) (Y := Z) (j ≫ f) z (j' ≫ f') q M))

/-- The unit base-change equation and normalization on a point section imply the
point-fibre purity equation at every coefficient on which the sheet is normalized. -/
def EtaleFibrePurityOfPointSheetStatement {X Y Z Y' : SeparatedFiniteType Ω}
    (f : Y.base ⟶ X.base) [Etale f.left] (j : Z.base ⟶ Y.base) [IsOpenImmersion j.left]
    (z : (S).base ⟶ Z.base) (sq : IsPullback z (𝟙 (S).base) (j ≫ f) (z ≫ (j ≫ f)))
    {f' : Y'.base ⟶ (S).base} [Etale f'.left] {g' : Y'.base ⟶ Y.base}
    {j' : (S).base ⟶ Y'.base} [IsOpenImmersion j'.left]
    (sf : IsPullback g' f' f (z ≫ (j ≫ f))) (_ : IsPullback z j' j g') : Prop :=
  EtaleUnitBaseChangeStatement (ℓ := ℓ) (X := X) (Y := Y) (X' := S) (Y' := Y') sf →
  ∀ M : Realized ℓ X.base.left,
    PointSheetPurityStatement (Y := Y') f' j' ((U[z ≫ (j ≫ f)]).obj M) →
    EtaleFibrePurityStatement (X := X) (Y := Y) (Z := Z) f j z sq M

set_option maxHeartbeats 650000 in
/-- The point-fibre comparison follows from the unit base-change equation and normalization
of purity on the chosen point section of the étale fibre. -/
theorem etaleFibrePurity_of_pointSheet {X Y Z Y' : SeparatedFiniteType Ω}
    (f : Y.base ⟶ X.base) [Etale f.left] (j : Z.base ⟶ Y.base) [IsOpenImmersion j.left]
    (z : (S).base ⟶ Z.base) (sq : IsPullback z (𝟙 (S).base) (j ≫ f) (z ≫ (j ≫ f)))
    {f' : Y'.base ⟶ (S).base} [Etale f'.left] {g' : Y'.base ⟶ Y.base}
    {j' : (S).base ⟶ Y'.base} [IsOpenImmersion j'.left]
    (sf : IsPullback g' f' f (z ≫ (j ≫ f))) (sj : IsPullback z j' j g')
    : EtaleFibrePurityOfPointSheetStatement (ℓ := ℓ) (X := X) (Y := Y) (Z := Z)
      (Y' := Y') f j z sq sf sj := by
  intro hUnit M hSheet
  exact etaleFibrePurity_of_paste (X := X) (Y := Y) (Z := Z) (Y' := Y') f j z sq
    (sj.paste_vert sf) M
    (openEtalePurity_baseChange_of_unit (X := X) (Y := Y) (Z := Z) (X' := S)
      (Y' := Y') (Z' := S) sf sj hUnit M) hSheet

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
