import Langlands.Correspondence.Laumon.ConstantSupportedClass
import WeilConjectures.SmoothPurity.UpperShriekBaseChangePasting
import WeilConjectures.TraceFormula.PurityTensorMapDualizable

/-!
# Exceptional exchange with coefficients from the field

The base-change map at the unit can be read using a fixed complex on the
ground field on the source side. The composition comparisons then give
equality after restriction whenever two base-change squares become equal.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "D[" W "]" => Dᵇc(Over.left W)⟦Λ⟧
local notation "L[" f "]" => boundedConstructibleUpperStar Λ ℓ f
local notation "E[" f "]" => boundedConstructibleUpperShriek ℓ f
local notation "C[" f "," g "]" => boundedConstructibleUpperStarComp Λ ℓ f g
local notation "unit(" W ")" => (𝟙_ D[W])
local notation "ε" => Functor.Monoidal.εIso

variable {X Y X' Y' : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
  [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom] [IsSeparated Y'.hom]
  {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X}

/-- Exceptional exchange at the unit, with the input pulled back from a fixed coefficient
on the field. -/
def upperShriekExchangeFromPoint (sq : IsPullback g' f' f g)
    {T : Dᵇc((point k).left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    (e : L[toPoint X].obj T ⟶ E[f].obj unit(Y)) :
    L[toPoint X'].obj T ⟶ E[f'].obj unit(Y') :=
  (upperStarFromPointIso ℓ T g').inv ≫ L[g'].map e ≫
    upperShriekBaseChange ℓ sq unit(Y) ≫ E[f'].map (ε L[g]).inv

theorem upperShriekExchangeFromPoint_congr
    {h : Y' ⟶ Y} {h' : X' ⟶ X}
    (sqg : IsPullback g' f' f g) (sqh : IsPullback h' f' f h)
    (hg : g = h) (hg' : g' = h')
    {T : Dᵇc((point k).left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    (e : L[toPoint X].obj T ⟶ E[f].obj unit(Y)) :
    upperShriekExchangeFromPoint ℓ sqg e = upperShriekExchangeFromPoint ℓ sqh e := by
  subst h h'
  rfl

section Pasting

variable {X'' Y'' : Over (Spec (.of k))}
  [LocallyOfFiniteType X''.hom] [QuasiCompact X''.hom] [IsSeparated X''.hom]
  [LocallyOfFiniteType Y''.hom] [QuasiCompact Y''.hom] [IsSeparated Y''.hom]
  {f'' : X'' ⟶ Y''} {v : Y'' ⟶ Y'} {v' : X'' ⟶ X'}
  {T : Dᵇc((point k).left)⟦Profinite.padicAlgClRingObj ℓ⟧}

set_option backward.isDefEq.respectTransparency false in
private lemma upperStarFromPointIso_inv_comp
    (a : X'' ⟶ X') (b : X' ⟶ X) :
    (upperStarFromPointIso ℓ T (a ≫ b)).inv ≫ C[a,b].hom.app (L[toPoint X].obj T) =
      (upperStarFromPointIso ℓ T a).inv ≫ L[a].map (upperStarFromPointIso ℓ T b).inv := by
  rw [← cancel_mono (L[a].map (upperStarFromPointIso ℓ T b).hom ≫
    (upperStarFromPointIso ℓ T a).hom)]
  simp only [Category.assoc, upperStarFromPointIso_paste, Iso.inv_hom_id, ← L[a].map_comp_assoc]
  rw [L[a].map_id, Category.id_comp, Iso.inv_hom_id]

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exchange with fixed coefficient respects horizontal composition of cartesian squares. -/
theorem upperShriekExchangeFromPoint_paste (sq₁ : IsPullback v' f'' f' v)
    (sq₂ : IsPullback g' f' f g) (e : L[toPoint X].obj T ⟶ E[f].obj unit(Y)) :
    upperShriekExchangeFromPoint ℓ sq₁ (upperShriekExchangeFromPoint ℓ sq₂ e) =
      upperShriekExchangeFromPoint ℓ (sq₁.paste_horiz sq₂) e := by
  have hs := C[v',g'].hom.naturality e
  have hu := (upperShriekBaseChangeNatTrans ℓ sq₁).naturality (ε L[g]).inv
  simp only [Functor.comp_map, ← upperShriekBaseChange_eq_upperShriekBaseChangeNatTrans_app]
    at hs hu
  have hunit : C[v,g].inv.app unit(Y) ≫ (ε L[v ≫ g]).inv =
      L[v].map (ε L[g]).inv ≫ (ε L[v]).inv := by
    rw [← boundedConstructibleUpperStarComp_hom_app_unit ℓ v g, Iso.inv_hom_id_app_assoc]
  have htarget : E[f''].map (C[v,g].inv.app unit(Y)) ≫ E[f''].map (ε L[v ≫ g]).inv =
      E[f''].map (L[v].map (ε L[g]).inv) ≫ E[f''].map (ε L[v]).inv := by
    rw [← E[f''].map_comp, hunit, E[f''].map_comp]
  simp only [upperShriekExchangeFromPoint, Functor.map_comp, Category.assoc]
  rw [upperShriekBaseChange_paste_horiz ℓ sq₁ sq₂ unit(Y)]
  simp only [Category.assoc]
  rw [reassoc_of% hs, reassoc_of% (upperStarFromPointIso_inv_comp ℓ (T := T) v' g'),
    htarget, ← reassoc_of% hu]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normalized maps associated to two squares agree after pulling back to a square
on which their horizontal arrows agree. Invertibility is required on that last square. -/
theorem upperStar_map_upperShriekExchangeFromPoint_eq
    {h : Y' ⟶ Y} {h' : X' ⟶ X}
    (sq₁ : IsPullback v' f'' f' v) (sqg : IsPullback g' f' f g) (sqh : IsPullback h' f' f h)
    (hv : v ≫ g = v ≫ h) (hv' : v' ≫ g' = v' ≫ h')
    (e : L[toPoint X].obj T ⟶ E[f].obj unit(Y))
    [IsIso (upperShriekBaseChange ℓ sq₁ unit(Y'))] :
    L[v'].map (upperShriekExchangeFromPoint ℓ sqg e) =
      L[v'].map (upperShriekExchangeFromPoint ℓ sqh e) := by
  have hOuter :
      upperShriekExchangeFromPoint ℓ (sq₁.paste_horiz sqg) e =
        upperShriekExchangeFromPoint ℓ (sq₁.paste_horiz sqh) e := by
    exact upperShriekExchangeFromPoint_congr ℓ _ _ hv hv' e
  rw [← upperShriekExchangeFromPoint_paste, ← upperShriekExchangeFromPoint_paste] at hOuter
  apply (cancel_epi (upperStarFromPointIso ℓ T v').inv).mp
  apply (cancel_mono (upperShriekBaseChange ℓ sq₁ unit(Y') ≫ E[f''].map (ε L[v]).inv)).mp
  simpa only [upperShriekExchangeFromPoint, Category.assoc] using hOuter

end Pasting

set_option backward.isDefEq.respectTransparency false in
/-- For morphisms with dualizable source, equality after ordinary pullback implies
equality after exceptional pullback. -/
lemma upperShriek_map_eq_of_upperStar_map_eq {M N : D[Y]} (f : X ⟶ Y) (hM : IsDualizable M)
    {a b : M ⟶ N} (h : L[f].map a = L[f].map b) : E[f].map a = E[f].map b := by
  have := isIso_upperShriekUnitTensorMap_of_isDualizable ℓ f hM
  rw [← cancel_epi (upperShriekUnitTensorMap ℓ f M), ← upperShriekUnitTensorMap_naturality,
    ← upperShriekUnitTensorMap_naturality, h]

end AlgebraicGeometry.ProEtale.CondensedRing

#print axioms AlgebraicGeometry.ProEtale.CondensedRing.upperStar_map_upperShriekExchangeFromPoint_eq
#print axioms AlgebraicGeometry.ProEtale.CondensedRing.upperShriek_map_eq_of_upperStar_map_eq
