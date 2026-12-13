import Langlands.Geometry.EtaleFrobeniusSheetTrace
import Langlands.Geometry.ProEtaleTorsorGaloisAction
import WeilConjectures.TraceFormula.FixedPointScheme

/-! # Deck translates of a point in a geometric torsor fibre -/

noncomputable section

universe u

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory Limits
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.Shimura.Coefficients EtaleTorsorTrace

set_option autoImplicit false

variable {Ω : Type u} [Field Ω] {Γ : Type u} [Group Γ]

lemma inverseDeck_free [IsSepClosed Ω] {X : Scheme.{u}} (P : Action X.Etale Γ)
    (hP : IsFiniteGeometricTorsor X P) (y : Spec (.of Ω) ⟶ P.V.left) (i : Γ)
    (h : y ≫ deck P i⁻¹ = y) : i = 1 := by
  have h1 : y ≫ deck P 1 = y := by simp [deck]
  have he : i⁻¹ = 1 := (hP.2.2.2 Ω y y rfl).unique h h1
  simpa using he

variable {X Y Z : Over (Spec (.of Ω))}

/-- Regard a deck transformation of the underlying scheme as a map over the field. -/
def liftDeck (f : Y ⟶ X) (r : Y.left ⟶ Y.left) (hr : r ≫ f.left = f.left) : Y ⟶ Y :=
  Over.homMk r (by rw [← Over.w f, ← Category.assoc, hr])

lemma liftDeck_comp (f : Y ⟶ X) (r : Y.left ⟶ Y.left) (hr : r ≫ f.left = f.left) :
    liftDeck f r hr ≫ f = f := Over.OverMorphism.ext hr

lemma rationalPoint_proper [IsSeparated Z.hom] (b : RationalPoint Z) : IsProper b.left := by
  have : IsClosedImmersion b.left :=
    isClosedImmersion_of_comp_eq_id Z.hom b.left (rationalPoint_left_comp_hom b)
  infer_instance

private lemma disjoint_points [IsAlgClosed Ω] [LocallyOfFiniteType Z.hom]
    (b c : RationalPoint Z) (h : b ≠ c) :
    Disjoint (Set.range b.left.base) (Set.range c.left.base) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  apply h
  apply rationalPoint_ext
  have : Subsingleton (point Ω).left := inferInstanceAs (Subsingleton (PrimeSpectrum Ω))
  have hp : p = IsLocalRing.closedPoint Ω := Subsingleton.elim _ _
  have hq' : q = IsLocalRing.closedPoint Ω := Subsingleton.elim _ _
  subst p q
  exact hq.symm

/-- For a free action on the chosen lift, the other translates give points disjoint
from the chosen sheet in the fibre. -/
theorem exists_disjoint_translates [IsAlgClosed Ω] [LocallyOfFiniteType Z.hom]
    (a : Z ⟶ Y) (f : Y ⟶ X) (x : RationalPoint X) (sq : IsPullback a (toPoint Z) f x)
    (b : RationalPoint Z) (ρ : Γ → (Y ⟶ Y)) (hρ : ∀ i, ρ i ≫ f = f) (h1 : ρ 1 = 𝟙 Y)
    (hfree : ∀ i, (b ≫ a) ≫ ρ i = b ≫ a → i = 1) :
    ∃ c : Γ → RationalPoint Z, c 1 = b ∧ (∀ i, (c i ≫ a) ≫ f = x) ∧
      (∀ i, (c 1 ≫ a) ≫ ρ i = c i ≫ a) ∧
      ∀ i, i ≠ 1 → Disjoint (Set.range (c 1).left.base) (Set.range (c i).left.base) := by
  have hb : (b ≫ a) ≫ f = x := by
    rw [Category.assoc, sq.w, ← Category.assoc, toPoint_ext (b ≫ toPoint Z) (𝟙 _), Category.id_comp]
  have hw (i : Γ) : ((b ≫ a) ≫ ρ i) ≫ f = 𝟙 (point Ω) ≫ x := by
    rw [Category.assoc, hρ, hb, Category.id_comp]
  let c (i : Γ) := sq.lift ((b ≫ a) ≫ ρ i) (𝟙 _) (hw i)
  have hc (i : Γ) : c i ≫ a = (b ≫ a) ≫ ρ i := sq.lift_fst _ _ _
  have he : c 1 = b := by
    apply sq.hom_ext
    · rw [hc, h1, Category.comp_id]
    · exact toPoint_ext _ _
  refine ⟨c, he, fun i => ?_, fun i => ?_, fun i hi => disjoint_points _ _ ?_⟩
  · rw [hc, hw, Category.id_comp]
  · rw [he, hc]
  · intro h
    apply hi
    apply hfree
    rw [← hc, ← h, he]

open LambdaAdicRealization

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "U[" f "]" => boundedConstructibleUpperStar Λ ℓ f
local notation "D[" w "]" => boundedConstructibleUpperStarCompOfEq ℓ w
local notation "C[" f ", " g "]" => boundedConstructibleUpperStarComp Λ ℓ f g
local notation "BC[" s "]" => boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ s

private def formula [Fintype Γ] {X Y Z : SeparatedFiniteType Ω}
    (a : Z.base ⟶ Y.base) (f : Y.base ⟶ X.base) [IsFinite f.left] [Etale f.left]
    [Surjective f.left] (x : RationalPoint X.base) [IsProper (toPoint Z.base).left]
    (sq : IsPullback a (toPoint Z.base) f x) (b : RationalPoint Z.base) [IsOpenImmersion b.left]
    (k : (b ≫ a) ≫ f = x) (ρ : Γ → (Y.base.left ⟶ Y.base.left)) [∀ i, IsIso (ρ i)]
    (hρ : ∀ i, ρ i ≫ f.left = f.left) (hmul : ∀ i j, ρ i ≫ ρ j = ρ (i * j))
    (hgal : ProEtale.IsGaloisAction f.left ρ)
    (M : Realized ℓ X.base.left) : Prop :=
    haveI := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
    pointSheetInclusion b ((U[a]).obj ((U[f]).obj M)) ≫
        (asIso (BC[sq])).inv.app ((U[f]).obj M) ≫
        (U[x]).map ((boundedConstructibleGaloisLowerShriekTrace ℓ f hρ hmul hgal).app M) =
      (C[b, a]).inv.app ((U[f]).obj M) ≫ (D[k]).inv.app M

set_option maxHeartbeats 240000 in
private theorem formula_of_translates [Fintype Γ] {X Y Z : SeparatedFiniteType Ω}
    (a : Z.base ⟶ Y.base) (f : Y.base ⟶ X.base) [IsFinite f.left] [Etale f.left]
    [Surjective f.left] (x : RationalPoint X.base) [IsProper (toPoint Z.base).left]
    (sq : IsPullback a (toPoint Z.base) f x) (c : Γ → RationalPoint Z.base)
    [IsOpenImmersion (c 1).left] (h : ∀ i, (c i ≫ a) ≫ f = x)
    (hz : ∀ i, i ≠ 1 → Disjoint (Set.range (c 1).left.base) (Set.range (c i).left.base))
    (ρ : Γ → (Y.base.left ⟶ Y.base.left)) [∀ i, IsIso (ρ i)]
    (hρ : ∀ i, ρ i ≫ f.left = f.left) (hmul : ∀ i j, ρ i ≫ ρ j = ρ (i * j))
    (hgal : ProEtale.IsGaloisAction f.left ρ)
    (ht : ∀ i, (c 1 ≫ a) ≫ liftDeck f (ρ i) (hρ i) = c i ≫ a) (M : Realized ℓ X.base.left) :
    formula a f x sq (c 1) (h 1) ρ hρ hmul hgal M := by
  let r (i : Γ) := liftDeck f (ρ i) (hρ i)
  have hr (i : Γ) : r i ≫ f = f := liftDeck_comp f (ρ i) (hρ i)
  have : ∀ i, IsProper (c i).left := fun i => rationalPoint_proper (c i)
  have : ∀ i, IsIso (r i).left := fun i => inferInstanceAs (IsIso (ρ i))
  exact pointSheetInclusion_galoisTrace a f x sq c h hz r hr hmul hgal ht M

/-- The selected sheet of a free finite Galois action contributes weight one. -/
def FreeGaloisTraceOnSheetStatement {Ω : Type u} [Field Ω] {Γ : Type u} [Group Γ]
    {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]
    [IsAlgClosed Ω] [Fintype Γ] {X Y Z : SeparatedFiniteType Ω}
    (a : Z.base ⟶ Y.base) (f : Y.base ⟶ X.base) [IsFinite f.left] [Etale f.left]
    [Surjective f.left] (x : RationalPoint X.base) [IsProper (toPoint Z.base).left]
    (sq : IsPullback a (toPoint Z.base) f x) (b : RationalPoint Z.base) [IsOpenImmersion b.left]
    (k : (b ≫ a) ≫ f = x) (ρ : Γ → (Y.base.left ⟶ Y.base.left)) [∀ i, IsIso (ρ i)]
    (hρ : ∀ i, ρ i ≫ f.left = f.left) (hmul : ∀ i j, ρ i ≫ ρ j = ρ (i * j))
    (hgal : ProEtale.IsGaloisAction f.left ρ)
    (_hfree : ∀ i, (b ≫ a).left ≫ ρ i = (b ≫ a).left → i = 1) (M : Realized ℓ X.base.left) : Prop :=
  formula a f x sq b k ρ hρ hmul hgal M

set_option maxHeartbeats 260000 in
theorem galoisTrace_on_sheet [IsAlgClosed Ω] [Fintype Γ] {X Y Z : SeparatedFiniteType Ω}
    (a : Z.base ⟶ Y.base) (f : Y.base ⟶ X.base) [IsFinite f.left] [Etale f.left]
    [Surjective f.left] (x : RationalPoint X.base) [IsProper (toPoint Z.base).left]
    (sq : IsPullback a (toPoint Z.base) f x) (b : RationalPoint Z.base) [IsOpenImmersion b.left]
    (k : (b ≫ a) ≫ f = x) (ρ : Γ → (Y.base.left ⟶ Y.base.left)) [∀ i, IsIso (ρ i)]
    (hρ : ∀ i, ρ i ≫ f.left = f.left) (hmul : ∀ i j, ρ i ≫ ρ j = ρ (i * j))
    (hgal : ProEtale.IsGaloisAction f.left ρ)
    (hfree : ∀ i, (b ≫ a).left ≫ ρ i = (b ≫ a).left → i = 1) (M : Realized ℓ X.base.left) :
    haveI := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
    pointSheetInclusion b ((U[a]).obj ((U[f]).obj M)) ≫
        (asIso (BC[sq])).inv.app ((U[f]).obj M) ≫
        (U[x]).map ((boundedConstructibleGaloisLowerShriekTrace ℓ f hρ hmul hgal).app M) =
      (C[b, a]).inv.app ((U[f]).obj M) ≫ (D[k]).inv.app M := by
  let r (i : Γ) := liftDeck f (ρ i) (hρ i)
  have hr (i : Γ) : r i ≫ f = f := liftDeck_comp f (ρ i) (hρ i)
  have h1 : r 1 = 𝟙 Y.base := by
    apply Over.OverMorphism.ext
    change ρ 1 = 𝟙 _
    rw [← cancel_epi (ρ 1), hmul, one_mul, Category.comp_id]
  obtain ⟨c, he, h, ht, hz⟩ := exists_disjoint_translates a f x sq b r hr h1
    (fun i hi => hfree i (congrArg Over.Hom.left hi))
  have H (hb : IsOpenImmersion (c 1).left) (hk : (c 1 ≫ a) ≫ f = x) :
      formula a f x sq (c 1) hk ρ hρ hmul hgal M :=
    formula_of_translates a f x sq c h hz ρ hρ hmul hgal ht M
  subst b
  exact H inferInstance k

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
