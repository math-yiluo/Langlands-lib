import Langlands.Geometry.EtaleFrobeniusPointSheetBaseChange
import Langlands.Geometry.EtaleFrobeniusStalkTrace

/-! # The finite étale Galois trace on one sheet of the point fibre -/

noncomputable section

universe u

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory Limits Preadditive
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open LambdaAdicRealization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Ω : Type u} [Field Ω] {ℓ : ℕ} [Fact ℓ.Prime]
  [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "U[" f "]" => boundedConstructibleUpperStar Λ ℓ f
local notation "R[" f "]" => boundedConstructibleLowerStar ℓ f
local notation "L[" f "]" => boundedConstructibleLowerShriek ℓ f
local notation "B[" f "]" => boundedConstructibleUpperStarLowerStarAdjunction ℓ f
local notation "D[" w "]" => boundedConstructibleUpperStarCompOfEq ℓ w
local notation "C[" f ", " g "]" => boundedConstructibleUpperStarComp Λ ℓ f g
local notation "I[" f "]" => boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ f
local notation "BC[" s "]" => boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ s

private theorem sheet_sum {A : Type*} [Category A] [Preadditive A] {Γ : Type*} [Fintype Γ]
    [One Γ] {M N P : A} {S T : Γ → A} (bc : N ≅ P) (inc : S 1 ⟶ P) (e : ∀ i, P ⟶ S i)
    (d : ∀ i, T i ≅ S i) (q : ∀ i, T i ⟶ M) (u : ∀ i, N ⟶ T i) (τ : N ⟶ M)
    (hs : τ = ∑ i, u i ≫ q i) (hc : ∀ i, bc.hom ≫ e i = u i ≫ (d i).hom)
    (h1 : inc ≫ e 1 = 𝟙 _) (hz : ∀ i, i ≠ 1 → inc ≫ e i = 0) :
    inc ≫ bc.inv ≫ τ = (d 1).inv ≫ q 1 := by
  have ha (i : Γ) : bc.inv ≫ u i = e i ≫ (d i).inv := by
    rw [← cancel_epi bc.hom, Iso.hom_inv_id_assoc, ← Category.assoc, hc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [hs, comp_sum, comp_sum, Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · rw [← Category.assoc (bc.inv), ha, Category.assoc, ← Category.assoc, h1, Category.id_comp]
  · intro i _ hi
    rw [← Category.assoc (bc.inv), ha, Category.assoc, ← Category.assoc, hz i hi, zero_comp]

variable {X Y Z : SeparatedFiniteType Ω} {Γ : Type u} [Group Γ] [Fintype Γ]
  (a : Z.base ⟶ Y.base) (f : Y.base ⟶ X.base) [IsProper f.left]
  (x : RationalPoint X.base) [IsProper (toPoint Z.base).left]
  (sq : IsPullback a (toPoint Z.base) f x)
  (c : Γ → RationalPoint Z.base) [IsOpenImmersion (c 1).left] [∀ i, IsProper (c i).left]
  (h : ∀ i, (c i ≫ a) ≫ f = x)
  (hz : ∀ i, i ≠ 1 → Disjoint (Set.range (c 1).left.base) (Set.range (c i).left.base))

private theorem term_eq {A B C I : Type*} [Category A] [Category B] [Category C]
    (P : I → Prop) (F : A ⥤ B) (G : I → B ⥤ C) (H : A ⥤ C) (D : ∀ i, P i → (H ≅ F ⋙ G i))
    {M N Q : A} (u : H.obj Q ⟶ H.obj N) (e : F.obj N ⟶ F.obj M) (v w : I)
    (hv : v = w) (h : P v) (h' : P w) :
    u ≫ (D v h).hom.app N ≫ (G v).map e ≫ (D v h).inv.app M =
      u ≫ (D w h').hom.app N ≫ (G w).map e ≫ (D w h').inv.app M := by
  subst w
  rfl

omit [IsProper f.left] [IsProper (toPoint Z.base).left] in
include hz in
set_option maxHeartbeats 220000 in
private theorem restrict_sum (K : Realized ℓ Y.base.left) (M : Realized ℓ X.base.left)
    (τ : (U[x]).obj ((L[f]).obj K) ⟶ (U[x]).obj M)
    (u : ∀ i, (U[x]).obj ((L[f]).obj K) ⟶ (U[c i ≫ a]).obj K)
    (q : ∀ i, (U[c i ≫ a]).obj K ⟶ (U[x]).obj M)
    (hs : τ = ∑ i, u i ≫ q i)
    (hc : ∀ i, (BC[sq]).app K ≫ pointSheetEvaluation (c i) ((U[a]).obj K) =
      u i ≫ (C[c i, a]).hom.app K) :
    haveI := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
    pointSheetInclusion (c 1) ((U[a]).obj K) ≫ (asIso (BC[sq])).inv.app K ≫ τ =
      (C[c 1, a]).inv.app K ≫ q 1 := by
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
  refine sheet_sum (S := fun i => (U[c i]).obj ((U[a]).obj K))
    (T := fun i => (U[c i ≫ a]).obj K) ((asIso (BC[sq])).app K)
    (pointSheetInclusion (c 1) ((U[a]).obj K))
    (fun i => pointSheetEvaluation (c i) ((U[a]).obj K))
    (fun i => (C[c i, a]).app K) q u τ hs hc ?_ ?_
  · exact pointSheetInclusion_comp_evaluation (c 1) ((U[a]).obj K)
  · exact fun i hi => pointSheetInclusion_comp_evaluation_eq_zero (c 1) (c i) (hz i hi) _

include hz in
set_option maxHeartbeats 230000 in
private theorem restrict_counit_sum (K : Realized ℓ Y.base.left) (M : Realized ℓ X.base.left)
    (τ : (U[x]).obj ((L[f]).obj K) ⟶ (U[x]).obj M)
    (q : ∀ i, (U[c i ≫ a]).obj K ⟶ (U[x]).obj M)
    (hs : τ = ∑ i, (U[x]).map ((I[f]).hom.app K) ≫ (D[h i]).hom.app ((R[f]).obj K) ≫
      (U[c i ≫ a]).map ((B[f]).counit.app K) ≫ q i) :
    haveI := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
    pointSheetInclusion (c 1) ((U[a]).obj K) ≫ (asIso (BC[sq])).inv.app K ≫ τ =
      (C[c 1, a]).inv.app K ≫ q 1 := by
  refine restrict_sum a f x sq c hz K M τ
    (fun i => (U[x]).map ((I[f]).hom.app K) ≫ (D[h i]).hom.app ((R[f]).obj K) ≫
      (U[c i ≫ a]).map ((B[f]).counit.app K)) q ?_ ?_
  · simp only [Category.assoc]
    exact hs
  · intro i
    simp only [Category.assoc]
    exact baseChange_comp_pointSheetEvaluation a f x sq (c i) (h i) K

include hz in
set_option maxHeartbeats 220000 in
private theorem restrict_counit_sum_at (M : Realized ℓ X.base.left)
    (τ : (U[x]).obj ((L[f]).obj ((U[f]).obj M)) ⟶ (U[x]).obj M)
    (hs : τ = ∑ i, (U[x]).map ((I[f]).hom.app ((U[f]).obj M)) ≫
      (D[h i]).hom.app ((R[f]).obj ((U[f]).obj M)) ≫
      (U[c i ≫ a]).map ((B[f]).counit.app ((U[f]).obj M)) ≫ (D[h i]).inv.app M) :
    haveI := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
    pointSheetInclusion (c 1) ((U[a]).obj ((U[f]).obj M)) ≫
        (asIso (BC[sq])).inv.app ((U[f]).obj M) ≫ τ =
      (C[c 1, a]).inv.app ((U[f]).obj M) ≫ (D[h 1]).inv.app M := by
  exact restrict_counit_sum a f x sq c h hz ((U[f]).obj M) M τ (fun i => (D[h i]).inv.app M) hs

omit [IsProper (toPoint Z.base).left] in
set_option maxHeartbeats 230000 in
private theorem trace_sum_at_sheets [IsFinite f.left] [Etale f.left]
    [Surjective f.left] (ρ : Γ → (Y.base ⟶ Y.base)) [∀ i, IsIso (ρ i).left]
    (hρ : ∀ i, ρ i ≫ f = f) (hmul : ∀ i j, (ρ i).left ≫ (ρ j).left = (ρ (i * j)).left)
    (hgal : ProEtale.IsGaloisAction f.left (fun i => (ρ i).left))
    (v : Γ → RationalPoint Y.base) (h : ∀ i, v i ≫ f = x)
    (ht : ∀ i, v 1 ≫ ρ i = v i) (M : Realized ℓ X.base.left) :
    (U[x]).map ((boundedConstructibleGaloisLowerShriekTrace ℓ f (ρ := fun i => (ρ i).left)
      (fun i => congrArg Over.Hom.left (hρ i)) hmul hgal).app M) =
    ∑ i, (U[x]).map ((I[f]).hom.app ((U[f]).obj M)) ≫
      (D[h i]).hom.app ((R[f]).obj ((U[f]).obj M)) ≫
      (U[v i]).map ((B[f]).counit.app ((U[f]).obj M)) ≫ (D[h i]).inv.app M := by
  exact galoisLowerShriekTrace_at_lift f ρ hρ hmul hgal M (h 1) v ht h

omit [IsProper f.left] in
include hz in
set_option maxHeartbeats 230000 in
private theorem trace_with_lifts [IsFinite f.left] [Etale f.left]
    [Surjective f.left] (ρ : Γ → (Y.base ⟶ Y.base)) [∀ i, IsIso (ρ i).left]
    (hρ : ∀ i, ρ i ≫ f = f) (hmul : ∀ i j, (ρ i).left ≫ (ρ j).left = (ρ (i * j)).left)
    (hgal : ProEtale.IsGaloisAction f.left (fun i => (ρ i).left))
    (v : Γ → RationalPoint Y.base) (hv : ∀ i, v i = c i ≫ a) (hh : ∀ i, v i ≫ f = x)
    (ht : ∀ i, v 1 ≫ ρ i = v i) (M : Realized ℓ X.base.left) :
    haveI := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
    pointSheetInclusion (c 1) ((U[a]).obj ((U[f]).obj M)) ≫
        (asIso (BC[sq])).inv.app ((U[f]).obj M) ≫
        (U[x]).map ((boundedConstructibleGaloisLowerShriekTrace ℓ f (ρ := fun i => (ρ i).left)
          (fun i => congrArg Over.Hom.left (hρ i)) hmul hgal).app M) =
      (C[c 1, a]).inv.app ((U[f]).obj M) ≫ (D[h 1]).inv.app M := by
  apply restrict_counit_sum_at a f x sq c h hz M
  refine (trace_sum_at_sheets f x ρ hρ hmul hgal v hh ht M).trans ?_
  exact Finset.sum_congr rfl fun i _ => term_eq (fun b : RationalPoint Y.base => b ≫ f = x)
    (U[f]) (fun b => U[b]) (U[x]) (fun _ hw => D[hw])
    (M := M) (N := (R[f]).obj ((U[f]).obj M)) (Q := (L[f]).obj ((U[f]).obj M))
    ((U[x]).map ((I[f]).hom.app ((U[f]).obj M))) ((B[f]).counit.app ((U[f]).obj M))
    (v i) (c i ≫ a) (hv i) (hh i) (h i)

/-- On the included sheet the Galois trace is the canonical pullback comparison. -/
def SheetGaloisTraceStatement {Ω : Type u} [Field Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)] {X Y Z : SeparatedFiniteType Ω}
    {Γ : Type u} [Group Γ] [Fintype Γ] (a : Z.base ⟶ Y.base) (f : Y.base ⟶ X.base)
    (x : RationalPoint X.base) [IsProper (toPoint Z.base).left]
    (sq : IsPullback a (toPoint Z.base) f x)
    (c : Γ → RationalPoint Z.base) [IsOpenImmersion (c 1).left] [∀ i, IsProper (c i).left]
    (h : ∀ i, (c i ≫ a) ≫ f = x)
    (_hz : ∀ i, i ≠ 1 → Disjoint (Set.range (c 1).left.base) (Set.range (c i).left.base))
    [IsFinite f.left] [Etale f.left]
    [Surjective f.left] (ρ : Γ → (Y.base ⟶ Y.base)) [∀ i, IsIso (ρ i).left]
    (hρ : ∀ i, ρ i ≫ f = f) (hmul : ∀ i j, (ρ i).left ≫ (ρ j).left = (ρ (i * j)).left)
    (hgal : ProEtale.IsGaloisAction f.left (fun i => (ρ i).left))
    (_ht : ∀ i, (c 1 ≫ a) ≫ ρ i = c i ≫ a) (M : Realized ℓ X.base.left) : Prop :=
    haveI := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
    pointSheetInclusion (c 1)
          ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ a).obj
            ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f).obj M)) ≫
        (asIso (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq)).inv.app
          ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f).obj M) ≫
        (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ x).map
          ((boundedConstructibleGaloisLowerShriekTrace ℓ f (ρ := fun i => (ρ i).left)
          (fun i => congrArg Over.Hom.left (hρ i)) hmul hgal).app M) =
      (boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ (c 1) a).inv.app
          ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f).obj M) ≫
        (boundedConstructibleUpperStarCompOfEq ℓ (h 1)).inv.app M

omit [IsProper f.left] in
include hz in
set_option maxHeartbeats 230000 in
theorem pointSheetInclusion_galoisTrace [IsFinite f.left] [Etale f.left]
    [Surjective f.left] (ρ : Γ → (Y.base ⟶ Y.base)) [∀ i, IsIso (ρ i).left]
    (hρ : ∀ i, ρ i ≫ f = f) (hmul : ∀ i j, (ρ i).left ≫ (ρ j).left = (ρ (i * j)).left)
    (hgal : ProEtale.IsGaloisAction f.left (fun i => (ρ i).left))
    (ht : ∀ i, (c 1 ≫ a) ≫ ρ i = c i ≫ a) (M : Realized ℓ X.base.left) :
    haveI := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
    pointSheetInclusion (c 1) ((U[a]).obj ((U[f]).obj M)) ≫
        (asIso (BC[sq])).inv.app ((U[f]).obj M) ≫
        (U[x]).map ((boundedConstructibleGaloisLowerShriekTrace ℓ f (ρ := fun i => (ρ i).left)
          (fun i => congrArg Over.Hom.left (hρ i)) hmul hgal).app M) =
      (C[c 1, a]).inv.app ((U[f]).obj M) ≫ (D[h 1]).inv.app M := by
  exact trace_with_lifts a f x sq c h hz ρ hρ hmul hgal (fun i => c i ≫ a) (fun _ => rfl) h ht M

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
