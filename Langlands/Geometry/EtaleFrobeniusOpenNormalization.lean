import Langlands.Geometry.EtaleFrobeniusFibreTranslates
import Langlands.Geometry.EtaleFrobeniusOpenRestrictionTrace

/-! # Normalization of the restricted Galois trace on a point fibre -/

noncomputable section

universe u

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory Limits
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open LambdaAdicRealization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Ω : Type u} [Field Ω] {ℓ : ℕ} [Fact ℓ.Prime]
  [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "U[" f "]" => boundedConstructibleUpperStar Λ ℓ f
local notation "L[" f "]" => boundedConstructibleLowerShriek ℓ f
local notation "C[" f ", " g "]" => boundedConstructibleUpperStarComp Λ ℓ f g
local notation "BC[" s "]" => boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ s
local notation "S[" s "]" => boundedConstructiblePullbackSquareComparison Λ ℓ s
local notation "D[" w "]" => boundedConstructibleUpperStarCompOfEq ℓ w

local notation "A[" f "]" => boundedConstructibleUpperShriekAdjunction ℓ f

variable {X Y Z Y' : SeparatedFiniteType Ω}

private theorem transport_comp (p q : RationalPoint Y.base) (f : Y.base ⟶ X.base)
    (x : RationalPoint X.base) (e : p = q) (h : p ≫ f = x) (k : q ≫ f = x)
    (M : Realized ℓ X.base.left) :
    (C[p, f]).hom.app M ≫ eqToHom (congrArg (fun r => (U[r]).obj ((U[f]).obj M)) e) ≫
        (D[k]).inv.app M = eqToHom (congrArg (fun r => (U[r]).obj M) h) := by
  subst q x
  simp [boundedConstructibleUpperStarCompOfEq]

set_option maxHeartbeats 600000 in
private theorem square_comp (j : Z.base ⟶ Y.base) (f : Y.base ⟶ X.base)
    (z : RationalPoint Z.base) (b : RationalPoint Y'.base) (a : Y'.base ⟶ Y.base)
    (sj : IsPullback z b j a) (k : (b ≫ a) ≫ f = z ≫ (j ≫ f)) (M : Realized ℓ X.base.left) :
    (S[sj.toCommSq.flip]).hom.app ((U[f]).obj M) ≫
        (C[b, a]).inv.app ((U[f]).obj M) ≫ (D[k]).inv.app M =
      (U[z]).map ((C[j, f]).inv.app M) ≫ (C[z, j ≫ f]).inv.app M := by
  rw [← cancel_epi ((C[z ≫ j, f]).hom.app M ≫ (C[z, j]).hom.app ((U[f]).obj M))]
  conv_rhs => rw [boundedConstructibleUpperStarComp_assoc_app]
  simp only [boundedConstructiblePullbackSquareComparison_hom_app, Category.assoc,
    Iso.hom_inv_id_app_assoc, ← (U[z]).map_comp_assoc, Iso.hom_inv_id_app]
  rw [(U[z]).map_id, Category.id_comp, Iso.hom_inv_id_app, Category.comp_id]
  exact transport_comp (z ≫ j) (b ≫ a) f _ sj.w (Category.assoc z j f) k M

variable (j : Z.base ⟶ Y.base) [IsOpenImmersion j.left] (f : Y.base ⟶ X.base)
  (z : RationalPoint Z.base) (b : RationalPoint Y'.base) [IsOpenImmersion b.left]
  (a : Y'.base ⟶ Y.base) (sj : IsPullback z b j a)
  (sf : IsPullback a (toPoint Y'.base) f (z ≫ (j ≫ f)))
  (sq : IsPullback z (𝟙 (point Ω)) (j ≫ f) (z ≫ (j ≫ f)))

set_option maxHeartbeats 450000 in
include sj in
private theorem normalize_of_sheet (k : (b ≫ a) ≫ f = z ≫ (j ≫ f))
    (M : Realized ℓ X.base.left) (t : (L[f]).obj ((U[f]).obj M) ⟶ M)
    (h : haveI := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sf
         pointSheetInclusion b ((U[a]).obj ((U[f]).obj M)) ≫
             (asIso (BC[sf])).inv.app ((U[f]).obj M) ≫ (U[z ≫ (j ≫ f)]).map t =
           (C[b, a]).inv.app ((U[f]).obj M) ≫ (D[k]).inv.app M) :
    (U[z]).map (openRestrictedMate j f ((A[f]).homEquiv _ M t)) ≫
        pointFibreCounit (ℓ := ℓ) (X := X) (Y := Z) (j ≫ f) z sq M =
      (U[z]).map ((C[j, f]).inv.app M) ≫ (C[z, j ≫ f]).inv.app M := by
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sf
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
  rw [openRestrictedMate_pointFibre j f z sq t,
    openRestrictedTrace_include_point j f z b a sj sf sq t, h]
  exact square_comp j f z b a sj k M

variable {Γ : Type u} [Group Γ] [Fintype Γ] [IsAlgClosed Ω]
  [IsFinite f.left] [Etale f.left] [Surjective f.left] [IsProper (toPoint Y'.base).left]

set_option maxHeartbeats 500000 in
include sj sf in
/-- On a one-point open part of the fibre the mate of the Galois trace has weight one. -/
theorem openGaloisTrace_normalization (ρ : Γ → (Y.base.left ⟶ Y.base.left)) [∀ i, IsIso (ρ i)]
    (hρ : ∀ i, ρ i ≫ f.left = f.left) (hmul : ∀ i j, ρ i ≫ ρ j = ρ (i * j))
    (hgal : ProEtale.IsGaloisAction f.left ρ)
    (hfree : ∀ i, (z ≫ j).left ≫ ρ i = (z ≫ j).left → i = 1) (M : Realized ℓ X.base.left) :
    (U[z]).map (openRestrictedMate j f ((A[f]).homEquiv _ M
        ((boundedConstructibleGaloisLowerShriekTrace ℓ f hρ hmul hgal).app M))) ≫
        pointFibreCounit (ℓ := ℓ) (X := X) (Y := Z) (j ≫ f) z sq M =
      (U[z]).map ((C[j, f]).inv.app M) ≫ (C[z, j ≫ f]).inv.app M := by
  have k : (b ≫ a) ≫ f = z ≫ (j ≫ f) := by rw [← sj.w, Category.assoc]
  rw [sj.w] at hfree
  exact normalize_of_sheet j f z b a sj sf sq k M _
    (galoisTrace_on_sheet a f _ sf b k ρ hρ hmul hgal hfree M)

omit [Fact (ringChar Ω).Prime] [IsAlgClosed Ω] [Etale f.left] [Surjective f.left] in
include sq in
private theorem exists_sheet :
    ∃ (T : SeparatedFiniteType Ω) (b : RationalPoint T.base) (a : T.base ⟶ Y.base),
      IsOpenImmersion b.left ∧ IsProper (toPoint T.base).left ∧
      IsPullback z b j a ∧ IsPullback a (toPoint T.base) f (z ≫ (j ≫ f)) := by
  let x := z ≫ (j ≫ f)
  let W := pullback f x
  let u : W ⟶ Y.base := pullback.fst f x
  have hw : IsPullback u (toPoint W) f x := by
    rw [toPoint_ext (toPoint W) (pullback.snd f x)]
    exact IsPullback.of_hasPullback f x
  have hf : IsFinite (toPoint W).left :=
    MorphismProperty.of_isPullback (hw.map (Over.forget _)) (inferInstanceAs (IsFinite f.left))
  have : IsFinite W.hom := by rwa [toPoint_left] at hf
  let c : RationalPoint W := hw.lift (z ≫ j) (𝟙 _) (by simp [x])
  have hc : z ≫ j = c ≫ u := (hw.lift_fst _ _ _).symm
  have hs : IsPullback z c j u := by
    refine IsPullback.of_bot ?_ hc hw
    rw [toPoint_ext (c ≫ toPoint W) (𝟙 (point Ω))]
    exact sq
  have ho : IsOpenImmersion c.left :=
    MorphismProperty.of_isPullback (hs.map (Over.forget _)) (inferInstanceAs (IsOpenImmersion j.left))
  exact ⟨SeparatedFiniteType.of W, c, u, ho, inferInstanceAs (IsProper (toPoint W).left), hs, hw⟩

open EtaleTorsorTrace

/-- The torsor mate on the singleton open fibre gives the canonical comparison of pullbacks. -/
def OpenTorsorNormalizationStatement {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {Γ : Type u} [Group Γ] [Fintype Γ] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)] {X Y Z : SeparatedFiniteType Ω}
    (j : Z.base ⟶ Y.base) [IsOpenImmersion j.left] (f : Y.base ⟶ X.base)
    [IsFinite f.left] [Etale f.left] [Surjective f.left] (z : RationalPoint Z.base)
    (sq : IsPullback z (𝟙 (point Ω)) (j ≫ f) (z ≫ (j ≫ f)))
    (ρ : Γ → (Y.base.left ⟶ Y.base.left)) [∀ i, IsIso (ρ i)]
    (hρ : ∀ i, ρ i ≫ f.left = f.left) (hmul : ∀ i j, ρ i ≫ ρ j = ρ (i * j))
    (hgal : ProEtale.IsGaloisAction f.left ρ)
    (_hfree : ∀ i, (z ≫ j).left ≫ ρ i = (z ≫ j).left → i = 1) (M : Realized ℓ X.base.left) : Prop :=
  (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ z).map
      (openRestrictedMate j f ((torsorUpperStarToUpperShriek ℓ f hρ hmul hgal).app M)) ≫
      pointFibreCounit (ℓ := ℓ) (X := X) (Y := Z) (j ≫ f) z sq M =
    (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ z).map
      ((boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ j f).inv.app M) ≫
      (boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ z (j ≫ f)).inv.app M

set_option maxHeartbeats 600000 in
theorem openTorsorNormalization (ρ : Γ → (Y.base.left ⟶ Y.base.left)) [∀ i, IsIso (ρ i)]
    (hρ : ∀ i, ρ i ≫ f.left = f.left) (hmul : ∀ i j, ρ i ≫ ρ j = ρ (i * j))
    (hgal : ProEtale.IsGaloisAction f.left ρ)
    (hfree : ∀ i, (z ≫ j).left ≫ ρ i = (z ≫ j).left → i = 1) (M : Realized ℓ X.base.left) :
    OpenTorsorNormalizationStatement j f z sq ρ hρ hmul hgal hfree M := by
  obtain ⟨T, c, u, ho, hp, hs, hw⟩ := exists_sheet j f z sq
  exact openGaloisTrace_normalization j f z c u hs hw sq ρ hρ hmul hgal hfree M

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
