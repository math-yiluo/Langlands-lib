import Langlands.GroupScheme.Descent.SchemeSolution
import Langlands.AlgebraicGeometry.UnramifiedFunctor.CompletionDescent.QuasiAffine

/-! # Effective descent on invariant quasi-affine opens -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.UnramifiedFunctor.CompletionDescent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

universe u

namespace Langlands.GroupScheme.Descent.Datum

variable {B S : Scheme.{u}} {p : S ⟶ B} {G : GroupScheme S} (D : Datum p G)

section

variable (W : G.X.left.Opens) (hW : D.source ⁻¹ᵁ W = D.target ⁻¹ᵁ W)

local notation "g" => (W.ι ≫ G.X.hom)
local notation "P" => pullback (g ≫ p) p
local notation "pr₁" => pullback.fst (g ≫ p) p
local notation "pr₂" => pullback.snd (g ≫ p) p

private def restrictedArrow : P ⟶ D.relationScheme :=
  D.arrow (pr₁ ≫ W.ι) pr₂ (by
    have h : pr₁ ≫ (g ≫ p) = pr₂ ≫ p := pullback.condition
    simpa only [Category.assoc] using h)

private theorem restrictedArrow_source : D.restrictedArrow W ≫ D.source = pr₁ ≫ W.ι :=
  D.arrow_source _ _ _

private theorem restrictedArrow_target_base :
    D.restrictedArrow W ≫ D.target ≫ G.X.hom = pr₂ := by
  rw [restrictedArrow, ← Category.assoc, D.arrow_target, D.move_base]

private def restrictedTransport : P ⟶ W.toScheme :=
  IsOpenImmersion.lift W.ι (D.restrictedArrow W ≫ D.target) (by
    rintro x ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hz : D.restrictedArrow W z ∈ D.source ⁻¹ᵁ W := by
      change D.source (D.restrictedArrow W z) ∈ W
      rw [← Scheme.Hom.comp_apply, D.restrictedArrow_source, Scheme.Hom.comp_apply]
      exact (pr₁ z).property
    rw [hW] at hz
    exact hz)

private theorem restrictedTransport_ι :
    D.restrictedTransport W hW ≫ W.ι = D.restrictedArrow W ≫ D.target :=
  IsOpenImmersion.lift_fac _ _ _

private theorem restrictedTransport_base :
    D.restrictedTransport W hW ≫ g = pr₂ := by
  rw [← Category.assoc, D.restrictedTransport_ι]
  exact (Category.assoc _ _ _).trans (D.restrictedArrow_target_base W)

private theorem comp_restrictedTransport_ι {T : Scheme.{u}} (a : T ⟶ P) :
    a ≫ D.restrictedTransport W hW ≫ W.ι =
      D.move (a ≫ pr₁ ≫ W.ι) (a ≫ pr₂) (by
        have h : pr₁ ≫ (g ≫ p) = pr₂ ≫ p := pullback.condition
        simpa only [Category.assoc] using congrArg (a ≫ ·) h) := by
  have h := D.move_relation (a ≫ D.restrictedArrow W)
  simp only [Category.assoc, D.restrictedArrow_source, D.restrictedArrow_target_base] at h
  rw [D.restrictedTransport_ι]
  exact h.symm

private theorem restrictedTransport_section :
    pullback.lift (𝟙 W.toScheme) g (by simp) ≫ D.restrictedTransport W hW = 𝟙 W.toScheme := by
  apply (cancel_mono W.ι).mp
  rw [Category.assoc, D.comp_restrictedTransport_ι]
  simp only [pullback.lift_fst_assoc, pullback.lift_snd, Category.id_comp, D.move_self]

private theorem restrictedTransport_cocycle :
    firstLift p g ≫ D.restrictedTransport W hW =
      secondLift p g (D.restrictedTransport W hW) (D.restrictedTransport_base W hW) ≫
        D.restrictedTransport W hW := by
  apply (cancel_mono W.ι).mp
  simp only [Category.assoc, D.comp_restrictedTransport_ι, firstLift_fst_assoc, firstLift_snd,
    secondLift_fst_assoc, secondLift_snd]
  let fst₃ := pullback.fst (pr₂ ≫ p) p
  let snd₃ := pullback.snd (pr₂ ≫ p) p
  have h₁₂ : (fst₃ ≫ pr₁ ≫ W.ι) ≫ G.X.hom ≫ p = (fst₃ ≫ pr₂) ≫ p := by
    have h : pr₁ ≫ (g ≫ p) = pr₂ ≫ p := pullback.condition
    simpa only [Category.assoc] using congrArg (fst₃ ≫ ·) h
  have h₂₃ : (fst₃ ≫ pr₂) ≫ p = snd₃ ≫ p :=
    (Category.assoc _ _ _).trans pullback.condition
  exact (D.move_move (fst₃ ≫ pr₁ ≫ W.ι) (fst₃ ≫ pr₂) snd₃ h₁₂ h₂₃).symm

include hW in
/-- An invariant quasi-affine open has a quotient scheme with the indicated pullback square.
The quotient projection identifies both endpoints of every relation arrow in the open. -/
theorem exists_quotient_of_invariant_isQuasiAffine [IsAffine B] [IsAffine S]
    [Flat p] [Surjective p] [W.toScheme.IsQuasiAffine] :
    ∃ (V : Over B) (q : W.toScheme ⟶ V.left),
      IsPullback g q p V.hom ∧
        ∀ {T : Scheme.{u}} (a b : T ⟶ W.toScheme) (r : T ⟶ D.relationScheme),
          r ≫ D.source = a ≫ W.ι → r ≫ D.target = b ≫ W.ι → a ≫ q = b ≫ q := by
  obtain ⟨V, f, q, hq, hco⟩ := exists_isPullback_of_isQuasiAffine p g
    (D.restrictedTransport W hW) (D.restrictedTransport_base W hW)
    (D.restrictedTransport_section W hW) (D.restrictedTransport_cocycle W hW)
  refine ⟨Over.mk f, q, hq.flip, ?_⟩
  intro T a b r ha hb
  have hab : a ≫ g ≫ p = (b ≫ g) ≫ p := by
    have h := D.relation_point_base r
    rw [ha, ← Category.assoc r D.target G.X.hom, hb] at h
    simpa only [Category.assoc] using h
  let c : T ⟶ P := pullback.lift a (b ≫ g) hab
  have hc : c ≫ D.restrictedTransport W hW = b := by
    apply (cancel_mono W.ι).mp
    rw [Category.assoc, D.comp_restrictedTransport_ι]
    simp only [c, pullback.lift_fst_assoc, pullback.lift_snd]
    have h := D.move_relation r
    simp only [← Category.assoc r D.target G.X.hom, ha, hb] at h
    simpa only [Category.assoc] using h
  calc
    a ≫ q = (c ≫ pr₁) ≫ q := by simp only [c, pullback.lift_fst]
    _ = (c ≫ D.restrictedTransport W hW) ≫ q := by
      simpa only [Category.assoc] using congrArg (c ≫ ·) hco
    _ = b ≫ q := by rw [hc]

end

/-- A datum with quasi-affine object scheme over an affine cover has a scheme solution. -/
theorem nonempty_schemeSolution_of_isQuasiAffine [IsAffine B] [IsAffine S]
    [Flat p] [Surjective p] [G.X.left.IsQuasiAffine] :
    Nonempty (SchemeSolution D) := by
  let W : G.X.left.Opens := ⊤
  let e := G.X.left.topIso
  have : W.toScheme.IsQuasiAffine := Scheme.IsQuasiAffine.of_isAffineHom e.hom
  obtain ⟨V, q, hq, hco⟩ := D.exists_quotient_of_invariant_isQuasiAffine W (by simp [W])
  refine ⟨⟨V, e.inv ≫ q, ?_, ?_⟩⟩
  · refine hq.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [e, W]) (by simp) (by simp) (by simp)
  · have h := hco (D.source ≫ e.inv) (D.target ≫ e.inv) (𝟙 _)
      (by simp [W, e]) (by simp [W, e])
    simpa only [Category.assoc] using h

end Langlands.GroupScheme.Descent.Datum
