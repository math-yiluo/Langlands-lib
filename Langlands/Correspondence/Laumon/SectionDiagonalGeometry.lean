import Langlands.Correspondence.Laumon.RelativeAffineLine
import Langlands.Correspondence.Laumon.SectionAffineLineChart
import WeilConjectures.AlgebraicGeometry.OverPullbackFiniteType
import WeilConjectures.TraceFormula.InvariantOpenPiece

/-!
# A fixed diagonal chart for coincidence of sections

The diagonal of a relative curve is a section of the second projection.
Its pullback along `(𝟙, p ≫ σ)` is the moving section `σ`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Henniart.Laumon

open Scheme

variable {k : Type u} [Field k] {X S : Over (Spec (.of k))} (p : X ⟶ S)

/-- In the relative square, replace the second coordinate by the section evaluated on the base. -/
def sectionToRelativeSquare (σ : S ⟶ X) (hσ : σ ≫ p = 𝟙 S) : X ⟶ pullback p p :=
  pullback.lift (𝟙 X) (p ≫ σ) (by simp [hσ])

@[reassoc (attr := simp)]
lemma sectionToRelativeSquare_fst (σ : S ⟶ X) (hσ : σ ≫ p = 𝟙 S) :
    sectionToRelativeSquare p σ hσ ≫ pullback.fst p p = 𝟙 X :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma sectionToRelativeSquare_snd (σ : S ⟶ X) (hσ : σ ≫ p = 𝟙 S) :
    sectionToRelativeSquare p σ hσ ≫ pullback.snd p p = p ≫ σ :=
  pullback.lift_snd _ _ _

/-- The first coordinate identifies the inverse image of the second projection along `σ`
with the original curve. -/
theorem isPullback_sectionToRelativeSquare (σ : S ⟶ X) (hσ : σ ≫ p = 𝟙 S) :
    IsPullback (sectionToRelativeSquare p σ hσ) p (pullback.snd p p) σ := by
  have h : IsPullback (sectionToRelativeSquare p σ hσ ≫ pullback.fst p p) p p (σ ≫ p) := by
    rw [sectionToRelativeSquare_fst, hσ]
    exact IsPullback.of_id_fst
  exact h.of_right (sectionToRelativeSquare_snd p σ hσ) (IsPullback.of_hasPullback p p)

/-- The moving section is the inverse image of the relative diagonal. -/
theorem isPullback_section_diagonal (σ : S ⟶ X) (hσ : σ ≫ p = 𝟙 S) :
    IsPullback σ σ (pullback.diagonal p) (sectionToRelativeSquare p σ hσ) := by
  have h : IsPullback σ (σ ≫ p) (pullback.diagonal p ≫ pullback.snd p p) σ := by
    rw [hσ, pullback.diagonal_snd]
    exact IsPullback.id_vert σ
  apply h.of_bot _ (isPullback_sectionToRelativeSquare p σ hσ)
  apply pullback.hom_ext <;>
    simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd,
      sectionToRelativeSquare_fst, sectionToRelativeSquare_snd, Category.comp_id]
  rw [← Category.assoc, hσ, Category.id_comp]

/-- The two maps to the relative square agree on any map whose composite to the base
equalizes the two sections. -/
theorem comp_sectionToRelativeSquare_eq {V : Over (Spec (.of k))} (g : V ⟶ X)
    {σ τ : S ⟶ X} (hσ : σ ≫ p = 𝟙 S) (hτ : τ ≫ p = 𝟙 S)
    (h : (g ≫ p) ≫ σ = (g ≫ p) ≫ τ) :
    g ≫ sectionToRelativeSquare p σ hσ = g ≫ sectionToRelativeSquare p τ hτ := by
  apply pullback.hom_ext
  · simp
  · simpa only [Category.assoc, sectionToRelativeSquare_snd] using h

section Chart

variable [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
  [SmoothOfRelativeDimension 1 S.hom] [SmoothOfRelativeDimension 1 p.left]

instance smoothOfRelativeDimension_one_relativeSquareSnd :
    SmoothOfRelativeDimension 1 (pullback.snd p p).left :=
  MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
    (isPullback_pullback_left p p) inferInstance

instance isClosedImmersion_relativeDiagonal : IsClosedImmersion (pullback.diagonal p).left :=
  by
    have : IsSeparated (p.left ≫ S.hom) := by rw [Over.w p]; infer_instance
    have : IsSeparated p.left := IsSeparated.of_comp p.left S.hom
    have : IsSeparated (pullback.snd p p).left :=
      MorphismProperty.of_isPullback (isPullback_pullback_left p p) inferInstance
    have : IsClosedImmersion ((pullback.diagonal p).left ≫ (pullback.snd p p).left) := by
      rw [← Over.comp_left, pullback.diagonal_snd]
      infer_instance
    exact IsClosedImmersion.of_comp (pullback.diagonal p).left (pullback.snd p p).left

omit [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [LocallyOfFiniteType S.hom]
  [QuasiCompact S.hom] [IsSeparated S.hom] in
/-- Near a point of the relative diagonal, a smooth function to the ground-field affine line
cuts out that diagonal scheme-theoretically. -/
theorem exists_relativeDiagonal_chart (y : X.left) :
    ∃ (U : (pullback p p).left.affineOpens) (_ : (pullback.diagonal p).left y ∈ U.1)
      (d : opensOver U.1 ⟶ relativeAffineLine (point k)),
      Smooth d.left ∧
      IsPullback (toPoint (opensOver ((pullback.diagonal p).left ⁻¹ᵁ U.1)))
        (opensOverRestrict (pullback.diagonal p) U.1) (relativeLineZero (point k)) d := by
  have : Smooth p.left := SmoothOfRelativeDimension.smooth (n := 1) p.left
  have : Smooth S.hom := SmoothOfRelativeDimension.smooth (n := 1) S.hom
  have : Smooth X.hom := by
    rw [← Over.w p]
    infer_instance
  obtain ⟨U, hy, d, hd, _, hw, sq⟩ :=
    exists_affineLine_chart_of_section (pullback.snd p p).left (pullback.diagonal p).left
      (congrArg Over.Hom.left (pullback.diagonal_snd p)) X.hom y
  let dOver : opensOver U.1 ⟶ relativeAffineLine (point k) := Over.homMk d (by
    change (d ≫ 𝔸(ULift (Fin 1); Spec (.of k)) ↘ Spec (.of k)) ≫ 𝟙 _ = _
    rw [Category.comp_id, hw, Over.w (pullback.snd p p)]
    rfl)
  refine ⟨U, hy, dOver, hd, IsPullback.of_map_of_faithful (Over.forget _) ?_⟩
  change IsPullback (toPoint (opensOver ((pullback.diagonal p).left ⁻¹ᵁ U.1))).left
    ((pullback.diagonal p).left ∣_ U.1)
    (AffineSpace.zeroSection (ULift (Fin 1)) (Spec (.of k))) d
  rwa [toPoint_left]

end Chart

end Langlands.Henniart.Laumon

#print axioms Langlands.Henniart.Laumon.exists_relativeDiagonal_chart
