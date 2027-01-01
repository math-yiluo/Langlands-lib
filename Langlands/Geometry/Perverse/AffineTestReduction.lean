import Langlands.Geometry.Perverse.AffineShriekTests
import Langlands.Geometry.Perverse.FourierWeightKernels
import WeilConjectures.Mathlib.AlgebraicGeometry.AffineSpace

/-! # Localization and finite direct image in the affine criterion -/

noncomputable section
universe u

open AlgebraicGeometry AlgebraicGeometry.WeilComplex CategoryTheory Limits
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse.WeightAmplification

set_option backward.isDefEq.respectTransparency.types false in
/-- The generators of the coordinate algebra define a closed embedding into
an iterated affine line over an affine base. -/
lemma closedIntoTower {U T : Scheme.{u}} [IsAffine U] [IsAffine T] (g : U ⟶ T)
    [LocallyOfFiniteType g] :
    ∃ (n : ℕ) (f : U ⟶ iteratedAffineLine T n),
      f ≫ iteratedAffineLineProj T n = g ∧ IsClosedImmersion f := by
  have h : RingHom.FiniteType g.appTop.hom := HasRingHomProperty.appTop
    (P := @LocallyOfFiniteType) g inferInstance
  let := g.appTop.hom.toAlgebra
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (show Algebra.FiniteType Γ(T, ⊤) Γ(U, ⊤) from h)
  let t : Fin n → Γ(U, ⊤) := φ ∘ MvPolynomial.X
  refine ⟨n, g.toIteratedAffineLine t, g.toIteratedAffineLine_proj t,
    IsClosedImmersion.of_surjective_of_isAffine _ ?_⟩
  intro a
  obtain ⟨b, hb⟩ := hφ a
  refine ⟨iteratedAffineLine.evalCoord T n b, ?_⟩
  change (g.toIteratedAffineLine t).appTop.hom.comp (iteratedAffineLine.evalCoord T n) b = a
  rw [g.toIteratedAffineLine_appTop_comp_evalCoord]
  rw [MvPolynomial.aeval_unique φ, MvPolynomial.aeval_eq_eval₂Hom] at hb
  exact hb

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    {ι : PadicAlgCl ℓ →+* ℂ} {w : ℝ}

local notation "D" => derivedLowerShriek k ℓ

variable {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))]
    {K K' : WeilComplex k ℓ X}

omit [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))] in
lemma DetectsUpper.of_iso (e : K ≅ K') (h : DetectsUpper ι K) : DetectsUpper ι K' := by
  rintro ⟨v, hv⟩ w hw
  apply IsMixedOfWeightsAtMost.of_iso e
  apply h ⟨v, hv.of_iso e.symm⟩ w
  intro U _ _ _ _ _ j _ _
  exact (hw U j).of_iso ((homologySheaf 0).mapIso
    (((D) (U ↘ Spec (.of k))).mapIso ((upperStar j).mapIso e.symm)))

omit [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))] in
lemma onTestsPull (j : Y ⟶ X) [j.IsOver (Spec (.of k))] [Etale j]
    (h : OnTests K 0 (fun F ↦ F.IsMixedOfWeightsAtMost ι w)) :
    OnTests ((upperStar j).obj K) 0 (fun F ↦ F.IsMixedOfWeightsAtMost ι w) := by
  intro U _ _ _ _ _ f _ _
  exact (h U (f ≫ j)).of_iso ((homologySheaf 0).mapIso
    (((D) (U ↘ Spec (.of k))).mapIso ((upperStarCompIso f j).app K)))

omit [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))] in
lemma detectsUpperOfFinitePush (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsFinite f]
    (h : DetectsUpper ι (((D) f).obj K)) : DetectsUpper ι K := by
  rintro ⟨v, hv⟩ w hw
  apply reflectFinitePush f
  exact h ⟨v, hv.derivedLowerShriek f⟩ w (onTestsAffineShriek f hw)

lemma detectsUpperOfAffineOpens (h : ∀ (U : Scheme.{u}) [U.Over (Spec (.of k))]
    [LocallyOfFiniteType (U ↘ Spec (.of k))] [QuasiCompact (U ↘ Spec (.of k))]
    [IsSeparated (U ↘ Spec (.of k))] [IsAffine U]
    (j : U ⟶ X) [j.IsOver (Spec (.of k))] [IsOpenImmersion j], DetectsUpper ι ((upperStar j).obj K)) :
    DetectsUpper ι K := by
  intro hm w hw
  apply boundOfPieces hm
  intro x
  obtain ⟨R, j, hj, hx, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top x.1)
  let : (Spec R).Over (Spec (.of k)) := ⟨j ≫ X ↘ Spec (.of k)⟩
  have : j.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : LocallyOfFiniteType (Spec R ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (j ≫ X ↘ Spec (.of k)))
  obtain ⟨v, hv⟩ := hm
  exact ⟨Spec R, inferInstance, inferInstance, inferInstance, j, inferInstance, hx,
    h (Spec R) j ⟨v, hv.upperStar j⟩ w (onTestsPull j hw)⟩

lemma detectsUpperOfFinite [IsFinite (X ↘ Spec (.of k))]
    (hz : ∀ n : ℤ, n ≠ 0 → IsZero ((homologySheaf n).obj (((D) (X ↘ Spec (.of k))).obj K))) :
    DetectsUpper ι K := by
  have : IsAffine X := isAffine_of_isAffineHom (X ↘ Spec (.of k))
  intro _ w hw
  apply reflectFinitePush (X ↘ Spec (.of k))
  intro n
  by_cases hn : n = 0
  · subst n
    rw [Int.cast_zero, add_zero]
    exact (hw X (𝟙 X)).of_iso ((homologySheaf 0).mapIso
      (((D) (X ↘ Spec (.of k))).mapIso ((upperStarIdIso X).app K)))
  · exact WeilSheaf.isMixedOfWeightsAtMost_of_isZero (hz n hn) _

end Langlands.Geometry.Perverse.WeightAmplification
