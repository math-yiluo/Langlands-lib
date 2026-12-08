import Langlands.AlgebraicGeometry.PointManifold.ProjectiveSubmanifoldStatement
import Langlands.AlgebraicGeometry.PointManifold.CompactImmersionStatement
import Langlands.AlgebraicGeometry.PointManifold.ReducedSubmanifoldStatement
import Langlands.AlgebraicGeometry.PointManifold.ClosedImmersionSubmanifoldStatement
import Langlands.AlgebraicGeometry.ReducedSubscheme
import Langlands.AlgebraicGeometry.ProjectiveSpace.Structure

/-! # Chow's theorem for compact submanifolds of projective space from three inputs -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.AlgebraicGeometry.PointManifold

open PointTopology

attribute [local instance] rationalSchemeTopology

/-- A morphism from the spectrum of a field is quasi-compact. -/
theorem quasiCompact_of_specField {k : Type} [Field k] {T : Scheme.{0}}
    (q : Spec (CommRingCat.of k) ⟶ T) : QuasiCompact q :=
  have : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  quasiCompact_iff_forall_isAffineOpen.mpr fun _ _ =>
    Set.subsingleton_of_subsingleton.isCompact

/-- Let `C` be a closed subset of a scheme `T` over `Spec ℂ` and `ι` the inclusion of the
reduced closed subscheme on `C`. A complex point of `T` factors through `ι` exactly when the
image of the closed point of `Spec ℂ` lies in `C`. -/
theorem exists_rationalPoint_lift_iff (T : Over (Spec (CommRingCat.of ℂ)))
    (C : TopologicalSpace.Closeds T.left) (q : RationalPoint ℂ T) :
    (∃ p : RationalPoint ℂ
        (Over.mk ((Scheme.IdealSheafData.vanishingIdeal C).subschemeι ≫ T.hom)),
        p ≫ Over.homMk (Scheme.IdealSheafData.vanishingIdeal C).subschemeι rfl = q) ↔
      q.left (IsLocalRing.closedPoint ℂ) ∈ C := by
  set ι := (Scheme.IdealSheafData.vanishingIdeal C).subschemeι
  constructor
  · rintro ⟨p, rfl⟩
    exact (ReducedSubscheme.range_subschemeι_vanishingIdeal C).le
      ⟨p.left (IsLocalRing.closedPoint ℂ), rfl⟩
  · intro hq
    have : QuasiCompact q.left := quasiCompact_of_specField q.left
    have : Subsingleton (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))).left :=
      inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
    have : IsReduced (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))).left :=
      inferInstanceAs (IsReduced (Spec (CommRingCat.of ℂ)))
    have hr : Set.range q.left ⊆ (C : Set T.left) := by
      rintro _ ⟨y, rfl⟩
      rwa [Subsingleton.elim y (IsLocalRing.closedPoint ℂ)]
    obtain ⟨l, hl⟩ := ReducedSubscheme.exists_lift_vanishingIdeal q.left C hr
    refine ⟨Over.homMk l ?_, Over.OverMorphism.ext hl⟩
    change l ≫ ι ≫ T.hom = 𝟙 _
    rw [← Category.assoc, hl]
    exact Over.w q

/-- **Chow's theorem for compact submanifolds of projective space, from three inputs.**
`ProjectiveSubmanifoldAlgebraicityStatement` follows from the Zariski-closedness of compact
immersed submanifolds (`CompactImmersionZariskiClosedStatement`), the smoothness of the
reduced subscheme on such a closed set (`ReducedSubmanifoldSmoothStatement`) and the
identification of the compact submanifold with the complex manifold of that subscheme
(`ClosedImmersionSubmanifoldDiffeomorphStatement`). -/
theorem projectiveSubmanifoldAlgebraicity_of_premises
    (hZ : CompactImmersionZariskiClosedStatement)
    (hS : ReducedSubmanifoldSmoothStatement)
    (hA : ClosedImmersionSubmanifoldDiffeomorphStatement) :
    ProjectiveSubmanifoldAlgebraicityStatement := by
  intro N d M _ _ _ _ φ hφ hinj himm
  let T : Over (Spec (CommRingCat.of ℂ)) := Over.mk (projectiveSpaceToSpec ℂ N)
  have hT : SmoothOfRelativeDimension N T.hom :=
    ProjectiveSpace.smoothOfRelativeDimension_projectiveSpaceToSpec ℂ N
  have hsep : IsSeparated T.hom := inferInstanceAs (IsSeparated (projectiveSpaceToSpec ℂ N))
  have hqc : QuasiCompact T.hom := inferInstanceAs (QuasiCompact (projectiveSpaceToSpec ℂ N))
  obtain ⟨C, hC, hCφ⟩ := hZ T N hT hsep hqc d M φ hφ hinj himm
  let Cl : TopologicalSpace.Closeds T.left := ⟨C, hC⟩
  let ι := (Scheme.IdealSheafData.vanishingIdeal Cl).subschemeι
  let X : Over (Spec (CommRingCat.of ℂ)) := Over.mk (ι ≫ T.hom)
  have hX : SmoothOfRelativeDimension d X.hom := hS T N hT hsep d M φ hφ hinj himm Cl hCφ
  let i : X ⟶ T := Over.homMk ι rfl
  have hi : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion ι)
  have hpts : ∀ q : RationalPoint ℂ T,
      q ∈ Set.range φ ↔ ∃ p : RationalPoint ℂ X, p ≫ i = q := fun q =>
    (hCφ q).symm.trans (exists_rationalPoint_lift_iff T Cl q).symm
  obtain ⟨ψ, hψ⟩ := hA T N hT hsep X d hX i hi M φ hφ hinj himm hpts
  have hprop : IsProper X.hom := by
    change IsProper (ι ≫ projectiveSpaceToSpec ℂ N)
    infer_instance
  exact ⟨X, hX, i, hprop, hi, ψ, hψ⟩

end Langlands.AlgebraicGeometry.PointManifold
