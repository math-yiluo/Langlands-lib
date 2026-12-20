import Langlands.Representation.Exponents.TemperedSubquotientScalar
import Langlands.Representation.Exponents.ArbitraryParabolicJacquetAdmissibilityProof
import Langlands.Representation.Exponents.SplitComponentDecomposition
import Langlands.Representation.Smooth.Admissibility.EmbeddingProof
import Langlands.Representation.Category.Subquotients

/-! # Detecting scalar actions through generalized weights of a Jacquet subrepresentation -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

universe u v w

/-- Select a weight on the subrepresentation with nonzero image in the quotient.
It survives both inclusion and projection, and detects every scalar action. -/
theorem temperedSubquotientScalar : TemperedSubquotientScalarStatement.{u, v, w} := by
  intro F _ _ _ _ _ G hG
  have := hG.isAffineHom
  have := hG.smooth
  let : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
  intro _ _ P M U A p l r a hp hl hr hmul ha π hπ W _ _ _ σ S f hf
  have := (isClosed_leviPoints p l hp hl).locallyCompactSpace
  let J := (jacquetFunctor p l r hp hr hl hmul).obj π
  let i : S.toRepresentation.IntertwiningMap J.representation :=
    SmoothRep.hom (SmoothRep.subtype J S)
  have hi : Function.Injective i := SmoothRep.subtype_injective J S
  have hJ := arbitraryParabolicJacquetAdmissibility F G hG P M U p l r hp hl hr hmul π
    hπ.isAdmissible
  have hS := isAdmissible_of_injective i hi hJ
  let j := splitComponentPointsMap (l ≫ p) a
  have hj : ∀ t, j t ∈ Subgroup.center (pointImage (l ≫ p)) :=
    splitComponentPointsMap_mem_center (l ≫ p) ha
  have hspan := generalizedWeightSpace_iSup_eq_top S.toRepresentation j hj hS.1
    (CentralDecomposition.admissible_centerFinite S.toRepresentation hS)
  obtain ⟨χ, x, hx, hfx⟩ : ∃ (χ : rationalPoints A.toGrp →* ℂˣ) (x : S.toSubmodule),
      x ∈ generalizedWeightSpace S.toRepresentation j χ hj ∧ f x ≠ 0 := by
    by_contra! h
    have hle : ⊤ ≤ f.toLinearMap.ker := by
      rw [← hspan]
      exact iSup_le fun χ x hx => h χ x hx
    obtain ⟨y, hy⟩ := exists_ne (0 : W)
    obtain ⟨x, rfl⟩ := hf y
    exact hy (hle (show x ∈ (⊤ : Submodule ℂ S.toSubmodule) from trivial))
  have hexp : IsNormalizedJacquetExponent p l r hp hl hr hmul ha π χ := by
    apply (isNormalizedJacquetExponent_iff p l r hp hl hr hmul ha π χ).mpr
    apply (generalizedWeightSpace_ne_bot_iff j χ hj J.isSmooth).mp
    have hix := map_mem_generalizedWeightSpace j χ hj i hx
    intro hb
    rw [hb] at hix
    have hx0 : x = 0 := hi ((show i x = 0 from hix).trans (map_zero i).symm)
    exact hfx (by rw [hx0, map_zero])
  have hσ : IsGeneralizedEigencharacter (σ.comp j) χ := by
    obtain ⟨_, _, d, hd⟩ := (mem_generalizedWeightSpace σ j χ hj (f x)).mp
      (map_mem_generalizedWeightSpace j χ hj f hx)
    exact (isGeneralizedEigencharacter_iff _ _).mpr ⟨d, f x, hfx, hd⟩
  refine ⟨χ, hexp, hσ, fun pres => (hπ.parabolic p l a hp hl ha).2 pres U r hr hmul χ hexp, ?_⟩
  intro t c hact
  obtain ⟨d, y, hy, hd⟩ := (isGeneralizedEigencharacter_iff _ _).mp hσ
  have he : (σ.comp j) t = c • 1 := LinearMap.ext hact
  have hz : (c - (χ t : ℂ)) ^ d • y = 0 := by
    simpa only [he, ← sub_smul, smul_pow, one_pow, LinearMap.smul_apply, Module.End.one_apply]
      using hd t
  exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hz).resolve_right hy))).symm

end Langlands.Aubert.General.RepresentedParabolic
