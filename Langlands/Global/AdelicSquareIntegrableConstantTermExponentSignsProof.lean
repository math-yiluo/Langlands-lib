import Langlands.Global.AdelicInducingConstantTermStrictSigns
import Langlands.Global.AdelicSquareIntegrableInducedSiegelDecayProof
import Langlands.Global.AdelicEisensteinImaginaryContinuation
import Langlands.Global.AdelicSiegelSetupExistenceProof

/-! # Strict signs for exponents of square-integrable inducing forms -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions
  AdelicSiegelFactors PositiveRealTorus

set_option maxHeartbeats 2200000 in
/-- Every nonzero normalized exponent component of a proper constant term of a
square-integrable inducing form has strictly negative relative simple-root coefficients. -/
theorem squareIntegrableConstantTermExponentSigns : SquareIntegrableConstantTermExponentSignsStatement := by
  intro F _ _ G _ _ _ fam K hKmax _ hKmin N d rho hsmooth hrho I φ hφ Q _ hQI s c hDec mu hmu hne
  obtain ⟨T₀, j, hsetup⟩ :=
    exists_isSiegelAlgebraicSetup fam.connectedReductive fam.i fam.maximalSplit fam.ν fam.generic
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst N
    have hsub := subsingleton_adelicGroupPoints_of_rank_zero rho hrho
    obtain ⟨β, hβI, _⟩ := Set.not_subset.mp (show ¬ I.val ⊆ Q.val from hQI.not_ge)
    let α : simpleRelativeRoots fam.i fam.ν := ⟨β, I.property hβI⟩
    obtain ⟨r, _, hpos, _, _⟩ := fam.exists_siegelFundamentalRays j hsetup
    let t := map F T₀.toGrp fam.T.toGrp (CommGroupScheme.groupHom j) (r α).val
    let : IsAffineHom fam.T.X.hom := fam.maximalSplit.isSplitSubtorus.1.isAffineHom
    let : IsAffine fam.T.X.left := isAffine_of_isAffineHom fam.T.X.hom
    have ht : t = 1 :=
      (isClosedEmbedding_map_of_isClosedSubgroup F fam.i fam.maximalSplit.isSplitSubtorus.2).injective
        (hsub.elim _ _)
    have h := hpos α
    rw [characterLog_comp] at h
    change 0 < characterLog F fam.T.toGrp t α.val at h
    rw [ht, characterLog_one] at h
    exact (lt_irrefl (0 : ℝ) h).elim
  · have hDecay := squareIntegrableInducedFormAmbientDecay F G fam.connectedReductive K rho hsmooth
      (adelicDifferentialCommutator_of_smooth F G hsmooth) hKmax hrho hN fam hKmin I φ hφ T₀ j hsetup
    exact fam.inducingConstantTermStrictSigns T₀ j hsetup rho hN hrho I Q hQI.le hsmooth
      (K.comap (ofInfinite F G).toMonoidHom) φ hφ.1 hφ.2.1 hDecay s c hDec mu hmu hne

end Langlands.Global
