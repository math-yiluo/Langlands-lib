import Langlands.Representation.Exponents.MaximalLeviReducibilityUnitaryInputs
import Langlands.Representation.Exponents.SupercuspidalCoefficientCompactSupportProof
import Langlands.Representation.Unitary.CompactCoefficientProof
import Langlands.AlgebraicGeometry.PointTopology.RationalPointGroups

/-! # Unitarizability of supercuspidals with a unitary central character

Renard VI.2.1 and IV.3.2 in the represented-parabolic interface: the coefficient norms
of an irreducible supercuspidal representation with a unitary central character have
compact support modulo the full centre, and integrating coefficient products against
inverse left Haar measure on the central quotient gives an invariant positive definite
Hermitian form.
-/

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme Langlands.AlgebraicGeometry.PointTopology

/-- **Renard VI.2.1 and IV.3.2.** For every nonarchimedean local field `k`, every
connected reductive group `H` over `k` and every irreducible smooth complex
representation of `H(k)` whose normalized Jacquet modules vanish along every proper
actual rational parabolic and whose centre acts by a unitary character, the
representation carries an invariant positive definite Hermitian form. -/
theorem supercuspidalUnitaryCentralCharacterUnitarizable :
    SupercuspidalUnitaryCentralCharacterUnitarizableStatement.{u, v} := by
  intro k _ _ _ _ _ H hH
  have := hH.isAffineHom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  let : TopologicalSpace (rationalPoints H) := RationalPointFamily.pointTopology
  have : T2Space (rationalPoints H) := rationalPoint_t2Space k H
  intro _ _ ρ hirr hcusp hunitary
  obtain ⟨c⟩ := hunitary
  exact c.isUnitarizable_of_compact_coefficientNorm_of_nonarchimedean ρ.isSmooth hirr
    (supercuspidalUnitaryCoefficientCompactSupport k H hH ρ hirr hcusp c)

end Langlands.Aubert.General.RepresentedParabolic
