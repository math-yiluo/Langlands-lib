import Langlands.Endoscopy.Weighted.HyperspecialExponential.Adjoint
import Langlands.Endoscopy.Weighted.HyperspecialExponential.Lie

/-! # Integral exponential pairs for a reductive model -/

universe u

namespace Langlands.Endoscopy.Weighted

open GroupScheme IntegralExponential

/-- The exponential graph carries topologically nilpotent elements of the
model Lie lattice exactly to integral points among the given pairs. -/
theorem hyperspecialExponential : HyperspecialExponentialStatement.{u} := by
  intro F _ _ _ _ _ G hG M hM
  let : AlgebraicGeometry.IsAffineHom G.X.hom := hG.isAffineHom
  intro hb X g ht hx
  exact (mem_hyperspecialLattice_iff M hM hb ht).trans
    (bracket_iff_integral hG M hM hb ht hx)

end Langlands.Endoscopy.Weighted
