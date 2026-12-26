import Langlands.Endoscopy.Global.Principal
import Langlands.Stabilization.Elliptic.DualModel.LieDimension

/-! # A datum realized by a group isomorphic to `G*` is principal -/

noncomputable section

open Langlands.Group.AlgebraicMatrixPowers Langlands.Group.MatrixGroupLieAlgebra

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option autoImplicit false

namespace Langlands.Group.MatrixGroupLieAlgebra

/-- A polynomially defined subgroup `H` of a connected polynomially defined group `K` of
`GL_n(ℂ)` whose Lie algebra has the dimension of that of `K` is all of `K`. -/
theorem eq_of_le_of_finrank_eq {n : ℕ} {H K : Subgroup (GL (Fin n) ℂ)}
    (hH : IsPolynomiallyDefined H) (hK : IsPolynomiallyDefined K)
    (hconn : IsConnected (K : Set (GL (Fin n) ℂ))) (hle : H ≤ K)
    (hdim : Module.finrank ℂ (lieAlgebra K hK) = Module.finrank ℂ (lieAlgebra H hH)) : H = K := by
  have hlie : lieAlgebra H hH = lieAlgebra K hK := by
    apply LieSubalgebra.toSubmodule_injective
    exact Submodule.eq_of_le_of_finrank_eq (lieAlgebra_mono hK hle) hdim.symm
  refine le_antisymm hle (le_of_forall_expUnit_mem (hH := hK) hconn fun X hX => ?_)
  rw [← hlie] at hX
  exact expUnit_mem hX

end Langlands.Group.MatrixGroupLieAlgebra

namespace Langlands.Endoscopy.Global

/-- If the group realizing a global endoscopic datum is isomorphic to the quasi-split inner form
`G*`, the datum is principal. The dual groups of the two dual models have Lie algebras of the
same dimension; since the dual group `Ĝ'` of the datum lies in the connected group `Ĝ`, the two
groups are equal. -/
theorem Realization.principal {F : Type} [Field F] [NumberField F] :
    Realization.PrincipalStatement (F := F) := by
  intro S D R ⟨e⟩
  rw [Setting.Datum.isPrincipal_iff_dual, ← R.dual_eq, S.dual_eq_galois]
  exact eq_of_le_of_finrank_eq (Endoscopy.Data.isPolynomiallyDefined_dual R.dualModel.algebraic)
    (Endoscopy.Data.isPolynomiallyDefined_dual S.dualModel.algebraic) S.galoisL.connected
    (S.dual_eq_galois ▸ R.dual_le)
    (Stabilization.Elliptic.DualModel.finrank_lieAlgebra_dual_eq_of_iso S.dualModel
      R.dualModel S.twist.star.reductive R.group.reductive e)

end Langlands.Endoscopy.Global
