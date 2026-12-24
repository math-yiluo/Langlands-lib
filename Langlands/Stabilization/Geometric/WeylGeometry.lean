import Langlands.Stabilization.Geometric.AdmissibleReplacement

/-! # Generalized Weyl polynomials on local components and the height domain -/

noncomputable section

open Langlands.Global

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

/-- The shifted adjoint characteristic polynomial depends only on the
semisimple part. Its coefficients are continuous in the point topology.
On the height domain they satisfy the regularity and central invariance
used for admissible replacement. -/
def WeylGeometryStatement : Prop :=
  (∀ (k : Type u) [Field k] [CharZero k] (C : Component k),
    (∀ x s : C.points, C.HasSemisimplePart x s →
      weylPolynomial C.reductive x = weylPolynomial C.reductive s) ∧
    ∀ [TopologicalSpace k] [IsTopologicalRing k],
      letI := C.pointTopology
      ∀ n : ℕ, Continuous (fun x : C.points => (weylPolynomial C.reductive x).coeff n)) ∧
  ∀ (F : Type u) [Field F] [NumberField F] (G : GlobalKGroup F)
    (Z : GlobalCentralTorus G) (S : Finset (Place F)), Z.WeylRegularity S

end Langlands.Stabilization.Geometric
