import Langlands.Stabilization.Geometric.CoefficientFamilies

/-! # Weight conventions in the geometric recursion -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Conventions

open Global Geometric

universe u v w r

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
  {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
  {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
  (C : CoefficientFamilies.{u,v,w,r} D)

/-- Use the indicated rational weight for each proper representative, keeping the
same transfers and lower coefficients in both geometric recursions. -/
def withEllipticWeights (q : C.proper.reps.Index → ℚ) : CoefficientFamilies.{u,v,w,r} D where
  proper := { C.proper with aux := fun e => { C.proper.aux e with weight := q e } }
  invariant := C.invariant
  lower := C.lower
  lowerEll := C.lowerEll
  finite := C.finite

/-- The contribution in one part, evaluated on tests of the auxiliary groups.
The fibre retains every preimage of each target index. -/
def transferredPart (q : C.proper.reps.Index → ℚ) (k : GeometricRange) (p : ζ.Part V)
    (g : ∀ e, (C.proper.aux e).tests.space) : ℂ :=
  ∑ x ∈ (C.lowerFibre k p).support,
    C.lowerFibre k p x * (q x.val.1.1 : ℂ) *
      (C.proper.aux x.val.1.1).basis.endoscopic x.val.1.2.val (g x.val.1.1)

end Langlands.Stabilization.Conventions
