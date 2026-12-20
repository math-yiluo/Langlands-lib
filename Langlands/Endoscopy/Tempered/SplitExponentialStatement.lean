import Langlands.Endoscopy.Tempered.ExponentialProductStatement
import Langlands.Endoscopy.Tempered.SplitTraceStatement
import Langlands.Analysis.UltrametricMatrixPower
import Langlands.Galois.Local.AbsoluteDefinitions

/-! # Exponential coordinates for split symplectic and odd orthogonal groups -/

noncomputable section
open scoped Topology Matrix.Norms.Elementwise
namespace Langlands.Endoscopy.SplitBC
open Filter NormedSpace Tempered

attribute [local instance] UltrametricMatrix.isUltrametricDist

/-- Closed balls for the maximum of the matrix entry norms on the Lie algebra. -/
def lieBall (b : Family) (n : ℕ) (F : Type) [NormedField F] [IsUltrametricDist F]
    (r : ℝ) : AddSubgroup (lieSpace b n F) where
  carrier := {x | ‖x.val‖ ≤ max r 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := (IsUltrametricDist.norm_add_le_max x.val y.val).trans (max_le hx hy)
  neg_mem' {x} hx := by
    change ‖-x.val‖ ≤ _
    rwa [norm_neg]

/-- The ordinary matrix exponential gives a chart through the identity
with simultaneous second and third order bounds in the entrywise norm. -/
def SplitExponentialStatement : Prop :=
  ∀ (b : Family) (n : ℕ) (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F],
    letI := LocalGalois.localNormedField F
    letI := LocalGalois.localNormedField_ultrametric F
    ∃ (e : OpenPartialHomeomorph (lieSpace b n F) (points b n F))
      (c : lieSpace b n F →+ lieSpace b n F →+ lieSpace b n F),
      0 ∈ e.source ∧ e 0 = 1 ∧
      (∀ X ∈ e.source, ((e X).val : Mat b n F) = exp X.val) ∧
      (∀ X Y, (c X Y).val = (2 : F)⁻¹ • (X.val * Y.val - Y.val * X.val)) ∧
      ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
        QuadraticChart e (lieBall b n F r) (lieBall b n F (D * r ^ 2))
          (lieBall b n F (D ^ 2 * r ^ 3)) c

end Langlands.Endoscopy.SplitBC
