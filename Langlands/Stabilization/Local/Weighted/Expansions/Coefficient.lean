import Langlands.Stabilization.Local.Weighted.Expansions.Lattice
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Test pairings for logarithmic coefficients modulo an annihilator -/

noncomputable section
open Filter Langlands.Endoscopy.Weighted.LogGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w
variable {D : Type v} [AddCommGroup D] [Module ℂ D]
  {T : Type w} [AddCommGroup T] [Module ℂ T]
  {T' : Type*} [AddCommGroup T'] [Module ℂ T']

/-- Common kernel in the distribution variable of a linear family of tests. -/
def testAnnihilator (r : T →ₗ[ℂ] Module.Dual ℂ D) : Submodule ℂ D :=
  LinearMap.ker r.flip

/-- The induced distributions obtained by evaluation on all tests. -/
def evaluateQuotient (r : T →ₗ[ℂ] Module.Dual ℂ D) :
    (D ⧸ testAnnihilator r) →ₗ[ℂ] Module.Dual ℂ T :=
  (LinearMap.range r.flip).subtype ∘ₗ r.flip.quotKerEquivRange.toLinearMap

variable (V : Type u) [AddCommGroup V] [Module ℂ V]

/-- Evaluate a logarithmic coefficient in the second tensor factor. -/
def testCoefficient (r : T →ₗ[ℂ] Module.Dual ℂ D) :
    V ⊗[ℂ] (D ⧸ testAnnihilator r) →ₗ[ℂ] T →ₗ[ℂ] V :=
  dualTensorHom ℂ T V ∘ₗ (evaluateQuotient r).rTensor V ∘ₗ
    (TensorProduct.comm ℂ V (D ⧸ testAnnihilator r)).toLinearMap

/-- The map induced on coefficients by enlarging the annihilator. -/
def projectCoefficient {r' : T' →ₗ[ℂ] Module.Dual ℂ D} {r : T →ₗ[ℂ] Module.Dual ℂ D}
    (h : testAnnihilator r' ≤ testAnnihilator r) :
    V ⊗[ℂ] (D ⧸ testAnnihilator r') →ₗ[ℂ] V ⊗[ℂ] (D ⧸ testAnnihilator r) :=
  ((testAnnihilator r').mapQ (testAnnihilator r) LinearMap.id h).lTensor V

/-- Equivalence of two germs witnessed by representatives with a power-saving difference. -/
def GermEquivalent {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {I : Type} [Fintype I] (S : Finset (I → ℤ))
    (d : Torus F I → ℝ) (x y : Germ (atOne F I) ℂ) : Prop :=
  ∃ f g : Torus F I → ℂ, germ F I f = x ∧ germ F I g = y ∧ Equivalent S d f g

end Langlands.Stabilization.Local.Weighted.Expansions
