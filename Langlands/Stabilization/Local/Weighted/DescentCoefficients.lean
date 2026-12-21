import Langlands.LinearAlgebra.GMFamilies
import Langlands.Stabilization.Coefficient.Geometry

/-! # Local descent coefficients on the twisted split components -/

noncomputable section

open Classical
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Stabilization.Local.Weighted

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (aG aR aM aL : Submodule ℝ E)

/-- `d^G_R(M,L)` with the Euclidean measures of the twisted split components. -/
def descentD : ℝ :=
  GMFamily.dDescent aM aG aR aL

/-- The direct sum condition on `𝒜_M^G` and `𝒜_L^G` in the stable descent formula. -/
def DescentComplementary : Prop :=
  Disjoint (aM ⊓ aGᗮ) (aL ⊓ aGᗮ) ∧ (aM ⊓ aGᗮ) ⊔ (aL ⊓ aGᗮ) = aR ⊓ aGᗮ

/-- `e^G_R(M,L)` in the quasi-split inner case. The three groups are the
full Galois-fixed dual centres in a common ambient group. -/
def descentE {H : Type*} [Group H] (ZG ZM ZL : Subgroup H) : ℝ :=
  if DescentComplementary aG aR aM aL then
    descentD aG aR aM aL / (ZG.relIndex (ZM ⊓ ZL) : ℝ)
  else 0

/-- Matrix realization using the two inclusions of fixed Levi centres into
the common ambient matrix group of the dual group. -/
def matrixDescentE {W : Type*} [Group W] [TopologicalSpace W]
    (G M L : TwistedMatrixLGroup W)
    (iM : Coefficient.fixedG M →* ComplexGL G.n)
    (iL : Coefficient.fixedG L →* ComplexGL G.n) : ℝ :=
  descentE aG aR aM aL (Coefficient.fixedG G) iM.range iL.range

end Langlands.Stabilization.Local.Weighted
