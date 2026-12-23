import Langlands.Endoscopy.Nonstandard.TripleFamilies
import Langlands.Endoscopy.LieKernel.CartanExponential

/-! # Orbit measures from the exponential chart and quotient measures

`OrbitMeasuresExistStatement` asks, at every rational point of a regular stable
toral class, for a centralizer Lie measure, a torus Haar measure related to it
through the exponential, and a quotient measure compatible with the ambient Haar
measure. This module reduces it to three inputs: regularity of the rational
points of a regular stable toral class (`LieKernel.ToralRepsStatement`), the
correspondence of Haar measures through the exponential on a regular centralizer
(`LieKernel.CartanExponentialExistsStatement`), and the descent of connected
reductivity from an algebraic closure to the ground field, which makes the ambient
rational points unimodular. -/

namespace Langlands.Endoscopy.Nonstandard

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme

universe u

/-- A group scheme over a field `F` is connected reductive as soon as its base change
to an algebraic closure `K` of `F` is: smoothness and affineness descend along the
faithfully flat base change, connectedness passes to the image of the surjection
`G_K → G`, and the unipotent radical of a smooth connected affine group over an
algebraically closed field stays trivial under extension of the algebraically
closed field. -/
def ReductiveDescentStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [IsAlgClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))),
    IsConnectedReductive ((GroupScheme.baseChange (algebraBaseMap F K)).obj G) →
      IsConnectedReductive G

/-- Regular rational points of pinned toral classes, Haar measures in the
exponential chart of a regular centralizer and the descent of connected
reductivity give orbit measures with every prescribed centralizer Lie measure. -/
def OrbitMeasuresReductionStatement : Prop :=
  LieKernel.ToralRepsStatement → LieKernel.CartanExponentialExistsStatement.{0} →
    ReductiveDescentStatement.{0} → OrbitMeasuresExistStatement

end Langlands.Endoscopy.Nonstandard
