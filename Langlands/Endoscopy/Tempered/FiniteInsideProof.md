# Finite local detection when the parabolic lies in the identity component

`FiniteLocal.insideResult` constructs a witness for `TablePlace.TwoCoset` in the even orthogonal case of the connected convention in AGIKMS, Remark D.2.2. Write \(H\) for the identity component. The theorem assumes `Inside`, the nonarchimedean and locally compact structure on \(H\), and a compact open subgroup inside every open subgroup of the Levi.

## Restriction and support

Let \(j\) be any intertwiner extending sections by zero from \(H\). At \(x\) the ambient integral samples \(jf\) at \(w^{-1}nx\). The lift \(w\) and every radical element \(n\) belong to \(H\), so this point belongs to \(H\) exactly when \(x\) does. For \(x\in H\) each smooth dual test of the integrand therefore agrees with the connected formula for \(f\). For \(x\notin H\) it agrees with the zero formula.

The hypotheses `Ambient` and `Connected` give scalar integral representations on a common parameter line. In both comparisons `Formula.compare` identifies the quotient integrands on representatives, cancels the common nonzero factor on a punctured neighborhood of convergence, and continues the equality meromorphically. Continuity at zero gives equality there. Smoothness and compact open cofinality allow `separate` to recover vector equality. This proves the comparison for the unpaired maps.

`Inside.connectedOperator` uses the given Levi extension restricted along the connected parabolic projection with the same half modulus. Applying that extension to the equality on \(H\) and retaining vanishing of the unpaired output off \(H\) gives `Inside.onSections`.

## The distinguished occurrence

`GenericData.heredity` uses the assumed Bruhat geometry and smooth inflation to identify each inducing Whittaker space with that of its connected induced piece. The unique generic inducing occurrence thus gives a line on its piece, and a nontrivial space on any other piece would contradict uniqueness. For surjectivity of the ambient paired map, first undo the induced equivalence from the Levi extension and then apply the right inverse supplied by `InverseLaw` for the normalized operator. The two-coset geometry, preservation of Haar measure, stability of the Whittaker datum, admissibility and splittings come from `Inside`. No value of the paired action on the Whittaker line is assumed or computed here.
