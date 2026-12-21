# The local geometric indices

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.3.1, printed p. 1149, defines the geometric density \(i'(\gamma)\).
X.3.2, p. 1152, introduces \(d(\theta), X(\gamma), k(\gamma)\) and
\(x(\gamma)\). The definitions below give these factors on the strongly
regular locus. They use the rational chart of
`Langlands.Endoscopy.SimultaneousTransfer`. The base point of the chart
identifies \(\tilde M(F)\) with \(M(F)\), with conjugation
\(p\mapsto y^{-1}p\theta(y)\). In the application \(M\) is a connected
reductive group over a characteristic-zero local field. Several constructions
make sense over a general field.

## Counting rational classes

Take `g : Regular θ` representing \(\gamma\). On this locus geometric
conjugacy is stable conjugacy (vol. 1, I.4.4, printed p. 81).
`GeometricIndices.StableFibre` uses `geometricConjugate` after extension
to an algebraic closure. `X` is the quotient of those rational points by
conjugation by \(M(F)\). In particular the identity conjugator supplies a
class. The map `classesEquiv` takes a member of a finite transversal
`StableRepresentatives` to its class. The uniqueness and covering properties
of the transversal give injectivity and surjectivity. Thus `finiteX` and
`k_eq_card` give finiteness and the cardinality from any such transversal.
`k` uses `Nat.card`, and `x` requires a finite class set.

Let \(C=\operatorname{Cent}_M(\gamma)\). Then
\[
 c(\gamma)=[C(F):C^\circ(F)],\qquad
 k(\gamma)=\#X(\gamma),\qquad x(\gamma)=c(\gamma)/k(\gamma).
\]
`centralizerCount` uses `componentIndex` and the image `neutralPoints` of
the rational points of the algebraic identity component. On the model of
`Source` this is its `Source.index` in `SimultaneousTransfer.MatchingRows`.
`schemeCentralizer` identifies this quotient with the rational component
quotient of the representing group scheme. It is finite and nonempty.
`centralizerCount_congr` uses the equality of neutral point subgroups for
two smooth affine representatives of the same fixed subgroup functor.
In particular `x_pos` gives a positive factor without any connectedness
assumption on the full centralizer.

## Measures and the determinant

`TwistedSplitComponent` realizes \(A_{\tilde M}\) as a central split torus
fixed pointwise by \(\theta\) through which every such subtorus factors
(vol. 1, I.1.1, p. 3). `EllipticMeasure` takes the Haar measure on
\(C^\circ(F)\) and uses `OrbitMeasure` for the subgroup \(A_{\tilde M}(F)\).
This gives the subgroup Haar measure and a quotient measure compatible with
them by the Weil integration formula. The rational point topology comes
from the affine scheme and the quotients carry their Borel structures.
The quotient is required to be compact and the measure finite. Left cosets
implement the displayed quotient since the subgroup is central. With these
measure choices, `iPrime` and `iPrime_mul_x` give
\[
 i'(\gamma)=\frac{\operatorname{vol}(C^\circ(F)/A_{\tilde M}(F))}{c(\gamma)},
 \qquad i'(\gamma)x(\gamma)=
 \frac{\operatorname{vol}(C^\circ(F)/A_{\tilde M}(F))}{k(\gamma)}.
\]
The second equality cancels the positive rational component index. The
measure on the space of elliptic classes in the outer integral is separate.

In the pinned norm chart, `NormData.det` descends the determinant of
\(1-\theta\) on \(\mathfrak t/\mathfrak t^\theta\).
`dTheta` takes its normalized local absolute value by the forward scaling
of additive Haar measure on \(F\) (vol. 1, I.2.4, p. 35). At a
nonarchimedean place `twistRoot_sq` uses the identification of this scaling
with the residue-normalized absolute value to prove that the square of the
Library's transfer multiplier `NormData.twistRoot` is \(d(\theta)\).
This accounts for the determinant normalization used in X.3.2. The sum over
matching endoscopic classes and the comparison of orbital integrals are
separate from these indices.
