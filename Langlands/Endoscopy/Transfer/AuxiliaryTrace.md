# Central coordinates for an ordinary auxiliary group

`Exponential.AuxiliaryTraceStatement` concerns an auxiliary extension with
ordinary conjugation on the covering group \(J\), over any field \(F\) of
characteristic zero. Write \(r(x)\) for the matrix of a rational point in a
finite dimensional representation of \(J\). Let \(Z\) be the \(F\)-linear
span of the matrices \(r(c)\) of rational points of the central torus.

The statement asks for a linear projection \(P\) onto \(Z\), fixing the
identity and satisfying
\[
  \operatorname{tr}(P(a)b)=\operatorname{tr}(ab)\quad(b\in Z),\qquad
  P(r(c)a)=r(c)P(a).
\]
The coordinates \(P(r(x))\) agree for geometrically conjugate rational
points. Neither faithfulness of the representation nor a splitting of the
extension is assumed.

This is an internal linear algebra step for finding neighborhoods of the
identity on the covering group. The central matrices are commuting
semisimple operators and their span is a unital algebra. Nondegeneracy of
the trace pairing on a singly generated semisimple algebra
(`Langlands.matrixTraceBilin_restrict_adjoin_nondegenerate`) suggests
testing each element of the span against its own generated algebra. The
resulting projection can be detected by traces after central translation,
which explains the geometric invariance. In the local field setting one
can use the coordinates to constrain central translates that meet a
neighborhood. The statement itself makes no topological assertions.
