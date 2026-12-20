# Exactness by character restriction

`Langlands.Ngo.Local.auxiliaryRootSequence` proves the affine test
calculation for the auxiliary construction of Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §3.9, pp. 51–52.

Let \(X\) be the character lattice and \(Q\subseteq X\) its root lattice.
The hypothesis on the images of invariant polynomials identifies the
supplied base map with `auxiliaryBase` by extensionality.

To construct the projection to \(D(Q)\), the proof establishes descent of
invariant units on the cameral cover. The sum of the Weyl translates of a
polynomial is invariant, so this sum defines a linear trace to the
invariant ring. After tensoring with the test algebra, the trace followed
by pullback is the Weyl sum. In the opposite order the composite is
multiplication by the Weyl group order, which is a unit by good
characteristic. This gives both injectivity of pullback and descent of
invariant elements. Descending a unit and its inverse gives a unit on the
test algebra.

The isomorphism from `auxiliaryCover_exists` transports equivariance and
the reflection conditions to the original cover. In detail, `cover_act`
intertwines the two Weyl actions, and `weylEquiv_ofIdx` matches reflections
with the same root index. Thus composition with the cover isomorphism or
its inverse preserves the geometric points fixed by each reflection. At
such a point the corresponding root must evaluate to one. The lemmas
`value_root` and `value_exists` give the two directions of this transport.

The inclusion acts by precomposition with \(r(q,x)=q+x\), so surjectivity of \(r\) proves
injectivity. Evaluation on \((q,-q)\) is Weyl invariant, and unique
descent of its value defines the projection. This projection kills the
inclusion since \(r(q,-q)=0\). Conversely, if a character evaluation \(b\) projects to the
identity, it is trivial on \((q,-q)\). The decomposition
\[
 (q,x)=(0,r(q,x))+(q,-q)
\]
then shows that \(a(y)=b(0,y)\) factors \(b\) through \(r\).
Equivariance descends by surjectivity of \(r\), and evaluating on the
auxiliary roots gives the original reflection conditions.

Finally, a character evaluation \(\chi\) on \(X\) gives a constant
evaluation \((q,x)\mapsto\chi(-x)\) on the cover. The Weyl group fixes the
second coordinate, and the auxiliary roots have second coordinate zero.
Evaluation at \((q,-q)\) therefore gives \(\chi(q)\). Naturality of the
cover isomorphism and uniqueness in descent give naturality of the three
homomorphisms. Thus `sectionMap` lifts restriction from \(D(X)\) to
\(D(Q)\). Surjectivity of the projection on arbitrary test rings is not
asserted.
