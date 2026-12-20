# Rational quotient masses and powers of geometric Frobenius

`Langlands.Ngo.Counting.extensionMass` proves
[`ExtensionMassStatement`](ExtensionMass.md). Let the commutative group scheme
\(G\) act on \(X\) over a finite field \(k\), with both schemes locally of finite
type and with quasi-compact geometric stabilizers. Let \(E/k\) be finite of
degree \(n\). Write \(F_k,F_E\) for geometric Frobenius over the two fields
and \(\sigma\) for the action of \(F_k\) on \(G(\bar k)\). Fix a
\(\sigma\)-invariant character \(\chi:G(\bar k)\to K^\times\) with \(K\) a
field of characteristic zero. Assume the degree \(n\) twist groupoid is finite
in the sense of `IsFinite`.

## The comparison and its weight

[`degreeTwists`](DegreeTwistsProof.md) gives a choice of identification
\(s:\bar E\simeq\bar k\) over \(k\) and an isomorphism
\(f:G_E(\bar E)\simeq G(\bar k)\) obtained by changing coefficients by \(s\)
and projecting to \(G\). It intertwines \(F_E\) with \(\sigma^n\). The
base-changed action has the same action morphism as `Lie.pullAction`, so
`action_eq` identifies the two actions. Local finite type passes to each
pullback, and `degreeTwists` transports the stabilizer hypothesis. Thus
[`quotientTwists`](QuotientTwistsProof.md) applies over \(E\).

Compose the resulting equivalences
\[
 [X_E/G_E]\!(E) \xrightarrow{d} \operatorname{SchemeTwists}(E)
 \xrightarrow{e} \operatorname{DegreeTwists}(k,n).
\]
Here the first groupoid uses fppf sheaf torsors with equivariant maps.
For each object \(A\), the first equivalence chooses a geometric section
\(x_A\). Write \(p_x\) for the element taking \(F_E(x)\) to \(x\). The two
object formulas give the weight pulled back from `twistWeight` along the
composite as
\[
 W(A)=\chi(f(p_{x_A})).
\]
Induction gives invariance of \(\chi\) under every power of \(\sigma\), so
the degree weight is defined and \(\psi=\chi\circ f\) is invariant under
\(F_E\).

## Independence of the two choices

For another section \(y\), `change_section` uses the arrow bijection of
[`torsorRealization`](TorsorRealizationProof.md) on the identity of \(A\),
with \(x_A\) at the source and \(y\) at the target. Its label \(h\) satisfies
\[
 p_y=h\,p_{x_A}\,F_E(h)^{-1}.
\]
Applying \(\psi\) cancels the two factors involving \(h\).

For another identification \(t\) over \(k\), `change_closure` forms the
\(k\)-automorphism \(g=t\circ s^{-1}\) of \(\bar k\). Functoriality of
`Spec.map` shows that \(g\cdot f(p_y)\) has precisely the underlying
morphism required for \(t\). To compare character values, `galois_invariant`
uses [`finiteFieldPoint`](../../AlgebraicGeometry/PointTopology/FiniteFieldProof.md).
For each \(p\in G(\bar k)\), the stabilizer \(U_p\) of the coefficient action
is open. By `isZHatGenerator_geometricFrobenius` and `denseRange_zpow_iff_pow`,
the nonnegative powers of \(F_k\) meet the open coset \(gU_p\). For such a
power \(F_k^i\) we have \(g\cdot p=\sigma^i(p)\), hence
\(\chi(g\cdot p)=\chi(p)\). Applying this to \(f(p_y)\) proves the required
formula for every \(y,t\).

## Normalization and uniqueness

Finiteness passes back along the composite equivalence, and
[`weightedCard_pullback`](../../CategoryTheory/GroupoidCardinality/Basic.md)
preserves the sum with its automorphism denominators. Since \(n>0\),
[`degreeNeutral`](DegreeNeutralProof.md) applied to an embedding
\(E\hookrightarrow\bar k\) over \(k\) identifies \(G^0(E)\) with the
fixed kernel of the component projection for \(\sigma^n\). Taking cardinalities
therefore gives
\[
 \#G^0(E)\,\operatorname{weightedCard}(W)=\operatorname{degreeMass}(n).
\]
Any weight witnessing `IsExtensionMass` agrees with \(W\) by evaluating its
section formula at \(x_A,s\). Indeed, `Over.OverMorphism.ext` identifies the
point in that formula with \(f(p_{x_A})\) by their underlying morphisms.
This forces the stated scalar. Conversely, for that scalar, \(W\) and the
sections \(x_A\) supply the required witnesses by the two independence arguments.
