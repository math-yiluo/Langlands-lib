# Stabilizers on lines in a Borel via the Bruhat decomposition

`Langlands.Ngo.borelLine` proves [`BorelLineStatement`](BorelLine.md).
Let \(k\) be algebraically closed and let the affine group \(G\) have a
split pinning \(p\) satisfying `GoodCharacteristic k p.base`. Given a
Borel \(j:H\to G\) and any \(X\) in the Lie algebra of its image, the
proof constructs \(Y\) in the same Lie algebra such that
\[
  \operatorname{Stab}_{G(k)}(X+cY)\subseteq j(H(k))
\]
for all but finitely many \(c\in k\). The exceptional set depends on the
line and works for all stabilizing elements at once. It may contain zero.

## How the toral component controls the stabilizer

Take the positive Borel \(B\) of the pinning with torus \(T\) and
unipotent radical \(U\). By `principalBorelLie_eq_iSup` and
`principalUnipotentLie_eq_iSup`, splitting off degree zero in the
principal grading writes \(X=t+z\), where \(t\) is the image of a tangent
vector \(\xi\) of \(T\) and \(z\in\operatorname{Lie}U\). Denote by \(D\)
the sum of **all** nonzero \(T\)-weight spaces. It contains
\(\operatorname{Lie}U\) and meets the zero-weight space
\(\operatorname{Lie}T\) only at zero.

On every test scheme the commutator of two points of \(B\) belongs to
\(U\). Indeed, conjugation by `p.positiveGm` gives both points limits
in \(T\), so their commutator has limit one. Applying this to a constant
point \(b\) and the dual-number point for \(X\) gives
\(\operatorname{Ad}(b)X-X\in\operatorname{Lie}U\). Consequently
\(\operatorname{Ad}(b)X-t\in D\).

If \(g\in G(k)\) fixes \(X\), use `absoluteBruhatCovering` to write
\(g=b_1 n b_2\) with \(b_i\in B(k)\) and \(n\) normalizing \(T\). Then
\[
  \operatorname{Ad}(n)\operatorname{Ad}(b_2)X
    = \operatorname{Ad}(b_1^{-1})X.
\]
The normalizer permutes the weight spaces, preserving both the
zero-weight space and the sum \(D\), even when a positive weight becomes
negative. Comparing the zero-weight components gives
\(\operatorname{Ad}(n)t=t\). If the root discriminant is nonzero at
\(\xi\), `toralCentralizer` puts \(n\) in \(T(k)\), hence \(g\) in \(B(k)\).

## Choosing the direction and transporting the line

For each root \(\alpha\), its differential takes the value \(2\) on the
corresponding coroot tangent. This is nonzero by
`GoodCharacteristic.two_ne_zero`. The lemma `vanishes` identifies
vanishing of the tangent map with vanishing of the coefficient of
\(\varepsilon\) in the dual-number character value. Thus each kernel is
proper. Since \(k\) is infinite, `perturb` chooses one vector \(v\) in
\(\operatorname{Lie}T\) outside the finite union of these kernels.
For each root,
\[
  d\alpha(\xi+cv)=d\alpha(\xi)+c\,d\alpha(v)
\]
vanishes for at most one scalar. Off the union of these finite sets,
`toralTangent` and `rootDiscriminant_val` identify the discriminant with
a product of nonzero factors. For an empty root system the product is
one and the direction may be zero. Taking \(Y\) to be the image of \(v\)
leaves \(z\) unchanged, so the preceding argument applies to \(X+cY\).

Finally `borelConjugacy` supplies \(a\in G(k)\) carrying the given Borel
to \(B\). The lemma `transfer` compares the two images on arbitrary test
schemes, including dual numbers. By `Lie.targetMapLinear_innerIso` the
differential is \(\operatorname{Ad}(a)\). We construct the line at
\(\operatorname{Ad}(a)X\) and transport its direction back by
\(\operatorname{Ad}(a^{-1})\). Conjugating a stabilizer by \(a\) then
gives containment for the original Borel with the same exceptional set.

## Relation to Ngô's argument

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ.
Math. IHÉS **111** (2010), Lemma 2.4.3, p. 34, extends containment from
the regular semisimple locus by flatness. The line construction gives a
generic rational-point containment for a specialization argument.
Passing to the full centralizer at a regular point is a separate step.
