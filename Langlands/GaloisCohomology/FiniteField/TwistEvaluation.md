# Geometric Frobenius evaluation in multiplicative notation

Let \(P\) be an abelian group with an action by automorphisms of
\(\operatorname{Gal}(\bar k/k)\) for a finite field \(k\).
`Langlands.ProfiniteCohomology.twistModule` uses
`Langlands.GaloisCohomology.intRepOfMonoidEnd` to view \(P\) additively
as an integral representation. `ULift` places the integers in the
universe of the Galois group. Assume this representation is smooth,
so each element has open stabilizer.

Write \(\gamma\) for geometric Frobenius and \(\sigma\) for its action
on \(P\). `Langlands.ProfiniteCohomology.TwistEvaluationStatement`
asserts the existence of a group isomorphism
\[
 e:H^1_{\mathrm{cont}}(k,P)\longrightarrow (P_\sigma)_{\mathrm{tors}},
 \qquad e([z])=[z(\gamma)].
\]
Here `Multiplicative` writes the additive cohomology group
multiplicatively, and \(P_\sigma\) is `TwistCoinvariants`, the quotient
by the image of \(h\mapsto h(\sigma h)^{-1}\). In additive notation
this image is the range of \(1-\sigma\), equal to the range of
\(\sigma-1\). The sign change concerns the subgroup being divided out.
The formula uses the value of the cocycle itself.

Suppose further that \(P\to B\) is a surjective equivariant homomorphism
to a finitely generated abelian group with automorphism, and that
\(h\mapsto h(\sigma h)^{-1}\) is onto on its kernel. For every abelian
group \(D\) and homomorphism \(\kappa:H^1_{\mathrm{cont}}(k,P)\to D\)
the statement gives a finite-order homomorphism \(\chi:P_\sigma\to D\)
with finite image satisfying \(\chi(e(x))=\kappa(x)\).

The source is Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§§8.1.4 and 8.1.11–12, pp. 136–137 and 139. The component group is
the intended \(B\). This formulation combines the additive evaluation
in `GeometricEvaluationStatement` and the extension of
\(\kappa\circ e^{-1}\) in `Langlands.GroupTheory.CoinvariantExtensionStatement`.
The file states the comparison and extension without proving them.
