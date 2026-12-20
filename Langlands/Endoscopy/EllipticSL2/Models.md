# The full and neutral centralizers of an elliptic element in SL₂

`Langlands.Endoscopy.EllipticSL2.ModelsStatement` relates the matrix
centralizer calculation to the [semisimple and regular models](../SimultaneousTransfer/Source.md)
used for transfer. Write $G$ for the [special linear group scheme](../../GroupScheme/SpecialLinear.md)
of degree two over a field $F$ of characteristic zero. The group equivalence
`rationalMatrix F` takes a section of $G$ to its point on the affine test
algebra $F$ and then reads off the entries via `SpecialLinear.affinePointsEquiv`.
Denote this equivalence by $e$.

Let $d$ be nonsquare and $z=a+b\eta$ have norm one in $F(\sqrt d)$, with
$\eta^2=d$ and $b\ne 0$. For **every** $\delta\in\mathrm{SL}_2(F)$ with
the same trace as $M_d(z)$, put $p=e^{-1}(\delta)$ and use the identity
twist. The statement requires a `RegularModel` for $p$. For any
`SemisimpleModel` at this point, with full centralizer morphism $i:Z\to G$,
it also requires that $Z$ be a torus and that

$$
 \operatorname{im}(Z^\circ(F)\to G(F))=C_{G(F)}(p),\qquad
 e\big(\operatorname{im}(Z^\circ(F)\to G(F))\big)
     = C_{\mathrm{SL}_2(F)}(\delta).
$$

The left subgroup in the first equality is `neutralPoints i` and the right
subgroup uses `rationalTwist` as in [AlgebraicOrbit](../SimultaneousTransfer/AlgebraicOrbit.md).
At $\delta=M_d(z)$ the last centralizer must equal the range of `embed d`.
These are subgroup equalities, so they specify the denominators of the
left quotients used in the orbital integrals. They assert no equality of
measures or integrals.

This is a derived formulation of the elliptic centralizer calculation in
T. Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*,
§2.2, printed pp. 52–54, especially (2.2.1) on p. 53
(`singapore-endoscopy-beyond-2024`, PDF pp. 65–67, SHA-256
`4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).
The passage to arbitrary representatives uses the [trace fibre](Conjugacy.md).
Conjugation by a rational invertible matrix acts on the special linear
group scheme, and a torus equals its identity component. The statement
also calls for geometric preservation of a Borel pair as required by
`TwistedSemisimple`. These conclusions are proof obligations.
