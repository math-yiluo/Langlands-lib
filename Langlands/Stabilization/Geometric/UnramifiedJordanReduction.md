# From descent at \(S\) to the elliptic forms at \(V\)

In *A stable trace formula III. Proof of the main theorems*, §2, Lemma 2.1,
pp. 16–18, Arthur expands each elliptic coefficient at \(V\) in products at
\(S\) before applying descent. This module gives sufficient hypotheses for
that step in the indexed products of *A stable trace formula I*, §8,
(8.4)–(8.9). The two conclusions `JordanRestriction.endoscopic_reduction`
and `JordanRestriction.stable_reduction` are the identities of III, Lemma 2.1.
The definitions below isolate compatibility conditions used in this argument.

## Restriction and the noncentral terms

Fix the central extension \(q\) with kernel \(Z\), character \(\zeta\),
\(V\subseteq S\), the indexed product \(I\), and the unramified test \(u\)
at \(S\setminus V\). Write \(C\) for the coefficient family at \(S\) and
\(C_V\) for the one specifying the extended ranges at \(V\).
`JordanRestriction` requires four properties.

* If \(\gamma\times k\) is ordinary elliptic, so is \(\gamma\).
* For an admissible extended elliptic product \(\gamma\times k\), centrality
  at \(S\) implies that \(\gamma\) is a central translate of a unipotent
  index at \(V\).
* The same implication holds for \(\delta\times\ell\) in the extended
  endoscopic basis.
* If \(f\) is stably null at \(V\), then \(f\otimes u\) is stably null at \(S\).

Here centrality at \(S\) uses `Descent.CentralΓ` or `Descent.CentralΔE`.
At \(V\), the translate is taken in `CentralJordan` by the image of a
rational central element bounded outside \(V\). The lift implicit in this
change of description is part of the hypotheses.

Assume `C.EllipticInputs` and `C.AdmissibleParts`. The support assertions
of `coefficientRecursion` allow the ordinary and extended sums to run over
all unramified indices. In the ordinary case one first extends the coefficient
by zero off \(\Gamma_{\rm ell}(G,V,\zeta)\). Elliptic projection makes
every ordinary summand zero there. On a part where the invariant and lower
inputs vanish, `zero_part` kills both derived coefficient families.

On the remaining parts, `Descent.NoncentralComparison q C` supplies the
two comparisons of *A stable trace formula II*, §2, Proposition 2.1, as
external hypotheses. If \(\gamma\) is noncentral, `invariant_noncentral`
therefore identifies the two coefficients term by term. On the endoscopic
side let \(\delta\) be noncentral and outside the stable subset. If
\(\delta\times\ell\) were stable, then for every stably null \(f\)

\[
  0=(f\otimes u)^E_G(\delta\times\ell)
    = f^E_G(\delta)\,r_u(\ell).
\]

For \(r_u(\ell)\ne 0\), `stable_of_product` would give stability of
\(\delta\). Thus `stable_noncentral` can use Proposition 2.1(b) on every
potentially contributing product. A zero weight already kills the summand.

## Central terms and reindexing

Write \(A=a^{G,\mathcal E}_{\rm ell}-a^G_{\rm ell}\) at \(S\) and
\(B=b^G_{\rm ell}\) for quasisplit \(G\). For each bounded central
translate \(z\) and \(\alpha\in\Gamma^{\mathcal E}_{\rm unip}(G,V,\zeta)\),
`CentralProductDescent` asks for a permutation \(\sigma\) of the
unramified invariant indices preserving \(r_u\) such that

\[
 A(z\alpha\times\sigma k)=A(\alpha\times k)
 \qquad\text{if } r_u(k)\ne0.
\]

It also requires that each extended elliptic product \(\alpha\times k\)
be unipotent and that `FiniteEllipticRows` hold at \(\alpha\) and
\(z\alpha\). The latter means finite support of the two weighted rows
separately. It justifies subtraction inside the sum.
`invariant_central` uses the support and unipotence conditions to identify
the unipotent rows with the unrestricted rows at \(\alpha\), then reindexes
the translated difference by \(\sigma\).

`CentralProductDescentE` asks for unipotence of extended elliptic products
\(\beta\times\ell\) for \(\beta\in\Delta^{\mathcal E}_{\rm unip}(G,V,\zeta)\).
When \(z\beta\) lies outside the stable subset, it asks for a permutation
of the endoscopic unramified indices preserving their weights and satisfying

\[
 B(z\beta\times\sigma\ell)=B(\beta\times\ell)
 \qquad\text{if } r_u(\ell)\ne0.
\]

`stable_central` uses the same change of variables. No subtraction is
involved. Reindexing a `finsum` is valid even for infinite support, where
Lean assigns the sum value zero. Interpreting these coefficients as finite
sums still requires the corresponding support property.

These product identities are explicit external descent inputs motivated
by the central case of II, Corollary 2.2, as used in III, pp. 17–18.
In particular II, Corollary 2.2(b), as printed, quantifies over
\(\Delta_{\rm ell}\). The hypothesis here covers products over the
**complement** of the stable subset at \(V\). The module does not derive
this extension from the printed corollary.

Finally `endoscopicEllipticReduction` and `stableEllipticReduction` use
the resulting four coefficient laws, preservation of the extended elliptic
ranges under translation of unipotent indices, and the indicated finite
supports of the forms at \(V\). The first conclusion expresses the
elliptic difference as a sum of translated unipotent differences. The
second expresses the stable elliptic form on stably null tests as a sum
of translated stable unipotent forms.
