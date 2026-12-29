# From product rows to the realized geometric transfer

`realizedTransfers` proves
[`RealizedTransfersStatement`](RealizedTransfers.md). Fix a proper
elliptic class at the given set $V$ of places. Write $r,t$ for the
source and target restrictions, $K$ for the stable kernel of the
geometric target and $q$ for the quotient map by $K$. With the transfer
hypotheses supplied by `Inputs`, let $P$ be the linear map
[`Compatible.pull`](../Ordinary/ProjectedTransfer.md) to this quotient.
For a finite match $(a,b)$ one has $P(a)=q(t(b))$ by
`Compatible.pull_match`. Thus a geometric match $(f,g)$ witnessed by
$(a,b)$ satisfies $r(a)=f$ and $q(g)=P(a)$.

## Existence and uniqueness

Surjectivity of $r$ gives a lift $a$ of any source test $f$.
Since $V$ contains the exceptional set, `TransferData.existsAt` gives
a finite match $b$ for $a$. Take $g=t(b)$. For an admissible $f$,
`admissible_matches` uses `AdmissibleLift` to choose $a$ together with
an admissible $g$ satisfying $q(g)=P(a)$. Taking any finite match $b$
for this $a$ gives $g-t(b)\in K$, as required by `Match`.

For two lifts with the same restriction, `Compatible.eq_of_match` gives
$q(t(b))=q(t(b'))$ for their matched targets. Applying the quotient
criterion to the two witnesses of `Match` gives $q(g)=q(g')$, hence
$g-g'\in K$. This is `match_unique`.

## Evaluations

For $d$ in the stable basis, its evaluation $B_d$ kills the stable
kernel by definition of membership in $\Delta$. Compose the induced
functional on the quotient with $P$. The result `pulled` is a linear
functional on the source stage. Compare it with the functional
`sourceForm` composed with $r$, using the endoscopic evaluation of
the image of $d$ and zero in the absence of an image.

By `PiTensorProduct.ext` and `MultilinearMap.ext` it suffices to check
products. Choose matching tests for each of their blocks using
`existsMatches` from `TransferData.inputs`, keeping all the infinite
places together. `MatchingFamily.matchesAt_tprod` makes the two products
a finite match. The evaluation of `pulled` is therefore $B_d$ on the
restricted target product. If $d$ has no image, `ProductRows` makes this
value zero. If its image is $\delta$, `ProductRows` gives the sum on the
left below for $a$ the source product. The third conjunct of
[`transferRows`](TransferRowsProof.md) identifies it with the right side.

$$
\sum_{\gamma\in\operatorname{supp}(D.\mathrm{transfer}\,\delta)}
  D.\mathrm{transfer}\,\delta\,\gamma\,
  D.\mathrm{invariant}\,\gamma\,(r(a))
= D.\mathrm{endoscopic}\,\delta\,(r(a)).
$$

This proves `pulled_eq` on the entire source stage. For an arbitrary
geometric match, $B_d(g-t(b))=0$ since $g-t(b)\in K$. Hence
$B_d(g)=B_d(t(b))$, and `pulled_apply` and `pulled_eq` give the required
value of `sourceForm` at $f=r(a)$. This proves `matches_basis`.

Apply the argument at each proper class to obtain `R.proper.Matches`.
Under the assumed independence of representatives, `Setting.iota_eq`
identifies the realized coefficient with the value on the class, and
`TransferSetup.GoodOutside.mono` enlarges the exceptional set to $V$.
The proof uses the local, lifting, dimension and auxiliary inputs of
the statement and no induction hypothesis on coefficients.
