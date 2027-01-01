# A criterion for descent of extended transfer entries

`ExtendedTransferStatement` states the passage from regular transfer to
the extended factors in James Arthur, *A stable trace formula II. Global
descent formulas*, Lemma 4.2, (4.6), pp. 54–57. It quantifies over number
fields, finite sets of places and pairs of Jordan slices. The conclusion
in the notation of the paper is

\[
 \Delta^G(\dot\delta'_S,\dot\gamma_S)
 =\left(\prod_{v\in S}\Theta(x,c_v)\right)
    \Delta^{G,c_S}(\dot\beta'_S,\dot\alpha_S).
\]

Each extended factor is `TestTransfer.entry`, the indicated coordinate
of the transfer row, with value zero for a missing image. The product
is `P.r.limit`, obtained by evaluating the local quotients at the identity.
`RegularFibres.tendsto_ratio` describes its limiting interpretation on
regular branches with nonzero translated product.

The ordinary germ transport must give the specified ordinary basis on
the slice, with trivial local rational component group. The unipotent
index belongs to the distinguished component and its adjoined ambient
index is admissible. The stable index upstairs evaluates as the stable
Jordan transport of the selected derived unipotent coordinate. The
coordinate used for transfer on the centralizer is its `DerivedChange`
image, and a present image under that transfer must lie in the
unipotent part. No orbital restriction is imposed on the unipotent
vectors.

The statement assumes `RegularData` from `TransferDescent`, including
ordinary test localization and germ descent, regular transfer on common
shrinking fibres, quotient and central covariance, the global torus
realization with boundedness and unramified values, and the specified
compatibility of descendant test representatives. It gives the implication
for each choice of these data. It does not state their existence for all
sufficiently large sets of places or the variation of the product with
the endoscopic parameter.
