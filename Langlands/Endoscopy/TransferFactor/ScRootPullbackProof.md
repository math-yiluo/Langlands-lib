# Roots and coroots on the simply connected preimage

`Langlands.Endoscopy.TransferFactor.scRootPullback` proves
`ScRootPullbackStatement`. This is the comparison implicit in transferring
$a$-data to the simply connected cover in Langlands and Shelstad,
*On the definition of transfer factors* (1987), §3.2. The proof works with
the given integral root data, including their original index types.

Write $C\to D\to G$ for the simply connected cover and the derived inclusion.
Work over the separable closure $K$, where all tori split. The theorem
`simplyConnectedDerivedCoverSplitTorus` supplies compatible maximal split
tori $V\to U\to T_K$ in the three groups. In `preimage_factor`, the square
for $V\to T_K$ induces a morphism to $(T_{\mathrm{sc}})_K$ by preservation of
the pullback under base change. This is an isomorphism by maximality of $V$
since the preimage is a torus embedded as a closed subgroup of $C_K$.
The two pullback projections therefore give a map $g:(T_{\mathrm{sc}})_K\to U$
compatible with the covering and a factorization of the given torus map as
$g$ followed by $e:U\to T_K$.

Choose an actual root datum for $U$ in $D_K$. For the derived inclusion,
`derived_comparison` uses `derivedTorusCentralComplement` and
`IsRootDatumOf.derivedRootDatumHom` to identify the roots by restriction
along $e$ and push the matching coroots forward along $e$. For the cover,
`centralIsogenyRootDatumHom` gives the corresponding identities along $g$.
Composing the two index equivalences gives the required bijection. Associativity
of composition and the factorization above identify its character and
cocharacter maps with pullback and `Choice.corootMap` for the original torus.
