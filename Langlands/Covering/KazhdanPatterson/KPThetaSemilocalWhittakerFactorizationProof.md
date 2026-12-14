# Semilocal Whittaker factorization for the exceptional representation

`kpThetaSemilocalWhittakerFactorization` proves
`KPThetaSemilocalWhittakerFactorizationStatement`. The factorization is the
one used by Kazhdan and Patterson in *Metaplectic forms*, §II.2, p. 126.
For an argument $e$ trivial at the places of $S$, the Whittaker coefficient
on a simple tensor $y \otimes m$ has the form $L(y)c'(e,m)$. The same form
$L$ works for every such $e$ and every multiplicity vector $m$.

The proof applies `kpThetaSemilocalWhittakerOfKFinite`. On sections finite
under the archimedean compact subgroup, `kpThetaFiniteComponentKFinite`
gives isotypy at each finite place and `kpThetaSemilocalWhittakerRankOneKFinite`
gives the common form on the tensor product at $S$. The third ingredient,
`kpThetaResidueContinuity`, gives continuity of the residues of all smooth
sections. This allows the transfer theorem to recover proportionality to
$L$ from the Whittaker coefficients of compact averages. It also transfers
isotypy to the smooth residue span via `kpThetaFiniteComponent_of_kFinite`.

Finally, `kpThetaSemilocalWhittakerFromComponents` takes the joint
intertwiners as the multiplicity space. Evaluation gives the equivariant
tensor realization. The local transformation law for the coefficient gives
the Whittaker law for $L$ by cancelling any nonzero scalar factor. If all
coefficients vanish, the zero form and zero scalar factors suffice.
