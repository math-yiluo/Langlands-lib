# Transfer and induction of logarithmic coefficients

`EndoscopicInductionStatement` gives the tensor calculation for the lemma
and variant of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.3.12, p. 300. With $P'$ induction from $R'$ to $M'$,
$P_L$ the induced map of ordinary quotients and $R_L$ restriction of germs,
the identity in the upper ambient germ space tensored with the ordinary
quotient is

$$
 \rho^{G,\mathcal E}_J(M',P'\delta)=\sum_L d_R^G(M,L)
   \sum_{rJ'=J}(R_L\otimes P_L)\rho^{L,\mathcal E}_{J'}(R',\delta).
$$

Here $r$ restricts characters. The lattice sums use integral numerators
for a common denominator $N>0$, allowing the system of scaled roots of
the variant. The denominator one includes the ordinary roots.

## Reading of the printed formula

Page 300 prints $d_M^G(M,L)$. The proof refers to II.1.14(i), which uses
$d_R^G(M,L)$ on p. 234 and obtains it by summing over lifts on pp. 236–238.
The ordinary specialization II.3.10 also uses the lower space for $R$.
We use that lower space throughout. Indeed the summation requires the
spaces for $M$ and $L$ modulo $G$ to be complementary in the space for
$R$ modulo $G$. Taking the latter space to be that for $M$ would force
the summand for $L$ modulo $G$ to be zero. The stable input here is in
the domain of the coefficient defined in II.3.8, pp. 293–294, as in
II.1.14(i). Page 300 writes a geometric input without the stable superscript.
No extension to arbitrary unstable inputs is asserted.

## Inputs to the calculation

`EndoscopicRow.source` sums the stable tensors indexed by the classes
above the specified lattice before transfer. `push` applies the split
isogeny pullback and the map of quotients induced by transfer.
`EndoscopicDiagram` matches the split spaces, root sets, center indices
and elliptic parameters. Only elliptic upper terms are indexed. A
nonelliptic lower projection is recorded by `none` and contributes zero.
The diagram requires the lift and center comparisons of `DescentDiagram`
for the retained parameters. It also specifies the constant terms and
their transfer square modulo tests annihilated by the stable fibre, with
the inclusions of kernels needed on induction quotients.

`TransferredInductionStatement` assumes the individual $e$-weighted
stable induction identities in the primed spaces, summed over classes above
$J$. In these coordinates restriction is conjugated by the two split
isogenies. Their compatibility with the chosen class identifications in
these identities and the construction of the descent diagram are inputs
to be supplied in a triplet realization. The conclusion transfers the
coefficients and combines the weights. For the quasi-split inner identity
convention of II.3.8 the second conjunct uses `OrbitRows` and ordinary
induction directly.
