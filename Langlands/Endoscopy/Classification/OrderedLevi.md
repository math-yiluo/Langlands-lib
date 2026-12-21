# Induction from an ordered endoscopic Levi

Hiraga, *On functoriality of Zelevinski involutions*, p. 1642, Lemma 6.1,
compares induction with transfer. Xu uses its twisted analogue after (A.2)
in Appendix A, p. 947. `OrderedInductionStatement` gives a conditional
criterion for this comparison by transposing normalized constant terms.

## Orbital integrals and tests

For a packet group $L$, use the conjugation action of $L^\circ$ on the
full space $L.X$, with the restriction of its specified Haar measure.
`LocalGroup.ConjugacyRow` is a `Tempered.OrbitRow` for this action. It
gives a finite weighted sum of integrals of $f(g^{-1}xg)$ with compatible
quotient measures. For `Cut.leviGroup` use $M$ with the given $dm$ and
identity component $M\cap L^\circ$.

`LocalGroup.OrderedOrbits` assigns to each supplied regular parameter
$\gamma$ a source orbital sum $F_\gamma$ and two orbital sums on the
ordered groups. Their distribution tensor product is $S_\gamma$. The
intended weights on the source include the transfer factors for the
chosen embedding, with the twists and measure conventions of the datum.
On the target the intended sums give stable orbital integrals. The data
type itself does not certify the parameters, coefficients or stability.
`Matches` means equality of $F_\gamma(f)$ and $S_\gamma(t)$ for every
parameter. `Stable` says a distribution takes equal values on tests having
identical $S_\gamma$ values.

`Transfers.OrderedCuts` uses the selected component of the packet key and
the representatives zero of the two factor keys. It packages three finite
families of cuts, `LeviSubdivision.Rows` with compatible rank functions,
orbital sums for the groups and orbital sums for each ambient parabolic
$p$ and Weyl label $z$. The endoscopic parabolic is a pair $j=(q,r)$
specified by `rows.target p z`. `left` and `right` apply `atKey` to the
ordered connected tests. `pair` is their tensor $t_+\otimes t_-$, and
`constants` is $(t_+)_q\otimes(t_-)_r$. All three constant term operations
are those of `LeviCharacter`.

## Descent criterion

`Realizes` identifies matching in the packet table on supported tests and
pairs with matching for the group orbital sums. `PreservesSupport` requires
that $f_p$ be supported on the appropriate component of $M_p$ for supported
$f$. The support condition distinguishes the two components for even
orthogonal groups only.

For each $p,z$ and Levi parameter $\gamma$, `Descent` requires a finitely
supported family $c$ of complex coefficients on group parameters satisfying
\[
 F^{p,z}_\gamma(f_p)=\sum_\delta c_\delta F_\delta(f),\qquad
 S^{p,z}_\gamma((t_+)_q\otimes(t_-)_r)=
 \sum_\delta c_\delta S_\delta(t_+\otimes t_-)
\]
for all supported $f$ and all ordered pairs, independently. This criterion
allows multiplicities and normalizing factors shared by the two formulas.

The statement assumes these three conditions. If $U$ transfers $T$ on
all matching supported Levi tests (`IsTransfer`), then for every supported
$f$ matching the pair one has
\[
 U(f_p)=T((t_+)_q\otimes(t_-)_r).
\]
Indeed the common coefficients yield matching at the Levi. This treats one
Weyl class at a time with no Aubert signs. Establishing the orbital formulas
for any given system remains a separate geometric problem.
