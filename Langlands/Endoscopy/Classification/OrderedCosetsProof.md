# Extending the coset identities to ordered lifts

`PacketTable.Transfers.orderedCosets` proves
[`OrderedCosetsStatement`](OrderedCosets.md). Fix an ambient cut $p$ and
assume `CosetDescent` there. Given the simultaneous expansion
[`Jacquet.DeepLevel.DeepCosetsStatement`](../../Representation/Jacquet/DeepCosets.md),
the proof constructs a single family of lifts satisfying both
[`Orbital`](OrderedLifting.md) and [`CompactAverages`](OrderedDeep.md).
The geometric identities on individual cosets remain hypotheses.

## Passing from cosets to averages

For a level $T$ with compact Levi level, write $B_T(m)$ for `baseCoset`,
$F_{T,n}(m)$ for `liftedCoset` and $D_{T,n}$ for `deep`. By linearity of
extension by zero, `expand_cosets` gives
$$
  f=\sum_{m\in S}r_m B_T(m),\qquad
  D_{T,n}=\sum_{m\in S}r_m F_{T,n}(m) \quad (n\ge 0),
$$
with the same finite $S$ and coefficients $r_m$ throughout. Each $m\in S$
satisfies $f(m)\ne 0$, so the coset comparison applies to every summand.

In `transfer_one`, intersect the eventual comparisons over $S$. For all
sufficiently large $n$ and every ambient parameter $\delta$, the group
distribution on each $F_{T,n}(m)$ equals the corresponding linear
combination of Levi distributions on $B_T(m)$. Multiplying by $r_m$ and
summing gives the comparison on $D_{T,n}$ and $f$. In `transfer_two`,
expand both factors of a tensor and use bilinearity to make the same
argument over the two finite sets of representatives. The bound on $n$
may depend on the tests. It works simultaneously for every $\delta$
because each coset identity already has this uniformity.

## Choice of lifts and support

For a supported source test choose its level from `CosetDescent` and use
$D_{T,n}$ as its lift. Set the lift of any other source test to zero.
If $D_{T,n}(y)\ne 0$, some lifted coset in the expansion is nonzero at
$y$. By extension by zero and the normalized indicator in that coset,
`lifted_mem` gives $y=k b^n m$ with $k\in T.K$. Both $k$ and $b$ lie in
the designated identity subgroup. The Levi identity subgroup is its
preimage, so `deep_mem` gives $y\in G^\circ$ if and only if
$m\in M^\circ$. Since $f(m)\ne 0$, this preserves both possibilities
for the prescribed component in the even orthogonal case.

For each Weyl label $z$ and product test $q$, use
[`Distribution.TensorProductProof.exists_eq_sum_tensor`](../../HarmonicAnalysis/Distribution/TensorProductProof.md)
to choose $q=\sum_j f_j\otimes h_j$. Choose levels $T_j,U_j$ for each
pair at the fixed central elements $d_z,e_z$. These elements give a
central pair in the product by coordinatewise commutation. Define
$$
  L.\mathrm{target}(z,n,q)=\chi_z^n\sum_j
      D^+_{T_j,n}\otimes D^-_{U_j,n}.
$$
On both factors `PacketTable.acting` at label zero is the identity
subgroup. Thus extension by zero gives a connected test on each chosen
key. The map `Side.atKey rfl` transports along an equality of groups and
is therefore surjective. In `connected_factor` this supplies an original
connected test for each factor. Each tensor is consequently in the
range of `pair`, so the scaled sum belongs to `connectedProducts`.

## Common orbital coefficients

Set $L.\mathrm{coeff}(z,n,\delta)=\chi_z^n c_{z,n,\delta}$. The lemma
`row_apply` evaluates `Finsupp.linearCombination` of orbital distributions
as a finite weighted sum. On the source, summing these rows over $z$
incorporates exactly the factors $\chi_z^n$ in `CosetDescent`. On the
target, `transfer_two` first gives the row with coefficients
$c_{z,n,\delta}$ for each summand. Intersect the finitely many eventual
conditions over $j$ and sum to recover the row on $q$. By `scaled_row`,
scaling the target lift by $\chi_z^n$ gives the same coefficients as on
the source. This proves `Orbital`. The levels and tensor decompositions
chosen above are independent of $n$, so the equalities required by
`CompactAverages` hold at every depth.
