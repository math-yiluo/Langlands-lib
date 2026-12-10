# Haar measure in parabolic coordinates on the zero group

Let \(G_0={}^{0}G\) be the zero group of a linear real reductive group, let
\(P=MAN\) be a parabolic subgroup, and set \(L_0=MA\cap G_0\) and
\(Q=MAN\cap G_0\). For left Haar measures \(\mu_L\) on \(L_0\) and \(\mu_N\)
on \(N\), `ParabolicPair.inducingSliceHaar` is the pushforward of
\(\mu_L\otimes\mu_N\) under the multiplication homeomorphism
\((z,n)\mapsto zn\) of `ParabolicInducingSlice`.

`ParabolicPair.isHaarMeasure_inducingSliceHaar` proves that this is a left
Haar measure on \(Q\). In the product coordinates, left multiplication by
\(z_0n_0\) sends \((z,n)\) to \((z_0z,(z^{-1}n_0z)n)\). The Levi normalizes
\(N\) by `centralizerRealReductive`, so the second component acts on each
nilradical fibre by a left translation. Fubini's theorem in the form
`MeasurePreserving.skew_product` gives left invariance. The homeomorphism
preserves finiteness on compact sets and positivity on nonempty open sets.

Write \(dk\) for probability Haar measure on the maximal compact subgroup
\(K\), and let \(\mu\) be left Haar measure on \(G_0\).
`ParabolicPair.exists_pos_eq_smul_map_inducingSliceCompactMul` gives a
constant \(c>0\) such that
\[
  \mu=c\,[(z,n,k)\mapsto znk]_* (\mu_L\otimes\mu_N\otimes dk).
\]
The proof inverts \(G_0=KQ\) to obtain \(G_0=QK\) and applies the compact
factorization theorem in `CompactFactorizationHaar`. The isomorphism
`RealReductiveGroup.maximalCompactZeroGroupEquiv` transports \(dk\) to the
copy of \(K\) inside \(G_0\). If the group is of inner type,
`RealReductiveGroup.isInvInvariant_zeroGroup_haar` gives the same formula
with the map \((z,n,k)\mapsto k^{-1}n^{-1}z^{-1}\) and the same \(c\).
