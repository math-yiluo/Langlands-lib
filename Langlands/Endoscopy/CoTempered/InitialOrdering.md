# The residual unitary induction in ordered models

`InitialOrderingStatement` is an auxiliary step in identifying the standard
module in AGIKMS, Lemma 7.2.2(2), printed pp. 122–124 and §7.3. In the
reconstruction of one cuspidal line the positive interval, if present,
belongs among the general linear segments. The remaining exponent-zero
factors can be included in a single admissible unitarizable induction on
the classical factor. This statement handles the passage from that
representation to its individual constituents.

`InitialOrdering.Stages` fixes the insertion `InitialLanglands.Insert`
and a standard parabolic for the opposite multisegment, with segments in
nondecreasing midpoint order. Let $Y$ be an admissible unitarizable smooth
representation of finite length on its classical factor. The given
coefficient vector $J$ must equal the Jordan–Hölder multiplicities of $Y$
on the labels of this group. Assume a single embedding of the packed
representation $P$ into the normalized induction with residual factor $Y$.

The conclusion is `InitialPacking.Ordered`. There is a finite family of
maps from $P$ into the ordered inductions with irreducible residual factors
in the support of $J$. Their common kernel is zero. The statement allows
repetitions and makes no multiplicity-one assumption. It does not derive
the initial embedding, the order of the segments, or unitarizability of
$Y$.
