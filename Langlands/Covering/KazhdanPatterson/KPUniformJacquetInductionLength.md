# Length of a uniform Jacquet module of covered induction

Module `Langlands.Covering.KazhdanPatterson.KPUniformJacquetInductionLength`.

Let \(I\subseteq J\subseteq K\) be sets of simple roots for standard
covered Levis. `KPWholeTargetRepresentatives I J K` consists of the
minimal permutations for induction from \(J\) and Jacquet restriction to
\(I\) inside \(K\) whose inverses take each \(I\)-block into one \(J\)-block.

Suppose all \(I\)-blocks have the same size, \(\tau\) is a subquotient of
induction of a cuspidal representation from \(I\) to \(J\), and its
normalized Jacquet module \(r_I^J\tau\) is irreducible.
`kpLeviJacquet_induction_uniform_length` proves that the length of
\(r_I^K(i_J^K\tau)\) equals the cardinality of
`KPWholeTargetRepresentatives I J K`.

The proof uses the geometric lemma filtration. A nonzero source Jacquet
term with root set \(I_w\) requires \(I\subseteq I_w\) by uniform
cuspidal detection. The associated target root set \(J_w\) is contained in
\(I\). Equality of the lengths of the two associated block shapes forces
\(J_w=I\), since a proper inclusion of root sets strictly increases the
number of blocks in the smaller root set. Conjugation then gives the
whole-block condition. Conversely, that condition forces \(J_w=I\) by
the description of the geometric intersection and \(I_w=I\) by
uniformity. Each of these grades has length one by conjugation and
irreducibility of \(r_I^J\tau\). The other grades vanish by exactness of
induction.

For \(K\) the full group, `card_kpWholeTargetRepresentatives_two_blocks`
identifies the count for \(a+b\) uniform blocks of size \(d\) and source
block sizes \(ad,bd\) with \(\binom{a+b}{a}\). The equivalence assigns to a
permutation the subset of uniform target blocks coming from the first source
block.

The numerical calculation uses the geometric lemma of Kaplan, Lapid and
Zou, §5.5, Proposition 5.7, and the cuspidal support argument of §5.4.
Lapid and Mínguez use the corresponding Jacquet comparison for two
segment products in Appendix A, Lemma A.9.
[Kaplan, Lapid and Zou](https://doi.org/10.1090/ert/659)
