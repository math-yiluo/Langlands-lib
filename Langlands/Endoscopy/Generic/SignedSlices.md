# Regular slices at the signed shift

`SignedSlicesStatement` is a derived specialization of the positive rescaling
part of `PrincipalSlicesStatement` to the fixed group of the signed twist and
its skew Lie algebra. The group and algebra are given by topological embeddings
with prescribed images, and the action is matrix conjugation. The ambient Haar
measure on the fixed group is also right invariant. The germ has the quotient
orbital descriptions, ranks and separation of `SignedGermData`. We assume that
the regular supports together cover every point of nilpotence index $n+1$.

There is a compact clopen neighborhood $W$ of the opposite unit shift $z$.
For any compact clopen $U$ containing $z$ inside $W$, its indicator has nonzero
integral at the distinguished regular label and zero integral at all other
regular and lower labels. The same patch can be used for any orbit row whose
terms have nonzero weights, represent distinct fixed-group orbits and cover
all skew representatives of their ambient matrix conjugacy classes.

Suppose that for a unit $s$ of the base field, a unit phase $\delta$ and a
chosen term, the weighted slice times the regular dilation factor eventually
equals $\delta$ times the distinguished orbital integral. Suppose also that
every other term's orbit after square dilation eventually misses $U$. Then
the row satisfies `RegularSlices` for positive multiples of the regular
distributions and a family of unit phases. The multiple at the distinguished
label is one and its phase is $\delta$.

The reduction uses the local section at the shift, the orbit-closure support
formula and the fact that the full commutator rank forces a full nilpotent
string. Similitudes move the shift to any such string and induce permutations
on the two orbit families, as required for transporting the patch. The result
leaves the initial weighted slice identity, exclusion of the other row terms
and both coverage conditions as hypotheses.
