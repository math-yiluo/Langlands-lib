# Quotient measures and rational representatives for ordinary Lie class sums

`CompactMassOn P S r` means that every element of the locus `S` is regular
and its stabilizer measure in the kernel `P` gives mass `r` to the largest
compact subgroup. These measures are those used in `LieKernel.Kernel.J`.
The standard measures on a model give that subgroup mass one.

`common_compactMassOn` works in characteristic zero. Suppose `S` and `T`
are nonempty and each pair from them has corresponding measures for an
ordinary diagram. Fix one pair. By `OrdinaryMeasuresCorrespond.compactMass`
its two stabilizers have the same positive compact mass. Vary one point at
a time. Uniqueness of the mass at the fixed point shows that the same mass
works for all of `S` and `T`. This argument needs correspondence across the
two entire loci. It does not assert that the image relation is stable.

## The direction of the scale factor

Consider a left action of a locally compact second countable Hausdorff group.
For points $a$ and $b=g^{-1}a$ with closed stabilizer at $b$, let $dt$ have
compact mass one at $a$ and $ds$ compact mass $r$ at $b$. Both are right
invariant Haar measures. Let $\nu$ and $\nu'$ be the compatible left quotient
measures for the same ambient left invariant measure. Then
`orbitalIntegral_compactMass` proves

$$
 O_a(f,\nu) = r\, O_b(f,\nu').
$$

Indeed `Weighted.StabilizerConjugation` transports $dt$ by the isomorphism
of stabilizers and $\nu$ by left translation on the quotients. The transported
measure $dt_m$ still gives compact mass one, so `HasCompactMass.eq_smul`
gives $ds=r\,dt_m$. By `IsCompatible.smul_eq_smul`, the transported
quotient measure is $r\nu'$. Transport preserves the integral of the orbit
test and scaling its measure gives the claimed formula.

## Comparison with a model

The model uses `Weighted.RationalLie.ofModel` with a finite family of
representatives, the integral Lie lattice and the ambient Haar measure
normalized on the integral points. `ambient_eq_groupHaar` identifies this
last measure with the one used by `P` under the mass-one assumption.
`nonempty_orbits_of_reps` reindexes the representatives by a finite ordinal.

`CompactMassOn.matchesClasses` assumes that the model representatives meet
each rational orbit in `S` exactly once and that their weights equal the
specified coefficient function on the corresponding orbits in `S`. For any
other transversal, `Weighted.FullLevi.repsEquiv` matches the indices.
Rational conjugation preserves the Lie discriminant, and the quotient
comparison above gives the same factor $r$ at every index. With the lattice
indicator as test function this proves `LieSumData.MatchesClasses` with
the factor $r$ multiplying `P.J`. The geometric identification of the
orbits and the computation of the coefficients are hypotheses here.
