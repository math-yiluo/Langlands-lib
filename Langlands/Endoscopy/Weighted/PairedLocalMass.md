# Positive subgroup normalization in a paired stable integral

Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
Remark 17.7 and Theorem 17.9, pp. 173–174 (`halleck-dube-2611-26750-v1`,
SHA-256 `c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`),
requires matching Haar measures on the two regular centralizers, with
hyperspecial mass one on the ambient groups. The following normalization
is derived from that convention and [the comparison of reduction
measures](PairedReductionHaarProof.md).

## The common mass

Write $p$ for the residue characteristic. The positive subgroup of a
torus consists of the points $x$ such that $x^{p^n}$ tends to $1$.
`paired_positive_mass` proves that the positive subgroups on the two sides
have a common mass $a$ with $0<a<\infty$ under any `PairedHaar` measures
at a good lattice prime.

Indeed the field morphism in `PairedHaar` realizes $n\psi^*$ on characters
for an integer $n$ prime to $p$. In `compatibleTori_of_multiple`,
Galois naturality of pullback gives the equivariance of this multiple on
integral characters. Cancel $n$ over $\mathbf Q$ and extend by linearity
to the rational character space. This proves `CompatibleTori` directly,
including when $p=2$. Now `pairedReductionHaar` gives equality of reduction
masses and expresses the matching measures as the same positive multiple
of the two reduction measures. Their common positive subgroup mass is the
product of that multiple and the reduction mass.

## Ordinary and stable values

At each rational class $c$, `LieSumData.positiveSet` imposes the same
limit condition inside the actual stabilizer. `positiveSet_eq` transports
it by a topological group isomorphism in both directions using continuity
and preservation of powers. For measures induced from a torus,
`InducedByTorus.positive_mass` computes the mass of this set by pushing
the measure back along the inverse isomorphism. This works for every
choice of the isomorphisms in `StableLieFamily.Uses`.

`LieSumData.positiveValue` multiplies each quotient integral by the mass
of its stabilizer's positive set before summing. Under the torus hypotheses
this gives the normalization with positive subgroup mass one, since a
scalar on the stabilizer measure contributes its reciprocal to the quotient
measure. When the common mass is $a$, `positiveValue_eq` factors $a$ out
of the class sum. `StableLieFamily.positiveRow` applies this construction
in every row of the trivial induction. `positiveStable` applies stable
subtraction and evaluates at the full root system. The homogeneity lemma
`StableTower.stable_scale` then gives

$$ S_{1,+}=aS_1,\qquad S_{2,+}=aS_2. $$

In equal characteristic `paired_residue_char` identifies the residue
prime with the field characteristic, and `padicComparison` gives the good
lattice prime from the $\mathbf Z_p$ comparison. `PairedAt.positive_iff`
cancels the common nonzero $a$ to prove

$$ S_{1,+}=c S_{2,+}\quad\Longleftrightarrow\quad S_1=c S_2 $$

with the same fixed-coroot coefficient $c$ as in
[the local identity](PairedLocal.md). Neither side of this equivalence
requires an equality of the two maximal compact masses. The comparison
of the normalized stable values remains a separate assertion.
