# Finite length detected by a character expansion

Let $G$ be a locally compact totally disconnected Hausdorff group with a
fixed Haar measure. For an admissible smooth complex representation $A$,
`Character.FiniteExpansion` means that its distribution character is a
finite sum of characters of irreducible admissible representations $X_i$.
The empty sum and repeated terms are allowed. No relation of $X_i$ to
$A$ is assumed. The theorem `finiteExpansion_iff` identifies this condition
with finite length over the group algebra. In particular,
`finiteLength_of_distribution_eq` transfers finite length across equality
of distribution characters between admissible representations.

This criterion is derived for use in the comparison of the two orders of
induction in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3,
§6.4, proof of Lemma 6.4.3(1), pp. 111–113. It permits one to check
finite length on just one of the two representations in such a comparison.

## Proof

The forward implication starts with `subquotient_of_distribution_sum`.
Suppose an irreducible subquotient $D$ of $A$ is inequivalent to every
$X_i$. Choose a nonzero vector of $D$ and a compact open subgroup $J$
fixing it. For every $i$ there is an element of the Hecke corner at $J$
fixing this vector and killing $X_i^J$. Indeed, if $X_i^J$ vanishes,
take the unit. Otherwise the two nonzero fixed spaces are simple corner
modules. An isomorphism would match annihilators of nonzero vectors and
hence give an equivalence of $G$-representations by
`Hecke.nonempty_equiv_of_cornerAction_eq_zero_iff`. Thus Jacobson density
separates the chosen vector from a basis of $X_i^J$.

Multiply these elements in any chosen order to get $a$. Every positive
power of $a$ still kills the fixed spaces of the summands. By the character
identity and `CharacterSeparation.distribution_corner`, every positive
power of the action on $A^J$ has trace zero. This action is nilpotent by
`RealReductive.isNilpotent_of_complex_power_traces`. The same power kills
$D^J$ by intertwining, injectivity on the subrepresentation and
surjectivity on fixed vectors for the quotient. This contradicts the
choice of the fixed vector. Hence $D$ is equivalent to some $X_i$.

Choose one compact open subgroup fixing a nonzero vector in each $X_i$.
It detects every irreducible subquotient of $A$, so admissibility and
`compactOpenDetectionConsequences` imply finite length. The reverse
implication uses the sum over irreducible subquotients proved in
[CompositionFactorCharacter](CompositionFactorCharacter.md).
