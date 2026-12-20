# Recovering the match on the refined Levi

At the start of §3.4, p. 69 of AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, the hypothesis on the outer
Levi is $w(\pi_\psi\circ\theta)\simeq\pi_\psi$. The text then uses
$w\theta(M_1)w^{-1}=M_1$ and $w(\tau_1\circ\theta)\simeq\tau_1$. This
statement isolates that implication for the real standard modules of the
rows from §3.3, pp. 67–69.

`HasTwistedLeviMatch` requires a permutation $\sigma$ from the reversed
block shape to the original one, together with an equivalence of the
external tensor representations of the Levi. The source factors are the
permuted pinned twist of the target factors. No individual block maps
are specified. The permutation has the direction of §1.9, p. 28.

For a positive total rank let $\delta$ be a family of irreducible
admissible tempered blocks in the ordered rows of `Strings`. The family
$J$ exhibiting the match consists of irreducible unitarizable quotients
of the row standard modules at their prescribed real weights.
`RecoverRowMatchStatement` deduces `Strings.Matches`, including

$$
  \operatorname{width}_{(\sigma^{-1}i)^{\rm rev}}(-a)
    = \operatorname{width}_i(a)
$$

for every outer block $i$ and every doubled weight $a$. In any realization
of these quotients and the corresponding `IsMatchedRows` data, block
equivalences exist both on the outer quotients and on the individual
tempered factors at each weight. The statement leaves their normalization
open.

The relevant uniqueness principle is `glRegularLanglandsDataUniqueness`.
The exponents in each row are strictly decreasing because equal weights
have already been grouped. On the pinned side the exponents are negated
and reversed, so that row is also strictly decreasing. The block ranks
recovered at equal exponents give the widths on the support. Absent
weights have width zero. The individual isomorphisms of tempered factors
are the other part of ordered Langlands data uniqueness. This explains
the reduction behind the statement. This file does not prove it.
