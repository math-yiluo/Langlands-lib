# Exchanged open cells on a compact parabolic quotient

This internal lemma for the component calculation in the setting of AGIKMS,
Appendix B, applies to a closed subgroup $Q$ of a locally compact
nonarchimedean group $H$ with $Q\backslash H$ compact. Suppose the
restriction to $H$ of the full representation is realized as the smooth
induction of $\sigma$ from $Q$. For an increasing sequence of subsets of
$Q\backslash H$ stable under right multiplication by $P_s$, running from
empty to full, `Support.flag` takes those vectors whose corresponding
sections vanish outside the given subset. Suppose the outside operator
preserves vanishing after precomposition with a given map $\theta$ on $H$.
Then the condition `Moves` on the support sets implies the corresponding
transport of subspaces, in particular stability when each set maps to itself.

Suppose a step is covered by two exchanged right-stable opens $Y,Z$ with
intersection equal to the preceding step. `pair_of_open` constructs the
pair of subrepresentations required by `Support.Pair`. The intersection
condition follows directly from vanishing outside the two opens. For the
sum, `split_section` takes a section $f$ supported in the union. Its support
in the quotient is closed, so the part outside $Z$ is compact. Cover that
part by compact clopen neighborhoods in $Y$ and take a finite subcover.
Cutting off on its union gives a smooth section supported in $Y$, and the
difference from $f$ is supported in $Z$.

`models_of_opens` supplies `Support.Models` using this construction on all
the paired steps. It assumes the sequence of sets, the description of the
paired steps by opens, the vanishing condition for the outside operator,
and identifications on the remaining fixed grades.
