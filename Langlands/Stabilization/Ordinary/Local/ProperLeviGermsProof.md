# Proof of the comparison on proper Levi subgroups

`Germs.uniformGermAnnihilation` maps $N$ into the dual of $U$ by evaluation.
Take a finite basis of the range, choose a preimage of each basis element,
and intersect the eventual vanishing conditions for these finitely many
tests. On this intersection, evaluation at $d_i$ is zero on the basis of
the range and hence on the entire range. In particular it is zero at the
image of every test in $N$.

`Germs.properLeviGermComparison` uses well-founded induction on the given
rank. At a fixed index, take the finite intersection of the eventual
equalities from the lower indices. For each fixed test use the given
expansion identity there. Every lower summand agrees by the induction
conclusion and the hypothesis on lower evaluations. Cancel the equal sums
and apply uniform annihilation on the full test quotient to the difference
of the two top germs. Equality on all tests is equality of distributions.

`Germs.properLeviStableGermSupport` uses the given vanishing on $N$ to remove
the lower sum for each test. Uniform annihilation puts the remaining top
germ in $N^\perp$. By the span hypothesis it is a linear combination of
allowed basis vectors. For any excluded label the kernel of its coordinate
map contains every allowed vector and thus their span. This gives all the
coordinate equalities on the same neighbourhood. `properLeviGerms` packages
the three deductions.
