# Local and global weighted covering identities

In *Stabilisation de la formule des traces tordue*, vol. 2,
VII.4.4 (6), p. 803, Mœglin–Waldspurger refer to the local comparison
of vol. 1, III.3.3, pp. 348–350, and suggest using the splitting
formulas. `CoveringSplittingStatement` gives the deduction by binary
splitting with the common relative measures of VII.4.4.

A `Block` specifies the finite representatives and the character
values on them. For representatives $U$, downstairs value $x$ and
upstairs values $f(u)$, the normalization of VII.4.4 (6) is
$$
 x=\operatorname{mean}_U(f)=|U|^{-1}\sum_{u\in U}\chi(u)f(u).
$$
The multiplier is the direct character value, with the cardinality
of the full representative set as denominator. The singleton instance
of III.3.3 uses the same convention for the local representatives.
The relation `Splits` records paired evaluations of a
downstairs integral and the family of upstairs integrals. The singleton
rule inserts the local weighted covering identity. Addition and scalar
multiplication allow finite linear combinations. For two disjoint
nonempty blocks the representative sets must correspond by a bijection
that factors the character. The two integral expansions use the same
`Geometric.geometricSplit`, hence the same real coefficients
$d_M^G(L,K)$. Both block factors can depend on the pair $(L,K)$.

The first assertion gives the weighted average formula for every such
paired expansion. The second applies it to `CoveringUnipotent.Expansion`
on a generating set of upstairs unipotent distributions at each proper
Levi. The character square and measure hypotheses are carried along,
giving the full predicate `Compatible`.

The paired expansions on generators, including the local comparison
at each place, are inputs. In particular III.3.3 is in the nonarchimedean
chapter. At archimedean places the corresponding singleton formula is
also required. No claim is made here that the actual orbital integrals
admit the stated decompositions.
