# Detecting tempered constituents with a contracting central point

`contractingReduction` proves the implication [ContractingReduction](ContractingCharts.md). The existence of the two charts and the inverse pair of central points is a hypothesis. The argument works with every ordinary irreducible subquotient, even if the original twisted pair has reducible underlying representation.

## Selecting a weight that survives the quotient

Let $B$ be an admissible irreducible subquotient of the ordinary normalized Jacquet module $J$. Choose a smooth $C$ injecting into $J$ and mapping onto $B$. By the analytic criterion `normalizedExponentAnalyticTempered` the original tempered pair satisfies the normalized exponent condition. Hence $J$ and then $C$ are admissible.

Schur's lemma gives a central character on $B$. Restrict this character to the split component and call it $\chi$. The generalized weight spaces span $C$ by admissibility. Every space of weight different from $\chi$ maps to zero in $B$, since a scalar action has no such generalized weights. Thus some vector of weight $\chi$ has nonzero image. This argument in `Contraction.select` uses the weight selection idea of [TemperedSubquotientScalarProof](../../../Representation/Exponents/TemperedSubquotientScalarProof.md) on the Levi's own points.

The image of the entire selected weight space in $J$ lies in the corresponding normalized Jacquet weight space. Indeed the literal Levi image acts via the Levi point equivalence, so the injection intertwines the two actions of the split component. The image of the selected vector is nonzero. Thus $\chi$ is a normalized exponent.

## The cone bound and the equality case

Take a compatible root presentation supplied by normalized temperedness. The real part $y$ of $\chi$ lies in the nonnegative cone. The contracting cocharacter $c$ evaluates positively on each restricted root, so $e=\langle y,c\rangle\ge 0$, with equality only when $y=0$, by [ContractingCocharacterUnitaryExponent](../../../Representation/Exponents/ContractingCocharacterUnitaryExponent.md). The value of $\chi$ at $c(x)$ for an element of valuation one has norm $q^{-e}$, where $q$ is the residue cardinality. This gives strict contraction unless the real part vanishes.

When $y=0$, the selected weight space of $C$ injects into the unitary part of $J$. It also maps onto $B$, since the image is nonzero and $B$ is irreducible. `unitaryJacquetPartTempered` gives normalized temperedness of the unitary part, which passes through the injection and the surjection to $B$.

Apply this argument to both charts. The first gives the tempered or strictly contracting alternative. On the second, the inverse central point acts by a nonzero scalar of norm at most one, so the original central point acts by its reciprocal of norm at least one.
