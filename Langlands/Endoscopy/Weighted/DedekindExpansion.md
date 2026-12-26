# Expansion at a finite closed point

Let $A$ be a Dedekind domain of prime characteristic, $Q$ a nonzero maximal ideal with finite residue field $l=A/Q$, and $t\in A$ a uniformizer in $A_Q$. Then `DedekindExpansion.nonempty` gives an injective ring map
$$
A\longrightarrow l[[X]]
$$
carrying $t$ to $X$ and with constant term equal to reduction modulo $Q$. The structure `DedekindExpansion` records this data. This is the local algebra used to expand regular functions in the affine charts of a curve, including at points of higher degree.

First complete the discrete valuation ring $B=A_Q$ at its maximal ideal. The completion is again a discrete valuation ring. Its maximal ideal is extended from $B$, so the image of $t$ still generates it. The completion map is injective by separatedness and induces a residue field isomorphism. The perfect residue field theorem `Langlands.CommutativeAlgebra.perfectDisc` identifies the completion with a power series ring, with the specified parameter. Reduction of the image of any series is its constant coefficient since the difference from its constant term is divisible by $X$. Compose the inverse isomorphism with the completion map and transport coefficients back along the residue field isomorphism. Finally precompose with localization and identify the residue field of $B$ with $A/Q$.
