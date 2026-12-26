# A single test on actual data for the ordinary Lie comparison

`Langlands.Ngo.OrdinarySourceStatement` is an internal reduction of the comparison in Ngô, Theorem 1.11.1. It addresses a logical issue in applying an identity quantified over choices. If a character or another required choice were unavailable, the corresponding universal quantification could be vacuous.

For every `OrdinaryPair` $P$, `P.HasSourceTest` asks for a framed endoscopic lift and an ambient cocharacter chart at its transfer. It gives a fixed dual point $\xi$ with coordinates $\kappa$ in that chart, and a character $\chi$ whose values are those of the local evaluation cup with $\xi$. The predicates `P.IsParameter` and `P.HasCharacter` single out exactly these two elements. There is an identification of the two separable closures and a transported point $\xi'$ in the coordinates of the completed count. For every such identification the completed parameter predicate is equivalent to equality with $\xi'$.

For this $\chi$, `P.DiscTest` supplies a matching pair of centralizer Haar measures, a frame on the geometric disc and a complementary half of the roots. The corresponding resultant series $R$ is nonzero and its order in $\mathbb N\cup\{\infty\}$ is the image of `P.exponent`. Order zero is allowed. With these choices the original quantified `P.Comparison` is equivalent to the one equality

$$
O^\chi_{P.s}(dt)=\lvert P.k\rvert^{\operatorname{ord}R} SO_{P.t}(du).
$$

The assertion concerns the existence of the choices and the equivalence. Proving the displayed equality still requires the ordinary comparison argument.
