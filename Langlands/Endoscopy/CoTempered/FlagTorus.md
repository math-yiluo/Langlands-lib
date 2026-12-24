# Parabolics with one fixed Levi for the six orders

This is an internal geometric construction for the changes of flags in AGIKMS, Theorem 6.5.1. It realizes the integral orders in `FlagRanks` by actual parabolic subgroups over a field.

Fix a connected reductive group $G$, a Levi embedding $j:M\to G$ and a split component $a:A\to M$ such that $j$ represents the full centralizer of the image of $A$. The latter condition follows from one parabolic having this Levi, by `FlagTorus.central_of_levi`. Assume a faithful matrix representation diagonal on $A$, with cocharacters scaling the blocks. Their pairings with the matrix weights must be the signed label coefficients, and equal labels must give equal matrix weights.

For an order $s$ with data `R : FlagRanks labels s`, take the sum of the block cocharacters with integer coefficients `R.values`. Its pairing with the weight at $i$ is $-s_i$ by linearity. Every relative root is a difference of matrix weights by faithfulness. If the difference pairs to zero, the two ranks agree. The separation property of `FlagRanks` forces equal labels, then equal matrix weights. That contradicts nonvanishing of a root.

The resulting generic cocharacter has the same centralizer as the split torus on all test schemes. `FlagTorus.model` therefore uses `fixedLeviParabolicModel` to construct the parabolic and a rational Levi inclusion whose composite into $G$ is exactly $j$. `common` compares these composites for any two orders. `realizes`, `order` and `diagonal` recover the displayed cocharacter and its matrix description. `presentation` applies the existence theorem for parabolic root presentations.

For a target flag and a lift, `pullbackPresentation` also constructs a presentation after conjugating the target by the inverse representative and reparametrizing its Levi by the given isomorphism. This uses the split component specified in the source Levi. Compatibility of the two ambient Levi maps and the identification of the lifted flag with a chosen order remain separate geometric checks.
