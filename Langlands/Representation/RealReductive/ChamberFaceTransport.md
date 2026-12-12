# Holomorphic transport near a chamber face

The starting point of the path to a complex logarithmic coordinate has the complementary coordinates of the endpoint and the central and active coordinates of a fixed real point. Its distance from the fixed point controls whether the starting point lies in the ball of the initial holomorphic germ.

The segment preserves the active inequalities by convexity. Its complementary coordinates are fixed, so the regularity criterion in `ChamberFaceRegularDomain` applies along the segment. Pulling back the radial system to these paths and solving the resulting linear ordinary differential equations gives a holomorphic endpoint as a function of the complex coordinates.

For real endpoints in the open chamber the segment stays in the real open chamber. The given real solution satisfies the same path equation and has the same initial value by the real-germ hypothesis. Uniqueness of the path solution gives agreement at the endpoint.

This construction implements the active-coordinate continuation used in Casselman and Miličić, *Asymptotic Behavior of Matrix Coefficients of Admissible Representations*, proof of Lemma 6.1, pp. 896–897 (1982).
