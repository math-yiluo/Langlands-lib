# Rigidified Picard presentations under a change of curve

This is a consequence of cartesian base change for the marked torsors in `RigidifiedRepresentation`. It is used when comparing the rigidification of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.5.6, on a pointed parameter chart with the group used in §4.9.3.

Let $a$ on $X$ and $a_0$ on $X_0$ be parameters with coefficient spaces $C$ and $C_0$. Suppose the square of curve families over the map $s\colon A\to A_0$ is cartesian, the parameters agree along this square after projection by $p\colon C\to C_0$, and $p$ lies over $q\colon X\to X_0$. Take an affine commutative group scheme $J_0$ over $C_0$. On $C$ use its pullback along $p$.

For any test $i\colon Q\to A$ take a mark on the corresponding family on $X$ and its projection along $q$ as mark for the family over $s\circ i$ on $X_0$. Given a rigidified representation for the first family on $Q$, `RigidifiedCurveChangeStatement` asserts the existence of a rigidified representation for the second whose commutative group scheme over $Q$ equals the given one. Both presentations classify isomorphism classes of framed torsors with multiplication by contracted product. The statement uses representability on the first family as a hypothesis.
