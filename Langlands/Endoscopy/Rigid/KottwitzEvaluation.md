# Detecting Newton parameters on the pro-torus

`cocharacterEvalHom_injective` detects cocharacters of a torus over a
separable closure in characteristic zero. The torus splits there, and
the pure tensor evaluation lemma in `TorusCocharacterTower` applies to
the unit \(2\), which has infinite order. Evaluation is additive in the
cocharacter, sends natural multiples to powers of the argument, and is
equivariant for the simultaneous Galois action.

`dPoints_surjective` proves surjectivity of the projection to an arbitrary
level \(N\). For a prescribed unit \(u\), extend the homomorphism
\(n\mapsto u^n\) from \(\mathbb Z\) to \(\mathbb Q\) by Baer's criterion.
The units are divisible because every nonzero natural power has roots
in the separably closed field of characteristic zero. Evaluate this
extension at \([\Gamma:N]/[\Gamma:M]\) for each level \(M\). Index
multiplicativity gives compatibility with transition powers, and the
value at \(N\) is \(u\).

Together these results give `dPoints_eval_ext`, uniqueness of the
cocharacter defining a restriction to the pro-torus at a fixed level.
