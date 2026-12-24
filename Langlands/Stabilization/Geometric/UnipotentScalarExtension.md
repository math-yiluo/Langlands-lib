# Detecting unipotence after extending the ground field

`UnipotentScalarExtensionStatement` compares the representation-theoretic
definition of `Component.Unipotent` with a single closed matrix embedding.
For a component $C$ over a characteristic zero field $F$ and $x\in C(F)$,
any such embedding $\rho$ detects unipotence by nilpotence of
$\rho(x)-1$. If $K/F$ is an extension of characteristic zero fields and
$C_K$ is identified with $D$ by a `ComponentLocalization`, the image of
$x$ in $D(K)$ is unipotent if and only if $x$ is.

This is an algebraic step in comparing rational elements and local
orbital classes in Arthur, *A stable trace formula I. General expansions*,
§1, pp. 16–19. The field comparison is derived from the polynomial
description of powers of a unipotent matrix. The closed embedding
criterion is the version for arbitrary field universes of the argument
in `Langlands.TraceFormula.GeometricKernel.PointJordan`. It accounts for
representations over $K$ that need not descend to $F$.
