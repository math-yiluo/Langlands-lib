# Centralizer quotients on the global height domain

For the products in Arthur, *A stable trace formula III*, §3,
pp. 39–41, one needs to compare local orbital integrals with the
integral on the central height domain. `OrbitalLift.orbitProduct`
gives the topological identification of the spaces of conjugators
for a lift $x$ on that domain. It applies to any lift, with no
regularity condition on $x$. This identification is independent of
the normalization of orbital measures.

First let $D$ be a closed subgroup of a second countable locally
compact Hausdorff group $H$ such that every $g\in H$ has $gz\in D$
for some $z\in Z(H)$. Write $H_x$ for the centralizer of $x\in D$.
`OrbitalLift.centralQuotient` is the homeomorphism
$$
  D_x\backslash D \longrightarrow H_x\backslash H,
  \qquad D_x g\longmapsto H_x g .
$$
The inclusion on the quotients is continuous and injective since
$D_x=H_x\cap D$. Multiplication $D\times Z(H)\to H$ is a continuous
surjective homomorphism. The factors are closed in a second countable
locally compact group, hence sigma compact. The open mapping theorem
makes multiplication open. Its composition with the quotient map
for $H_x$ discards the central factor. Applying that composition to
the inverse image of an open set of $D_x\backslash D$ gives precisely
the image of the open set in $H_x\backslash H$. This proves openness,
and the same factorization gives surjectivity.

For a global component tuple $j$, take $H$ to be `M.ComponentPoints V j`
and $D$ to be `W.domain V j`. The local groups have the affine rational
point topologies. Their second countability follows by finite type and the
countable bases on the completions. Their finite product is locally compact
and Hausdorff. Closedness follows from `isClosed_componentDomain` and
surjectivity of localization on component indices. With all infinite places
in $V$, `GlobalCentralTorus.heightCorrection` gives the central correction.
Composing with `piCentralizerQuotientHomeomorph` yields the asserted
homeomorphism with the product of the local left quotients.
`orbitProduct_mk` sends a conjugator to its tuple of local classes.
