# Surjectivity from a reductive group to its cocenter

`cocenter_surjective` concerns a connected reductive group $G$ with simply
connected derived subgroup $D$ and a commutative group scheme $S$. Assume
$f:G\to S$ is the fppf quotient by $D$ and is surjective on $K$-points,
$z:Z\to G$ is central, and $f\circ z$ is a monomorphism of schemes. For a
local invariant and a canonical extension $u\to W$ the map
$$
 H^1(u\to W,Z\to G)\longrightarrow H^1(u\to W,Z\to S)
$$
is surjective. This is the rigid cohomology application of the central
cochain correction in `CocenterCorrection`.

Take an $S$-valued representative $x$. Its algebraic restriction to $u$
factors through a finite level. Surjectivity of the level projection implies
that the entire level homomorphism lands in the image of $Z(K)$. Invert the
injection on that image, then compose with $z$ to obtain an algebraic lift
$\phi$ to $G(K)$. Injectivity also gives Galois equivariance.

Choose a continuous section $s$ of $W$ with factor set $\xi$. Lift each
$x(s_\sigma)$ to a central element $b_\sigma$ by choosing a preimage in
$G(K)$ and discarding its derived factor. This choice depends only on
$x(s_\sigma)$, so the cochain is locally constant. The cocycle law for $x$
gives $f(\delta b)=f(\phi(\xi))$. The factor set identity and equivariance
show that $\phi(\xi)$ is a central two-cocycle. Correct $b$ to a cochain
$\zeta$ of precisely that defect without changing its projection. The
section decomposition then gives the rigid cocycle
$w=\iota(e)s_\sigma\mapsto\phi(e)\zeta_\sigma$. Applying $f$ recovers
$x$ pointwise.
