# Restricting the dual point to the simply connected centralizer

Use the torus maps of [DiagramCenters](DiagramCenters.md). The map on
cocharacters from the simply connected centralizer to the ambient group
is $f=g\circ e$. For the original dual point $s$,
`DiagramTorusMaps.dualPoint` is the multiplicatively written restriction
$\kappa=s\circ f$. Here $\kappa$ denotes a dual torus point, distinct from
the scalar in the absolute comparison. `dualPoint_apply` evaluates it
through the two constituent maps.

## Galois invariance

Assume $g$ sends centralizer coroots into the ambient coroot lattice.
`norm_coroot_mem` proves this membership for any natural multiple of a
twist orbit sum of coroots, by identifying each summand with a coroot.
`image_mem` extends the membership hypothesis to the image of $f$, using
the description of the range of $e$ and induction on the integral span.

The relation following (6) in Waldspurger, *L’endoscopie tordue n’est
pas si tordue, intégrales orbitales*, manuscript §3.5, p. 32, has the form

$$s(y)=\alpha_\sigma(y)t_\sigma(y)t_\sigma(\theta y)^{-1}s(\ell_\sigma y)$$

in coordinates incorporating the Weyl action. Here the central term
$\alpha_\sigma$ kills the coroot lattice and $\ell_\sigma f=f a_\sigma$
for the action $a$ on the simply connected cocharacters. On $f(x)$ the
central term is one and the two torus terms cancel by twist fixedness.
This proves `dualPoint_fixed`. `dualPoint_weyl` gives `FixesDualPoint`
when $a_{\sigma^{-1}}$ is the contravariant map of a Weyl element.

## Detecting nontrivial inertia

`MatchesRoot` records agreement of a root and its coroot via the
identification $h$ from the barred endoscopic torus. Suppose every dual
root trivial at $\kappa$ has such a match. The coreflection formula
intertwines the corresponding reflections. `dualRootWeyl_transport`
extends the intertwining to the generated subgroup by induction on its
closure, reversing the order on products for the contravariant action.

Suppose a Weyl element on the simply connected side acts via $h$ as a
barred Weyl element times a based automorphism $b$. If the first element
belongs to `dualRootWeyl`, faithfulness on cocharacters makes $b$ itself
a Weyl element. The only based Weyl element is the identity. This proves
`notMem_dualRootWeyl` for $b\ne 1$. `inertia_obstruction` obtains the
intertwining from `DiagramTransport.endoscopic`, compatibility of the
lift with $f$, and injectivity of $f$.
