# Twisted fixed centres and common elliptic descent

`twistedEllipticDescent` proves `TwistedEllipticDescentStatement` for a supplied
hyperspecial model and adapted cover diagrams. The model gives the corrected
pinned action of Waldspurger, *À propos du lemme fondamental pondéré tordu*,
Lemmas 1.8 and 1.12 (pp. 112–113, 119). The dual action follows §2.1, p. 120.
The two fixed centres occur in the quotient of lift parameters in §6.3,
pp. 160–164 (`waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`).

## Detecting the twist on cocharacters

For an unramified pinning, `oneParameter` composes a cocharacter with the
inclusion of the pinned maximal torus over the separable closure. This
inclusion is a closed immersion, hence a monomorphism over the base.
The forgetful functor from group objects reflects monomorphisms, so we can
cancel the inclusion in an equality of group scheme morphisms. Applying
`Additive.ofMul` restores the original cocharacters and proves
`UnramifiedPinning.oneParameter_injective`. The equation `p.ambient` identifies
the character map of the ambient placement with the identity. Composing
these injections proves `cocharG_injective`.

Write $A$ for `diagramTwist` on the original cocharacter lattice. In
`Hyperspecial.mem_twistFixed_iff`, the equations `H.levi` and `H.twist`
turn the hypothesis on the pair $y,z$ in `H.Invariant` into
$\mathrm{cocharG}(Ay)=\mathrm{cocharG}(z)$. By injectivity this is exactly
$Ay=z$. Thus the test on a dual torus point $t$ is $t(y)=t(Ay)$ for every
$y$. By `dualAction_apply` the dual twist sends $t$ to $t\circ A^{-1}$.
Evaluating fixedness at $Ay$ gives the test. Conversely, applying the test
to $A^{-1}y$ gives fixedness by extensionality.

## The two centres

`H.model.charZero` supplies the characteristic-zero instance for
`pinnedEllipticDescent`. Applying it to the given pinnings and the same
adapted covers gives a witness `d` of `Descent Q`, retaining the common
parameters, matching data and coefficient comparison through §6.3 (20),
p. 170. The first two equalities of `d.centers.twisted` identify `fixedG`
and `fixedM` with the respective absolute Galois fixed dual centres in common
torus coordinates intersected with `twistFixed`. Replacing membership in the
latter subgroup by the cocharacter test gives both equivalences for the
full fixed centres, including all components.
