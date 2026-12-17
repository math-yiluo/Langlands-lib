# The kernel of a lattice transition

`Langlands.Ngo.Counting.latticeTransition` proves `LatticeTransitionStatement`.
It combines `latticeOrbit` and the fppf orbit relation with
[the geometry of represented comparisons](LatticeTransitionGeometry.md)
to obtain the kernel and equivariance assertions in
[the lattice transition](LatticeTransition.md).

## Comparison of groups

The stabilizer projection for translation is an isomorphism. Indeed the
identity section supplies its inverse, since a translation fixing a section
is the identity by cancellation. Thus the geometric stabilizers are
quasi-compact. Applying the orbit theorem to translation gives étale
surjective group projections $q',q$, also surjective on geometric points.

For a free action, `SchemeAction.existsUnique_act_of_isFppfActionQuotient`
gives a unique transporter over the test itself for any two sections
with the same quotient image. Applying this to translation from the
identity identifies the kernel of $q$ on every test with the image of the
lattice. The reverse inclusion follows from the coequalizer relation.
The same holds for $q'$.

By `killsFine`, $q$ kills the finer lattice. Thus if two sections have
equal image under $q'$, their quotient is killed by $q$. Effective
descent along $q'$ produces the unique $f:Q'\to Q$ with $f q'=q$.
Two sections of $Q'$ lift through $q'$ over a common étale surjective
cover obtained by two successive pullbacks. On the cover $f$ preserves
their product because both projections do. The cover is epimorphic, so
this proves multiplicativity on all tests and makes $f$ a homomorphism.
`finiteComparison` proves that $f$ is finite, étale and surjective using
the finite index on geometric points.

## Components

Write $p=f(\bar k)$. Surjectivity of $q(\bar k)$ implies surjectivity of
$p$. `neutralComparison` identifies each neutral group with $G^0$.
Composing the inverse of the first identification with the second gives
an isomorphism $Q'^0\to Q^0$ compatible with $f$. The neutral inclusions
are monomorphisms, so $p$ carries the neutral subgroup $N$ of geometric
points isomorphically onto the corresponding subgroup $M$.

The map $u$ induced on quotients by $N$ and $M$ is surjective. Its kernel
is the projection of $p^{-1}(M)$, which is $N \cdot \ker p$ since $p(N)=M$.
This gives the image assertion. Projection is injective on $\ker p$
because $p$ is injective on $N$. These calculations use
`QuotientGroup.ker_map` and `Subgroup.comap_map_eq`.

## Transporters on all scheme tests

For the action on $X$, the orbit theorem gives freeness on all tests
and étale surjective projections $\pi',\pi$. The same transporter result
as for translation now gives a unique lattice element between two
sections over the same quotient section. The description of the group
kernel above and equivariance identify this with the torsor property
under $\ker q$ for $\pi$ and under $\ker q'$ for $\pi'$.

`etaleComparison` applied to $\pi=r\pi'$ gives étaleness and
surjectivity of $r$. To check equivariance, lift the acting section through
$q'$ and the section being
acted on through $\pi'$ on a common cover. There the assertion follows
from the two given equivariances and the two commuting triangles.

Suppose a section of $\ker f$ fixes a section of $Y'$. Lift the pair to
$g$ and $x$ on a common cover. Then $g$ lies in $\ker q$, and $gx$ and
$x$ have the same image in $Y'$. Some section of $\ker q'$ therefore
carries $x$ to $gx$. It also belongs to $\ker q$, so uniqueness for
$\pi$ identifies it with $g$. This proves freeness downstairs. In
particular any two transporters in $\ker f$ agree, by applying freeness
to their quotient.

Finally, lift two sections with the same image under $r$ simultaneously
through $\pi'$. The unique transporter in $\ker q$ between the lifts
projects to a transporter in $\ker f$. Its restrictions agree on the
kernel pair of the cover by the uniqueness just proved. The cover is an
effective epimorphism, so `HomogeneousQuotientComparison.desc` gives the
transporter on the original scheme. The kernel and action equations hold
after pulling back to the cover and hence hold on that scheme.
