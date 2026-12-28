# The dynamic radical in twisted orbital coordinates

This construction supplies the radical for a twisted parabolic chart used
in the equisingular comparison of Mœglin and Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, II.1.2, pp. 185–186 and II.4.5,
pp. 304–305. It is a change of coordinates for the results of
`DynamicRadicalProof`.

## Coordinates

Let $B$ be a twisted space for $H$. `RationalRadical` takes a topological
isomorphism $e:G(F)\to H$, an origin $b$ with adjoint action given through
$e$ by $\theta$, and a cocharacter $\chi$ fixed by $\theta$. The Levi
space has a homeomorphism to $M_\chi(F)$ under which its inclusion sends
$z$ to $e(m_z)b$. Here $m_z$ denotes `coord z`.
`radical` is the inverse image of the dynamic unipotent subgroup under
$e^{-1}$. The action $\operatorname{Int}(m_z)\theta$ fixes $\chi$ since
$m_z$ centralizes it.

## Transport

`reindex` precomposes both actions by $e$. The equation defining the
adjoint action shows that $e$ intertwines the two adjoint actions, hence
identifies the stabilizers. The radical chart changes by a homeomorphism
on its second factor. Pulling a compact set back by $e^{-1}$ and a
neighbourhood of the identity back by $e$ transports uniform contraction.
Continuity of $e^{-1}$ at the identity transports isolation.

For a topological twisted space, `contraction` applies
`dynamicContractionStatement` to the reindexed space and transports the
result. In characteristic zero, for a locally finite type group,
`isolation` assumes equisingularity of $\operatorname{Int}(m_z)\theta$
throughout the specified fibre. The formula for the adjoint action at
$e(m_z)b$ identifies every element of the reindexed stabilizer with a
fixed point of this automorphism. This gives exactly the fixed point
condition for `dynamicIsolationStatement`. No uniform neighbourhood over
the fibre is asserted.
