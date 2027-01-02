# Four dual-centre Tamagawa factors for the projective involution

`Langlands.Stabilization.Descent.pgl2Tamagawa` proves
[`PGL2TamagawaStatement`](PGL2Tamagawa.md). The table gives the coinvariants
of each character module, the order of the component group of the fixed
complex dual, the order of the localization kernel and their quotient.

| Character module and action | Coinvariants | Component order | Kernel order | `tauOne` |
|---|---|---:|---:|---:|
| Ambient $\mathbb Z/2$, trivial | $\mathbb Z/2$ | 2 | 1 | 2 |
| Centralizer $\mathbb Z$, sign | $\mathbb Z/2$ | 2 | 1 | 2 |
| Scalar or determinant $\mathbb Z$, trivial | $\mathbb Z$ | 1 | 1 | 1 |
| Restriction of scalars $\mathbb Z^2$, permutation | $\mathbb Z$ | 1 | 1 | 1 |

## Actions and localization

Write $\Gamma=\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)$ and choose
$i$ in the algebraic closure with $i^2=-1$. Every $\sigma\in\Gamma$ sends
$i$ to $i$ or $-i$, since its square is preserved. Given an integral linear
involution $s$, `action_of_involution` assigns the identity to elements
fixing $i$ and $s$ to the others. The product of two elements moving $i$
fixes it, in agreement with $s^2=1$. Taking negation and coordinate
interchange constructs the two nontrivial models. The other two models use
`Representation.trivial`.

Some $\tau\in\Gamma$ moves $i$. Otherwise the fixed-field theorem would
give a rational square root of $-1$, contradicting nonnegativity of rational
squares. For all four actions, the kernel contains the open subgroup fixing
$\mathbb Q(i)$. In `quadratic_kernel` this proves openness of the kernel.
It also shows that the quotient by the kernel is cyclic. An element fixing
$i$ has trivial class, and an element $\sigma$ moving $i$ has the class of
$\tau$ because $\tau^{-1}\sigma$ fixes $i$. The cyclic case of
[`kerOneFacts`](../Coefficient/KerOneProof.md) therefore makes the
localization kernel a singleton, including for the torsion character module.

## Coinvariants in arbitrary coordinates

Let $e$ be the linear equivalence supplied by a character hypothesis for
$\rho$ on $N$. An invariant surjection $f:N\to A$ descends to a surjection
$N_\Gamma\to A$ by `Coinvariants.lift`. To prove injectivity,
`coinvariants_of_map` lifts a kernel element to $m\in N$ with $f(m)=0$.
In these cases $m$ is a single difference $\rho(\sigma)x-x$, which vanishes
in the coinvariants.

* For a trivial action, take $f=e$. Its kernel is zero.
* For the sign action, reduce $e(m)$ modulo two. This map is surjective
  and negation preserves its value. If $e(m)=2k$, take $x=e^{-1}(-k)$.
  Then $e(\rho(\tau)x-x)=k-(-k)=2k$.
* For the permutation action, add the two coordinates of $e(m)$. This
  sum is invariant and every integer $a$ occurs on $(a,0)$. For
  $e(m)=(a,-a)$, take $x=e^{-1}(0,a)$. The difference has coordinates
  $(a,0)-(0,a)=(a,-a)$.

## Components and the quotient

By [`componentDuality`](../../Endoscopy/LocalDuality/ComponentsProof.md),
the component group is the complex character group of the finite torsion
subgroup of $N_\Gamma$. Mathlib's
`CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity` gives this character
group the same order as the torsion subgroup. `dual_components_card`
transports torsion to $A$ along the linear equivalence just proved, since
it preserves and reflects annihilation by each nonzero integer. All of
$\mathbb Z/2$ is killed by two, while $\mathbb Z$ has trivial torsion.
Finally `tamagawa_of_coinvariants` substitutes the two orders into
[`Coefficient.tauOne`](../Coefficient/Centre.md). The calculation concerns
the dual-centre quotient and makes no change of adelic measures.
