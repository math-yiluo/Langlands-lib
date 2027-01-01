# The involution on actual Bernstein inertial classes

## Duality on the quotient

Let $G$ be a connected reductive group over a nonarchimedean local field
$k$, with maximal split torus and generic cocharacter. Use a
`BernsteinStandardFamily` for this data, so the ambient semidirect products,
closed subgroups and Levi decompositions refer to the actual standard
parabolics of $G(k)$. The signature takes affineness of the structure map,
local finite type, and the locally compact and nonarchimedean group properties
of the rational points as explicit hypotheses. The topology is the affine
evaluation topology.

In `Langlands.Aubert.General.RationalPointFamily`, `IsBernsteinDualityOnInertia`
is a predicate on self-maps $\delta$ of `BernsteinInertialClass`. It requires
$\delta^2=1$ and, for **every** datum $(M,\rho)$, the formula

$$
  \delta([M,\rho]) = [M,\rho^\vee].
$$

The right side uses the actual smooth contragredient on $M(k)$. The formula
includes existence of proofs of its irreducibility and Levi cuspidality, so
that it defines a datum with exactly the original root subset. The canonical
homeomorphism with the literal subgroup supplies the topological group
structure used for taking the dual. The quotient incorporates conjugacy and
full rational unramified twisting. Requiring one map on that quotient to
satisfy the formula for all representatives includes independence of the
representative.

`RationalBernsteinInertiaStatement` asserts existence of such a map in the
representation universe $\max(u+1,v)$ of the rational Aubert functor, for
base field universe $u$ and arbitrary $v$. It does not assert that each class
is fixed or that cohomological duality carries one block into another. This
file states the involution property without proof.

## Origin

The quotient is the one in `CuspidalSupport.BernsteinData`, following Renard,
*Représentations des groupes réductifs p-adiques*, 9 July 2026 version,
VI.7.1, printed pp. 180–181 (`renard-2026-representations-groupes-reductifs-padiques`).
The formula is a derived requirement suggested by Bernstein, *Representations
of p-adic Groups*, notes by Rumelhart, §5.1, Theorem 31(3–4), p. 100
(`bernstein-rumelhart-1992-representations`). Duality on cuspidals there uses
the contragredient, and induction switches to the opposite parabolic. On a
twist the contragredient inverts the character. The formula records this
choice of target class independently of any assertion about Ext.
