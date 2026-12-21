# Centralizers and the two component groups in descent

James Arthur, *A stable trace formula II. Global descent formulas*
(`arthur-stable-trace-formula-II`), §1, pp. 12–15, defines the group on which
the unipotent part lives and the groups acting on its possible representatives.
See in particular (1.4), (1.8) and (1.9), and compare §2, Corollary 2.2,
(2.8) and (2.9). We give the constructions for one field and one group at
a time, so they apply to the individual factors in the products over places.

## The descended group

Let $Q$ be a connected reductive group over a field $F$ of characteristic
zero, and let $x\in Q(F)$. Take the closed representative `fullCentralizer`
of the functor of points commuting with the base change of $x$. Write $C$
for this full centralizer. It is affine and locally of finite type because
it is closed in $Q$, hence smooth by Cartier's theorem. `neutralι` includes
the identity component $C^\circ$ in $Q$.

For a morphism $q:G\to Q$, `descendant` is the pullback group
$G\times_Q C^\circ$. Its inclusion into $G$ is closed by base change, and
`range_descendantι` identifies its image on **every** test scheme with the
inverse image of the points of $C^\circ$. For (1.4) use $Q=G/Z$, the
quotient map $q$, and a representative of $c$ for $x$. This construction
requires neither semisimplicity nor the quotient hypothesis on $q$.
The choice of a quasi-split connected centralizer in stable descent and the
transport of distribution bases are separate issues.

## Orders in the two formulas

For the rational formula use `RationalComponents`, the group
$C(F)/C^\circ(F)$. For the stable formula take the appropriate group on
the quasi-split side and use `StableComponents`, the group
$(C/C^\circ)(F)$. Here the quotient is represented by an affine fppf
quotient group scheme. Both orders are finite. No Haar measure is chosen.

The comparison is intrinsic to these definitions. For any smooth affine
$F$-group $H$ the construction `Components.model` chooses an affine fppf
quotient $P$ by the closed normal subgroup $H^\circ$. For every such model
the kernel of $H(F)\to P(F)$ is precisely the image of $H^\circ(F)$,
by the functorial kernel condition evaluated at $\operatorname{Spec} F$.
Thus `comparison` is injective and its image consists exactly of those
points of $P(F)$ represented by points of $H(F)$. Its specialization to
$C$ is `componentMap`.

Over an algebraically closed field the quotient map is surjective on
points by surjectivity of the underlying morphism and finite type. The
model extends over any field extension by base change of the fppf quotient
and compatibility of the identity component with field extension. Over an
algebraic closure, finiteness of the rational component quotient therefore
gives finiteness of the points of the extended model. Extension of points
is injective, so $P(F)$ too is finite. This argument leaves open whether
all components defined over $F$ have an $F$-point.
