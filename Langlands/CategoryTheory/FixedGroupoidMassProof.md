# Counting fixed objects by lifting structure maps

`Langlands.GroupoidCardinality.fixedGroupoidMass` proves
[`FixedGroupoidMassStatement`](FixedGroupoidMass.md). Write $P$ for
`IsoAlgebra.mapOfNatIso e`. It takes $(y,r)$ to $(\pi y,\pi(r)\circ e_y)$,
where $r:Fy\to y$ and $e_y:G(\pi y)\to\pi(Fy)$. The proof uses the
[finite family formula](GroupoidPresentationProof.md) to account for all
lifts of a structure map, including those that yield isomorphic objects.

## One family for each class downstairs

For a class $s$ in `Skeleton (IsoAlgebra G)`, let $Y_s=(d,q)$ be its chosen
representative. Essential surjectivity gives an isomorphism $i:\pi x\to d$.
The lemma `exists_block` takes

$$
b=i^{-1}\circ q\circ G(i)\circ e_x^{-1}:\pi(Fx)\to\pi x.
$$

Then $i$ identifies $(\pi x,b\circ e_x)$ with $Y_s$. The block indexed by
$s$ consists of the objects $(x,t)$ for

$$
t\in L_s=\{t:Fx\to x\mid \pi(t)=b\}.
$$

All these maps are invertible. The identity of $\pi x$ gives the arrow
`projected` from $P(x,t)$ to $(\pi x,b\circ e_x)$.

For any arrow between images with target $\pi x$, fullness supplies one
lift $u_0$ between the specified carriers. The bijection `liftsEquiv`
sends a lift $u$ to $u\circ u_0^{-1}$ in `InertiaKernel π x`, with inverse
$k\mapsto k\circ u_0$. Thus $L_s$ is finite and nonempty. The full index
set of `family` is the disjoint union of the $L_s$ over the finite
skeleton downstairs.

## Counting arrows and proving coverage

Fix $A=(y,r)$ upstairs. The equivalence `blockEquiv` first pairs an arrow
from $A$ into the block with its projection $f:PA\to(\pi x,b\circ e_x)$
and the underlying lift $u:y\to x$ of the carrier map of $f$. Conversely,
given this pair, the square for an algebra arrow forces its target structure
to be

$$
t=u\circ r\circ F(u)^{-1}.
$$

Indeed, the square downstairs and naturality of $e$ give

$$
\pi(u)\circ\pi(r)\circ e_y
= b\circ e_x\circ G(\pi(u))
= b\circ\pi(F(u))\circ e_y.
$$

Cancelling gives $\pi(t)=b$ (`transport`). Uniqueness of $t$ and the
fact that an algebra arrow is determined by its carrier map prove
`arrows_ext`. Applying `liftsEquiv` to the underlying lifts of each $f$
gives one copy of the kernel for each such arrow downstairs.

Now suppose $PA$ has class $s$. Any arrow into the family projects to an
isomorphism, so its target lies in the block indexed by $s$. Transporting
both ends of $f$ to $Y_s$ identifies these arrows downstairs with
$\operatorname{Aut}(Y_s)$. Using `liftsEquiv` in reverse for $b$ identifies
the kernel with $L_s$. Together these steps give `allEquiv`,

$$
\mathrm{ArrowsTo}(\mathrm{family},A)
\simeq L_s\times\operatorname{Aut}(Y_s).
$$

The right side is finite and contains a pair given by a lift of $b$ and
the identity. Thus every $A$ has an arrow to a family member. This arrow
is invertible since the forgetful functor on algebras reflects isomorphisms
and `IsoAlgebra F` is a full subcategory (`fixedIsGroupoid`).

## Cancellation

The first part of `presentation` now proves finiteness of `IsoAlgebra F`
and computes its mass using the outgoing arrow counts. Group the sum by
$s$ using `Fintype.sum_sigma`. The pulled-back weight is $a(Y_s)$ throughout
the block by invariance. Its total contribution is

$$
\sum_{t\in L_s}\frac{a(Y_s)}{|L_s|\,|\operatorname{Aut}(Y_s)|}
=\frac{a(Y_s)}{|\operatorname{Aut}(Y_s)|}.
$$

The positive integer $|L_s|$ is nonzero in the characteristic-zero field,
so cancellation works separately for each class even when kernel orders
vary. The sum of these contributions is `weightedCard h a`.
