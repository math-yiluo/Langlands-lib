# The action on a matching torus after enlarging the centre

`LieTorusTwist` consists of two actions on the same root datum $D$ by a
group $\Gamma$. Denote the reference action by $p$ and the torus action
by $t$. At each $g$ there is a Weyl element $w$ with $t_g=w p_g$. In the
application $p$ is the pinned action and $t$ comes from transporting a
matching torus to the pinned torus. The construction only needs their
pointwise Weyl relation.

The character lattice of `ConnectedCentreDatum` consists of pairs $(q,x)$,
where $q$ is in the root lattice $Q$ and $x$ is a character of the original
torus. They correspond to pairs $(q+x,x)$ agreeing modulo $Q$. Applying
$t_g$ to the first coordinate and $p_g$ to the second gives `charMap`

$$
(q,x)\longmapsto (t_g(q+x)-p_g x,\ p_g x).
$$

The first entry belongs to $Q$ since $p_g$ preserves the root lattice and
`DiagramCentersProof.weyl_sub_mem` places the Weyl difference in $Q$.
`chars` verifies the action law on the two projections, using injectivity of
`pullbackEquiv`. `cochars` uses the dual of the inverse character action.
`original` similarly uses the coweight map at the inverse element, since
the coweight map of an automorphism is contravariant. `intertwine` proves
compatibility with embedding the original cocharacters by transposing the
first projection.

The untwisted pair `pinned` uses $p$ in both coordinates. Quotient characters
correspond to pairs $(0,-q)$ in the pullback. The two enlarged actions
therefore agree on quotient characters and induce the same maps on the
quotient cocharacters by duality. If $p_g=1$, `pinned_fixed` and
`central_fixed` show that the enlarged pinned cocharacters and the twisted
central cocharacters are fixed respectively. `inertia_weyl` gives the Weyl
coordinate acting on the original cocharacters at $g^{-1}$. These are
lattice identities independent of a field of definition or integral model.
