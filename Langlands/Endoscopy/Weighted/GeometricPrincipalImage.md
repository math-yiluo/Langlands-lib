# Principal images from a geometric quotient

Let $J$ be a restricted centralizer with coordinate Frobenius, local models satisfying Lang's equation almost everywhere, and principal subgroup $P$. Let $H$ be a commutative group scheme locally of finite type over a finite field $k$. A `GeometricQuotient` is an equivariant surjection

$$
 \pi:J\longrightarrow H(\bar k),\qquad \ker\pi=P\cdot K,
$$

where $K$ is a product level whose elements at each place are local boundaries. This is the form of an adelic presentation needed for a geometric Picard group. Its existence for a particular geometric problem is a separate hypothesis.

Write $C$ for the geometric component group of $H$ and $s$ for its geometric Frobenius. `onComponents` uses the coefficient action provided by `pointComponents`. The homomorphism `obstruction` takes an adele to the class of the component of its image in $C/(1-s)C$. It is surjective by surjectivity of each projection. The theorem `neutralPoint` solves Lang's equation on the kernel of the component projection, even when $H$ itself has infinitely many components. Thus `componentClass_ker` in `RestrictedPrincipalImage` gives

$$
 \ker(\mathrm{obstruction})=P\,(1-F)J.
$$

The obstruction descends through the isomorphism between the restricted coinvariants and the direct sum of local coinvariants. Restriction to each summand defines `localClass`. Its value on a local representative is obtained by taking the obstruction of the adele supported there. The single-place calculation of `RestrictedPrincipalImage` gives `total` and `principal_image`. In particular, the sum of the local maps is onto and its kernel is precisely the image of the principal subgroup.

Finally `matching` applies the inverse Frobenius criterion to these maps. For a tuple of indices whose local twist classes vanish outside $Z$, the sum over $Z$ of the classes of its twists must equal the negative of the obstruction of the translating adele. This is an equivalence with the adelic matching condition.
