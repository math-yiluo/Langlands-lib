# Fixed vectors of generic representations of the cover

`kpGenericPrincipalBound` proves `KPGenericPrincipalBoundStatement`. Let $F$
be a nonarchimedean local field of residue cardinality $q$, and consider the
extension of $\mathrm{GL}_{r+1}(F)$ by $\mu_n$ given by a central cocycle with
local splitting data, where $n$ is nonzero in $F$. Fix a compact open subgroup
$S$ projecting injectively, and a positive $j$ such that its projection contains
the principal subgroup $K_j$. Write $S_{2m}=S\cap p^{-1}(K_{2m})$ for the
subgroup over depth $2m$ under the projection $p$.

For every admissible complex representation $\rho$ with nonzero
`kpWhittakerFunctionals` for some unitary additive character, eventually
$$
\dim \rho^{S_{2m}} \ge q^{(m-j)(r+1)r}.
$$

This applies `KPUniformPrincipalBound` to the canonical upper unipotent lift.
The projection is injective near the identity. Continuity of `kpWhittakerLift`
then puts all sufficiently small elements projecting to the upper unipotent
group in `kpWhittakerSubgroup`. The torus normalizes this subgroup, so we
can lift the diagonal of successive uniformizer powers by the given section.

The character scaling theorem preserves the rank of the Whittaker space.
Scale the character to be trivial on the integers and nontrivial at some $z$
of order at least $-1$. If $y$ has negative order, then $y^{-1}z$ is integral,
so $y$ does not annihilate the integers. This proves the required annihilator
condition. A nonzero form in the scaled Whittaker space now satisfies the
transformation law in the uniform bound by the definition of the character.
