# The two faces of the rank-one chamber and diagonal coordinates

`Langlands.Hecke.UnitaryCongruence.Chamber` records a relative root set $\{a,-a\}$ and a cocharacter $\nu$ with $\langle a,\nu\rangle=2$. This is the configuration of the quasi-split unitary plane with the diagonal split cocharacter. The results connect the matrix criteria of `UnitaryPlane` to the standard parabolics used for the Hecke algebra in `notes/renard/v53-subalgebra-finiteness-counterexample.md`.

## Roots and standard parabolics

The pairing makes $\nu$ generic. The only positive root $a$ is simple and indivisible. Negating both $a$ and $\nu$ gives the other chamber. For a connected reductive group with maximal split torus, `Chamber.root_eq` identifies the root subgroup for $a$ with the standard unipotent subgroup for the empty face. Indeed all roots are integral multiples of $a$, so the cyclic support comparison identifies this root subgroup with the dynamic unipotent subgroup.

Over a nonarchimedean local field, `Chamber.basis` assumes a realized plane with proper ultrametric coefficient field and the minimal standard Levi and two radicals in their matrix coordinates. It also assumes that the uniformizer sections for cocharacters pairing nonnegatively with $a$ act by $\operatorname{diag}(t,t^{-1})$ for nonzero fixed scalars $t$ of norm at most one. It supplies a compatible split component and the standard basis property at the level subgroup for every standard face. For the empty face, the component cone maps into the given half-space, so the triangular product and weak contraction follow from `UnitaryPlane`. For the full face the radicals are trivial and the Levi is the whole group. These exhaust the subsets of $\{a\}$. Compactness and openness allow the weak contraction theorem to give contraction and cofinality in both cases.

## Parametrizing the diagonal

For a homomorphism $j:Z\to H$ with diagonal image in a realized plane, `Plane.Realized.diagonalParameter` reads the first diagonal entry as a field unit. The unitary identity forces the other entry to be $\sigma(x)^{-1}$ when the first is $x$. If $j$ is injective and $\sigma$ is involutive, the first entry determines the element and every unit occurs by the image criterion for the plane. `Plane.Realized.diagonalEquiv` is the inverse multiplicative equivalence $E^\times\simeq Z$. When $j$ is a topological embedding, this equivalence is continuous in the direction from field units to $Z$ by the matrix formula and the isometry of $\sigma$.
