# Orbit maps of smooth affine groups in characteristic zero

`Langlands.GroupScheme.SmoothOrbitImmersionStatement` states: let `k` be a field of
characteristic zero, `G` a group scheme over `Spec k` whose structure morphism is smooth and
affine, `X` a scheme over `Spec k` whose structure morphism is affine and locally of finite
type, `a : SchemeAction G X` an action, and `x : Spec k ⟶ X` a rational point. Then there are a
scheme `Q` over `Spec k` and morphisms `q : G ⟶ Q`, `j : Q ⟶ X` over `Spec k` with `q`
smooth, `j` an immersion, and `q ≫ j = a.orbitMap x`, the orbit map `g ↦ g · x`.

The file states the theorem and does not prove it.

## Source

J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field*,
Cambridge Studies in Advanced Mathematics 170, 2017 (source id
`milne-2017-algebraic-groups`):

- Proposition 7.17 (p. 143): for an action of a smooth algebraic group `G` on a separated
  algebraic scheme `X` and `o ∈ X(k)`, the quotient `G / G_o` by the stabilizer exists and
  the canonical map `G / G_o → X` is an immersion.
- Proposition 7.15 (p. 142): the quotient map `G → G / H` is smooth when `H` is smooth.
- Theorem 3.23 (Cartier, p. 71): every affine algebraic group over a field of characteristic
  zero is smooth; applied to the stabilizer `G_o`, a closed subgroup of the affine group `G`.

Taking `Q = G / G_x`, `q` the quotient map and `j` the map of Proposition 7.17 gives the
statement. The hypotheses match the source: a smooth affine group scheme over `k` is an
algebraic group, and an affine scheme locally of finite type over `k` is a separated
algebraic scheme.
