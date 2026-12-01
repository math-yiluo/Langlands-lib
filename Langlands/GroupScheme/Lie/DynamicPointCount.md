# Point counts of dynamic subgroups over finite fields

Module `Langlands.GroupScheme.Lie.DynamicPointCount`, namespaces
`Langlands.GroupScheme.Dynamic` and `Langlands.GroupScheme`.

## Content

Let `G` be a smooth affine group scheme over a field `k` and `χ : 𝔾_m → G` a cocharacter. The
dynamic method (Conrad–Gabber–Prasad, *Pseudo-reductive groups*, §2.1, "Limits associated to
1-parameter subgroups") attaches to `χ` the
contracting subgroup `U(χ)` (`Dynamic.unipotent χ`), the centralizer `Z(χ)`
(`Dynamic.centralizer χ`) and the parabolic `P(χ) = Z(χ) ⋉ U(χ)` (`Dynamic.parabolic χ`).
Their groups of `k`-points are `RationalPoint.unipotent χ`, `RationalPoint.levi χ` and
`RationalPoint.parabolic χ`. For a subgroup functor `K`, `RelativeRoot.tangentSubmodule K` is
its tangent space inside the Lie algebra of `G`.

- `Dynamic.card_unipotent_eq_pow_finrank`: if `k` is finite, then
  `#U(χ)(k) = #k ^ dim (tangent space of U(χ))`.
- `Dynamic.card_parabolic_eq`: `#P(χ)(k) = #U(χ)(k) · #Z(χ)(k)` (as cardinals in `ℕ`; no
  smoothness or finiteness is needed).
- `Dynamic.lieDimension_lt_finrank_centralizer`: let `G` also be connected, `S` a smooth affine
  commutative group with a closed subgroup inclusion `j : S → G`, and `ν` a cocharacter of `S`.
  If `#S(k) ≠ #Z(ν)(k)`, where `Z(ν)` is the centralizer of the cocharacter `ν` followed by
  `j`, then `Lie.dimension S` is smaller than the dimension of the tangent space of `Z(ν)`.
- `IsSplitTorus.card_rationalPoints`: a split torus `S` over `k` has
  `#S(k) = (#k − 1) ^ Lie.dimension S` points. Both sides are `Nat.card`s, which are `0` for
  infinite types, so the identity holds over every field.
- `IsSplitTorus.finrank_characterLattice_eq_lieDimension`: the rank of the character lattice of
  a split torus equals its Lie dimension.
- `Dynamic.finrank_unipotent_pos_of_mem_roots`: let `S` be a split torus with a homomorphism
  `i : S → G`, `ν` a cocharacter of `S` and `α` a root of `S` on the Lie algebra of `G`
  (`α ∈ roots i`) with `⟨α, ν⟩ > 0`. Then the tangent space of `U(ν)` (the contracting subgroup
  of `ν` followed by `i`) is nonzero.

### Mathematical origin

Over a finite field with `q` elements, a split unipotent group of dimension `d` has `q^d`
points, because it has a composition series with successive quotients `𝔾_a`; `U(χ)` is split
unipotent (CGP, Proposition 2.1.10). The product formula for `P(χ)` is the semidirect product
decomposition `P(χ) = Z(χ) ⋉ U(χ)` (CGP, Proposition 2.1.8). The Lie algebra of `U(ν)` is the
sum of the weight spaces of weights positive on `ν`, and that of `Z(ν)` is the zero-weight space
(CGP, Proposition 2.1.8(1)); the Library has these identifications as the results cited below.
The strict inequality for `Z(ν)` uses that a closed smooth connected subgroup of the same
dimension is the whole group.

## Proofs

- `card_unipotent_eq_pow_finrank`: `U(χ)` is represented by a closed subgroup
  (`Affine.isRepresentedBy_unipotentHom`, `Affine.isClosedSubgroup_unipotentHom`), smooth by
  `dynamicSmooth`, and split unipotent with a split series of some length `n`
  (`isSplitUnipotent_of_isRepresentedBy_unipotent`). The tangent space of `U(χ)` is the Lie
  algebra of the representing group (`RelativeRoot.finrank_tangentSubmodule_eq_of_isRepresentedBy`).
  For a split series, `RelativeRoot.HasSplitSeries.lieDimension_eq` gives the Lie dimension `n`
  and `RelativeRoot.HasSplitSeries.card_rationalPoints` gives `#k ^ n` points; the points of the
  representing group are those of `U(χ)` (`IsRepresentedBy.pointsEquiv`).
- `card_parabolic_eq`: `RationalPoint.semidirectEquiv χ` identifies `P(χ)(k)` with the
  semidirect product of `U(χ)(k)` and `Z(χ)(k)`, whose underlying type is the product.
- `lieDimension_lt_finrank_centralizer`: `S` lies in `Z(ν)` (`range_le_centralizer_groupHom_comp`),
  so the tangent space of `S` lies in that of `Z(ν)`
  (`RelativeRoot.finrank_tangentSubmodule_le_of_le_comap`). The represented centralizer is smooth
  (`dynamicSmooth`) and connected (`DynamicConnected.connectedSpace_of_isRepresentedBy_centralizer`).
  If the two tangent dimensions were equal, the induced closed inclusion of `S` into the
  represented centralizer would be an isomorphism
  (`SubgroupFunctor.IsRepresentedBy.isIso_mapHom_of_finrank_eq`), so `S(k)` and `Z(ν)(k)` would
  have the same number of points.
- `IsSplitTorus.card_rationalPoints`: transport along an isomorphism with the split torus
  `splitTorus _ J`, whose points are `J → kˣ` (`splitTorus.pointsEquiv`), whose Lie dimension is
  `#J` (`splitTorus.finrank_lieKernel`), and `Nat.card kˣ = #k − 1` (`Nat.card_units`).
- `IsSplitTorus.finrank_characterLattice_eq_lieDimension`: the Lie dimension of a split torus is
  the rank of its cocharacter lattice (`IsSplitTorus.finrank_lieKernel_eq_cocharacter`), and for
  `splitTorus _ I` both lattices are `I → ℤ` (`splitTorus.characterLatticeEquiv`,
  `splitTorus.cocharacterLatticeEquiv`).
- `finrank_unipotent_pos_of_mem_roots`: the tangent space of `U(ν)` is the span of the weight
  spaces of weights in the positive semigroup of `ν`
  (`RelativeRoot.tangentSubmodule_unipotent_eq_semigroupWeightSpan`, with
  `RelativeRoot.actionWeightSpace_conjugation` for the weights of conjugation). It contains the
  weight space of `α`, which is nonzero because `α` is a root.

## Sources

- Brian Conrad, Ofer Gabber and Gopal Prasad, *Pseudo-reductive groups*, second edition,
  Cambridge University Press, 2015: §2.1, Proposition 2.1.8 (printed p. 53, PDF p. 79) and
  Proposition 2.1.10 (printed p. 58, PDF p. 84). Literature ID
  `conrad-gabber-prasad-2015-pseudo-reductive`.
