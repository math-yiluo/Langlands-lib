# The open Picard identity subgroup of a semistable curve over a DVR

`Langlands.AbelianScheme.semistablePicardZeroOpenSubgroup` proves
`Langlands.AbelianScheme.SemistablePicardZeroOpenSubgroupStatement`.

Let `V` be a discrete valuation ring and `x : X ⟶ Spec V` a semistable curve
(`IsSemistableCurve x`). Then there are a commutative group scheme `G` over
`Spec V` and a morphism `φ` from the functor of points of `G` to the relative
Picard functor `Pic_{X/V}` (`AlgebraicGeometry.picardFunctor x`) with these
properties:

- the structure morphism of `G` is smooth, separated, quasi-compact and
  geometrically connected;
- `IsPicardOpenSubgroup x G.toGrp φ` holds: `φ` is an open immersion, and on
  `T`-points for every `T` over `Spec V` it is a group homomorphism into the
  Picard group law `picardFunctorGrp x`.

## Proof

The proof applies `semistablePicardZeroOpenSubgroup_of_algebraicSpace` to two
theorems, `semistablePicardZeroAlgebraicSpace` and
`Langlands.AlgebraicGeometry.AlgebraicSpace.discreteValuationGroupSpaceScheme`.

The first theorem gives the fibrewise identity component of the Picard functor
as an open subgroup algebraic space with these properties:

- it carries a commutative group law compatible with the Picard group law;
- it has a closed diagonal;
- it has an étale surjective atlas by a scheme that is smooth and
  quasi-compact over `Spec V`;
- its restrictions to fields have connected representing schemes.

The second theorem says that a smooth separated group algebraic space of
finite type over a discrete valuation ring is represented by a smooth,
separated, quasi-compact scheme. The reduction moves the commutative group
structure, the open immersion and the homomorphism property onto that scheme.
Geometric connectedness of its fibres comes from the connected field
representatives.

## Source

The theorem is Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990),
`bosch-lutkebohmert-raynaud-1990-neron-models`, §9.4, Theorem 1 (printed
p. 259, PDF p. 266), over the spectrum of a discrete valuation ring. The
fibrewise definition of the open subgroup is from §8.4 after Theorem 3
(printed p. 233, PDF p. 240). The source proves the theorem (printed p. 262,
PDF p. 269) with étale-local scheme representability, §9.3, Theorem 7, and a
canonical ample line bundle. The implemented proof differs: it constructs a
separated smooth group algebraic space and applies §6.6, Corollary 3 (printed
p. 164, PDF p. 171) over the discrete valuation ring.
