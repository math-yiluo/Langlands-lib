# Total dimension from nonempty pure fibres

`Langlands.AlgebraicGeometry.SchemeFiberGeometry.PureFiberDimensionFormulaStatement`
combines a pointwise formula and a global consequence. Write `f : X ⟶ S` and
`p : S ⟶ Spec k` for morphisms locally of finite type, with `k` a field.

* `PointClosureFiberDimensionStatement` asserts that the dimension of the
  closure of `x` in `X` equals the dimension of the closure of `f x` in `S`
  plus the dimension of the closure of `f.asFiber x` in the actual fibre over
  the residue field at `f x`.
* `PureFiberTotalDimensionStatement` also assumes that `p` and `f` are
  quasi-compact, that `f` is surjective and that every irreducible component
  of every residue-field fibre has dimension `d`. It asserts
  `topologicalKrullDim X = topologicalKrullDim S + d` in `WithBot ℕ∞`.

The first assertion comes from additivity of transcendence degree for
`k → κ(f x) → κ(x)` and the identification of the residue field at the
corresponding point of the fibre. For the upper bound in the second assertion,
use the first at generic points of components of `X`. For the lower bound,
choose a generic point of a component of the base and then the generic point
of a component in its nonempty fibre. The empty base forces the total space
to be empty as well.

## Dimension convention in the support inequality

Ngô's proof of Theorem 7.3.1 uses `dim M = dim S + d` as the centre of
reflection of the occurrence degrees. The global assertion supplies this
identity for nonempty pure fibres over every base point. It does not assert
that `M` is equidimensional or that its constant complex is self-dual.
Self-duality in the degree determined by `dim M` is a separate input.

Surjectivity matters here. `HasPureDimensionFibers` permits empty fibres,
which have no irreducible components. A closed rational point in an affine
line satisfies that predicate for `d = 0`, yet its total dimension is zero
and the base dimension is one.

## Source

Ngô, *Le lemme fondamental pour les algèbres de Lie*, proof of Theorem 7.3.1,
printed p. 115. The pointwise form is an auxiliary dimension formula explaining
the global calculation there. `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
