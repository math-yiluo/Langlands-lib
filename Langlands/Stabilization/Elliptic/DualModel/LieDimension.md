# The dimension of the dual group of a dual model

The module `Langlands.Stabilization.Elliptic.DualModel.LieDimension` computes the dimension of
the complex Lie algebra of the dual group `L.dual` of a dual model
`M : Langlands.Stabilization.Elliptic.DualModel F G L` (from
`Langlands.Stabilization.Elliptic.DualModel`). The answer is the rank of a maximal torus plus
the number of roots of `G` over an algebraic closure `K` of `F`. As a consequence, isomorphic
groups have dual groups of the same dimension, which is the classical fact that the dual group
`Ĝ` and the group `G` have dual root data, so `dim Ĝ = rank + #roots = dim G`.

The Lie algebra of the polynomially defined subgroup `L.dual` of `GL_n(ℂ)` is
`Langlands.Group.MatrixGroupLieAlgebra.lieAlgebra`. `L.dual` is polynomially defined by
`Langlands.Endoscopy.Data.isPolynomiallyDefined_dual` applied to `M.algebraic`.

## Results

- `Langlands.GroupScheme.roots_comp_of_isIso`: composing a torus map `i : T → H` with an
  isomorphism `f : H ≅ G` of group schemes does not change the set of roots,
  `roots (i ≫ f) = roots i`. The differential of `f` identifies each weight space of `i` with the
  corresponding weight space of `i ≫ f` (`Langlands.GroupScheme.smoothMonoWeightEquiv`; an
  isomorphism is a smooth monomorphism).
- `Choice.free_lattice`: for a perfect field `F` and a chosen maximal torus `a : Choice F G`,
  the geometric cocharacter lattice `a.lattice K` is a free `ℤ`-module. The torus splits over the
  separable closure `K` (`isSplitTorus_baseChange_of_isSepClosure`).
- `DualModel.isPolynomiallyDefined_range_embed`: the dual torus `(M.embed a).range` is
  polynomially defined, because it is its own centralizer in `L.dual`.
- `DualModel.finrank_lieAlgebra_dual`: for a perfect field `F`,

      finrank ℂ (lieAlgebra L.dual _) = finrank ℂ (a.lattice K →+ ℂ)
        + Nat.card {x // IsDualRoot a L (M.embed a) x}.

  This is `Langlands.Group.DiagonalTorusLie.finrank_lieAlgebra_eq` applied to the dual embedding
  `M.embed a`. The field `M.isDual a` supplies injectivity, the diagonalization, the inclusion in
  `L.dual` and self-centralizing. The radical of the Lie algebra is central by
  `Langlands.Group.MatrixGroupLieAlgebra.hasCentralRadical`: `L.dual` is connected and, by
  `M.reductive`, has no nontrivial normal unipotent subgroup.
- `DualModel.card_dualRoots`: the dual roots are as many as the roots of the geometric maximal
  torus, `roots ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion)`. By
  `M.isDual a`, the dual roots are the coroots of a root datum `P` of the geometric torus
  (`IsRootDatumOf`). The coroots and the roots of `P` are both indexed injectively by the index
  type of `P`, and the roots of `P` are the roots of the torus.
- `DualModel.finrank_lieAlgebra_dual_eq_of_iso`: let `F` be perfect, let `G` and `H` be connected
  reductive groups over `F` with dual models `M : DualModel F G L` and `M' : DualModel F H L'`,
  and let `e : G ≅ H`. Then `lieAlgebra L.dual` and `lieAlgebra L'.dual` have the same dimension.
  Choose a maximal torus `a` of `G` (`nonempty_choice`) and carry it to `H` through `e`
  (`Langlands.Stabilization.Elliptic.DualRealization.transportChoice`). The transported choice
  has the same torus and lattice, and its inclusion is `a.inclusion ≫ e.hom`. By
  `roots_comp_of_isIso`, it has the same roots. Both dimensions then equal
  `finrank (a.lattice K →+ ℂ) + #roots`.
