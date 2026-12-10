# Automorphisms fixing given vectors and commuting with given endomorphisms

Module `Langlands.Representation.RealReductive.AdjointCentralizerGroup`, namespace
`Langlands.RealReductive.AdjointCentralizer`.

Let `L` be a finite-dimensional complex Lie algebra that is also a real vector space with
compatible scalars, with the normed structures of [AdjointEndNormed](AdjointEndNormed.md) on
`Module.End ℂ L`. For a set `Z ⊆ L` and a set `C` of endomorphisms of `L` the module defines a
closed subgroup of the units and describes its Lie algebra. In the proof of
`AdjointTorusCentralizerStatement`, `Z` is the image `1 ⊗ 𝔷` of the centre and `C` consists of
the `ad (1 ⊗ X)`; the subgroup is then the algebraic group whose identity component is the torus
centralizer, and the closed-subgroup theorem replaces the algebraic-group structure.

## Statements

- `IsCentralizing Z C T`: `T * ad a = ad (T a) * T` for all `a` (`T` respects the bracket), `T`
  fixes every `z ∈ Z`, and `T` commutes with every `c ∈ C`. `IsCentralizing.lie` and
  `isCentralizing_of_lie` translate the first condition to `T ⁅a, x⁆ = ⁅T a, T x⁆`.
- `centralizerGroup L Z C`: the subgroup of `(Module.End ℂ L)ˣ` of the units satisfying
  `IsCentralizing Z C` (`mem_centralizerGroup`).
- `isClosed_centralizerGroup`: it is closed. Each condition is an equation between continuous
  functions of `T` (for `T z = z`, tested against all linear functionals on `L`).
- `derivation_of_mem_lieSubmodule`: an element `D` of its Lie algebra
  `Langlands.LinearLieGroup.lieSubmodule (centralizerGroup L Z C) _`, that is, with
  `exp (t D) ∈ centralizerGroup L Z C` for every real `t`, is a derivation of `L`, kills `Z`, and
  commutes with `C`. This is `AdjointEndExp`'s `mul_ad_of_forall_exp`,
  `mul_eq_zero_of_forall_exp` (applied to the rank-one maps `f.smulRight z`, `f` a linear
  functional) and `mul_comm_of_forall_exp`.
- `expUnit_ad_mem_centralizerGroup`: if `⁅Y, z⁆ = 0` for `z ∈ Z` and `ad Y` commutes with `C`,
  then `exp (ad Y)` lies in `centralizerGroup L Z C` (`exp_mul_ad` for the derivation `ad Y`,
  `exp_mul_eq_of_mul_eq_zero`, and `Commute.exp_left`).
