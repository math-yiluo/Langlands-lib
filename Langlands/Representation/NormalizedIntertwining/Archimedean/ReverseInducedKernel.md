# Intertwining maps to the reversed block induction of discrete series

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.ReverseInducedKernel`,
namespace `Langlands.NormalizedIntertwining.Archimedean`. It contains three `Prop`-valued
definitions and no proofs.

## Statements

- `ReverseInducedKernelFor F S`, for `F = ℝ` or `ℂ` with archimedean data `S`
  (`ParameterSystem F`). Let `B` be a block shape of `N` and `δ_1, …, δ_r` blocks of shape `B`
  that are irreducible admissible and discrete series in the sense of MW §I.3
  (`IsDiscreteSeriesBlock S (δ i) t` for some `t`), and let `s ∈ ℂ^r` with
  `Re(s_1) ≥ ⋯ ≥ Re(s_r)` (`Antitone`). Let `w = Fin.revPerm`, the longest element of `S_r`.
  Then every `(𝔤, K)`-map `T : I(δ, s) → I(wδ, ws)` of the `K`-finite vectors
  (`InducedMap δ s (permutedBlocks Fin.revPerm δ) (permutedParameter Fin.revPerm s)`) vanishes
  on every proper `(𝔤, K)`-submodule `W` of `I(δ, s)`: `IsGKSubmodule (inducedRep δ s)
  (inducedLie δ s) W` and `W ≠ ⊤` give `W ≤ ker T`.
- `ReverseInducedKernelStatement`: `ReverseInducedKernelFor ℝ realParameterSystem` and
  `ReverseInducedKernelFor ℂ complexParameterSystem`.
- `LanglandsQuotientImageReduction`: `TemperedHolomorphyStatement →
  ReverseInducedKernelStatement → LanglandsQuotientImageStatement`.

The block inductions `I(δ, s)`, their `K`-finite vectors `inducedKFinite`, the actions
`inducedRep` and `inducedLie`, the maps `InducedMap`, and `permutedBlocks`,
`permutedParameter` are those of the module
`Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`;
`IsDiscreteSeriesBlock` and `IsGKSubmodule` are those used by
`LanglandsQuotientImageStatement` (module
`Langlands.Representation.NormalizedIntertwining.Archimedean.LanglandsQuotientImage`), and
`TemperedHolomorphyStatement` is MW §I.1 (2) (module
`Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedHolomorphy`).

## Provenance

Derived. MW §I.2 (1) (C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*,
Ann. Sci. ÉNS (4) 22 (1989), printed p. 609) has two ingredients, and these definitions
separate them:

1. `N(w, δ, ·)` is holomorphic at `s` and its values are nonzero. The blocks `δ_i` are
   tempered, and `w = Fin.revPerm` inverts exactly the pairs `i < j`, on which
   `Re(s_i - s_j) ≥ 0`; so this is MW §I.1 (2), the Library's `TemperedHolomorphyStatement`.
2. A nonzero map `I(δ, s) → I(wδ, ws)` has the Langlands quotient as image. This is
   `ReverseInducedKernelStatement`. It holds for every `(𝔤, K)`-map, not only for the
   normalized operator, and it is a consequence of the Langlands classification for
   `GL_N(ℝ)` and `GL_N(ℂ)`: `I(δ, s)` has a unique irreducible quotient `J`, which occurs in
   it with multiplicity one, and `J` is the unique irreducible submodule of `I(wδ, ws)`. The
   image of a proper submodule `W` under a map `T` is a submodule of `I(wδ, ws)`; if it is
   nonzero it contains `J`, so `J` occurs in `W`, which is contained in the unique maximal
   proper submodule — impossible by multiplicity one. MW cite A. Borel and N. Wallach,
   *Continuous cohomology, discrete subgroups, and representations of reductive groups*,
   Ann. of Math. Stud. 94 (1980), p. 332, for the case of strictly decreasing `Re(s_i)`;
   compare A. W. Knapp, *Representation theory of semisimple groups* (1986), Theorem 8.54
   and the paragraph before it, as cited on the page of the Library module
   `Langlands.Representation.Archimedean.RealReverseIntertwinerKernel`.

When some `Re(s_i)` coincide, MW regroup the indices into intervals of equal real part: the
blocks of an interval induce an irreducible tempered representation, and the statement for
strictly decreasing exponents applies to the regrouped data. The Library's statements for
standard modules, `RealReverseIntertwinerKernelStatement` (module
`Langlands.Representation.Archimedean.RealStandardIrreducibleCriterionReduction`) and
`ComplexReverseIntertwinerKernelStatement` (module
`Langlands.Representation.Archimedean.ComplexStandardIrreducibleCriterionReduction`), express
property 2 for intertwiners between the standard modules of a Langlands-ordered list of blocks
and of the reversed list, with equal exponents allowed; their proofs in the modules
`Langlands.Representation.Archimedean.RealReverseIntertwinerKernel` and
`Langlands.Representation.Archimedean.ComplexReverseIntertwinerTied` group the blocks into
the classes of equal real exponent in the same way. `ReverseInducedKernelFor` is property 2 in the block-induction model
`I(δ, s)` of MW used by the normalized operators.

`LanglandsQuotientImageReduction` records that 1 and 2 give MW §I.2 (1): the kernel of a
value `A` of `N(w, δ, ·)` at `s` is a `(𝔤, K)`-submodule, it is proper because `A ≠ 0`, and
it contains every proper submodule by 2.

## Remarks

- This module states the three properties and does not prove them.
- The statement concerns the `K`-finite vectors of the block inductions, as
  `LanglandsQuotientImageStatement` does; `(𝔤, K)`-submodules and maps are those of the
  `K`-finite vectors.
