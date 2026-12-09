# Proof of MW §I.2 (1) for `GL_N(ℝ)` and `GL_N(ℂ)`

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LanglandsQuotientImageProof`,
namespace `Langlands.NormalizedIntertwining.Archimedean`.

## Statement

- `langlandsQuotientImage : LanglandsQuotientImageStatement` (definition in the module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.LanglandsQuotientImage`):
  for `F = ℝ, ℂ`, irreducible admissible discrete series blocks `δ_1, …, δ_r` (Mœglin–Waldspurger
  1989, §I.3) and `s` with `Re(s_1) ≥ ⋯ ≥ Re(s_r)`, the normalized operator `N(w, δ, ·)` of the
  longest permutation `w` (`Fin.revPerm`) is holomorphic at `s`, and the kernel of every value
  `A` at `s` is a proper `(𝔤, K)`-submodule of `I(δ, s)` containing every proper
  `(𝔤, K)`-submodule. This is Mœglin–Waldspurger 1989, §I.2 (1): the image of `N(w, δ, s)` is the
  Langlands quotient of `I(δ, s)`.

## Proof

The proof is one application:
`langlandsQuotientImageReduction temperedHolomorphy reverseInducedKernel`, where

- `langlandsQuotientImageReduction : LanglandsQuotientImageReduction` (module
  `LanglandsQuotientImageReductionProof`) derives the statement from
  `TemperedHolomorphyStatement` and `ReverseInducedKernelStatement`: discrete series blocks are
  tempered, every inversion `(i, j)` of `Fin.revPerm` has `Re(s_i − s_j) ≥ 0`, so MW §I.1 (2)
  gives holomorphy and `A ≠ 0`; the kernel of `A` is a `(𝔤, K)`-submodule, proper since `A ≠ 0`,
  and contains every proper `(𝔤, K)`-submodule by the kernel property;
- `temperedHolomorphy : TemperedHolomorphyStatement` (module `TemperedHolomorphyProof`) is
  MW §I.1 (2) for irreducible admissible tempered blocks over `ℝ` and `ℂ`: the normalized
  operator is holomorphic and every value is nonzero on the closed inversion cone;
- `reverseInducedKernel : ReverseInducedKernelStatement` (module `ReverseInducedKernelProof`):
  for discrete series blocks and antitone `Re(s_i)`, every `(𝔤, K)`-map `I(δ, s) → I(wδ, ws)`
  vanishes on every proper `(𝔤, K)`-submodule of `I(δ, s)`.
