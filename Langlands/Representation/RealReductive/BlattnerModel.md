# An algebraic model for discrete series

For the positive system `P` of a regular shifted parameter `λ` at a compact Cartan,
write `C` for the compact positive roots and `N = P ∖ C`. Put `ρₖ = ρ(C)` and
`ρₙ = ρ(P) − ρₖ`. The four definitions separate the compact multiplicity
calculation from the growth condition used after globalization.

* `RealReductiveGroup.blattnerPartitions N β` counts multisets in `N` of sum `β`.
  The empty multiset is allowed. `Nat.card` gives zero for infinite types. Here
  positivity on a common height functional bounds the length for fixed `β`, and
  the roots form a finite set.
* `RealReductiveGroup.HasBlattnerSpectrum` requires every compact highest space to
  be finite dimensional, with zero space off the compact dominant integral weights.
  For such a weight `ν` its dimension is the integer sum over the compact Weyl
  group of `det(s) p_N(s(ν + ρₖ) − (λ + ρₙ))`, where `p_N` is the partition count.
  The action and sign must agree with the inverse pullback and determinant on
  all normalizer representatives preserving the Cartan in both directions.
* `GKModule.HasStrictCoinvariants` tests each minimal parabolic pair. A nonzero
  functional killing `𝔫_ℂ X` and satisfying `f(H x) = η(H) f(x)` must have
  `Re η(H) > ρ₀(H)` everywhere in the closed positive chamber except at zero.
  Thus `η` is an unnormalized quotient weight, with no minus sign from a dual
  action. The strict condition is vacuous for zero split part.
* `RealReductiveGroup.IsBlattnerModel` requires both conditions for an irreducible,
  admissible, unitarizable module. It also requires an algebra character with
  parameter `λ` restricted to the compact part and split form zero, acting by
  scalars on the module through the enveloping centre.

These are internal definitions for WP7A. They combine the exponents and
multiplicities of Wallach, *Real Reductive Groups I* (1988), §§4.3.5, 5.1.1,
6.7.6, printed pp. 116, 138, 200–201, with the parameter conventions of
`DiscreteSeriesParametrizationStatement`.
