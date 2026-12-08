# Tempered holomorphy from refinement over ℂ

`ComplexDiscreteSeriesHolomorphy` restricts the complex case of Mœglin–Waldspurger,
§I.1 (2), to irreducible admissible discrete-series blocks in the sense of §I.3.
For a family of these blocks, a character parameter `a : ℂˣ`, and a permutation
`σ`, the normalized intertwining family for `ψ_a` is holomorphic at `s` and every
normalized value there is nonzero whenever `Re(s_i − s_j) ≥ 0` on `inv(σ)`.

`complexDiscreteSeriesHolomorphy_of_cocycle` assumes the complex normalized
cocycle. Each block has a Langlands parameter consisting of one complex character
with purely imaginary exponent. The parameter length identifies the block size
as one. The proof replaces the block shape by `BlockShape.singletons` using
`BlockShape.eq_singletons_of_size_one`. It uses the singleton list of each
character as the tempered parameter and applies
`complexTemperedSingletonHolomorphyFor_of_cocycle`.

`complexTemperedHolomorphyFor_of_cocycle_of_refinedIntertwining` assumes the
complex normalized cocycle and `RefinedIntertwiningAtPointFor ℂ
complexParameterSystem`, the pointwise compatibility of normalized operators
with induction in stages. The theorem `complex_tempered_discrete_product`
presents each irreducible admissible tempered block as a product of irreducible
admissible discrete-series blocks with twist zero. The proof applies
`temperedHolomorphyFor_of_refinedIntertwining` to these product presentations
and the discrete-series case above. The refinement lemma preserves the
closed-cone inequalities on the refined inversions and transfers nonvanishing
through the pointwise identifications.

The target is the complex case of C. Mœglin and J.-L. Waldspurger,
*Le spectre résiduel de GL(n)*, Annales scientifiques de l’École Normale
Supérieure (4) 22 (1989), 605–674, §I.1 (2), p. 607. The argument here
specializes the Library's refinement reduction to the complex Langlands
parameters of §I.3 and the induction-in-stages setting of §I.11.
