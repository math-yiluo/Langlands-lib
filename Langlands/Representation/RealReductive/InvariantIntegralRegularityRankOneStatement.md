# Regularity of the invariant integral in split rank at most one

`Langlands.RealReductive.InvariantIntegralRegularityRankOneStatement` is the statement
`InvariantIntegralRegularityStatement` (S14.3 of the design note
`notes/representation/real-reductive-groups-design.md`) with the one added hypothesis
`R.HasSplitRankAtMostOne` on the linear real reductive group `R`: every θ-stable Cartan
subalgebra `𝔥` of `𝔤` satisfies `R.splitRank 𝔥 ≤ 1`, that is
`dim(𝔥 ∩ 𝔭) − dim(𝔞_G) ≤ 1`, where `𝔞_G` is the Lie algebra of the split component.
Nothing else is changed: the hypothesis is inserted after `R.IsConnectedRealPoints`, and the
θ-stable Cartan subalgebra `𝔥`, the positive system `P`, the Iwasawa coordinates, the
compatible Haar and quotient measures and the conclusions are those of the general statement.
In particular the general statement implies this one by instantiation.

For a Schwartz function `f` on `⁰G` and the invariant integral
`F_f = R.invariantIntegral 𝔥 P ν f` on the ρ-cover `H̃` of the Cartan subgroup
`H = R.cartanSubgroup 𝔥`, the conclusions are:

- (a) the orbital integral converges absolutely at the regular points; `F_f` extends from the
  regular points to a function smooth on the set `H̃''` where no imaginary root character is
  trivial (`rhoCoverImaginaryRegularSet`); and for every derivative word and weight `r ≥ 0`
  one finite sum of Schwartz seminorms of `f` bounds the weighted seminorm
  `sup_{H̃''} (1 + σ)^r |∂(u) E|` of every such extension `E`;
- (b) `F_f` has compact support when `f` has;
- (c) `F_f` extends smoothly to the set `H̃_{In-reg}` where no noncompact imaginary root
  character is trivial (`rhoCoverNoncompactRegularSet`); the imaginary signature
  `imaginarySignature 𝔥 P P'` is `1` when `P' = g · P` with `g ∈ H`; and for `g` in the
  normalizer of `H` and `P' = g · P` the imaginary signature does not depend on `P`,
  `F_f^P(g⁻¹ h g, z) = F_f^{P'}(h, z)` on the ρ-cover of `P'`, and
  `F_f^{P'}(x) = ε_I ε_{RC}(h) F_f^P(x')`, with `x'` the point of the ρ-cover of `P` given by
  `rhoCoverTransfer`.

Under the added hypothesis a θ-stable Cartan subalgebra has split rank `0` or `1`. At split
rank `1` the attached cuspidal parabolic subgroup is minimal and its Levi factor `M` has
compact `⁰M`, so the reduction to `M` of Wallach 1988, 7.4.10, ends in a compact group; this is
the reason the rank-one form is stated separately, as in the order of proof of the design
note.

Sources: Wallach, *Real Reductive Groups I* (1988), Theorem 7.4.6, printed p. 247, and
7.4.8–7.4.10, printed pp. 248–250 (source `wallach-1988-real-reductive-groups-i`, SHA-256
`c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`); Bouaziz, *Intégrales
orbitales sur les groupes de Lie réductifs* (1994), §3.2, conditions I1–I4, printed
pp. 579–580, and §3.3, relation (*), printed p. 581 (source
`bouaziz-1994-real-group-orbital-integrals`, SHA-256
`cfbb91a619bf7ca8de4972e9fa4b533bcaa32e52a52aefede77afa4e9d6ed833`). The split-rank bound is
`HasSplitRankAtMostOne` of the module `Langlands.Representation.RealReductive.SplitRankOne`.
