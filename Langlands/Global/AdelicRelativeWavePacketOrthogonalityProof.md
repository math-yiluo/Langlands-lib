# Orthogonality of non-associate relative wave packets on `[G]`

Module `Langlands.Global.AdelicRelativeWavePacketOrthogonalityProof` proves
`Langlands.Global.RelativeWavePacketOrthogonalityStatement` (module
`Langlands.Global.AdelicSpectralDecompositionReduction`) as the theorem
`Langlands.Global.relativeWavePacketOrthogonality`.

## Statement

The statement is Lapid's Proposition 2 in the case `Ω(P, P') = ∅`, in the form on
`[G] = A_G G(F) \ G(𝔸)` used by Getz–Hahn §10.5. Take a number field `F`, a connected reductive
group `G` over `F` with a maximal compact subgroup `K` of `G(𝔸)`, a minimal parabolic subgroup
`P₀` for which `K` is an Iwasawa compact, and two presented standard parabolic subgroups
`P = MU` and `P' = M'U'` containing `P₀`, for which `K` is an Iwasawa compact as well. Suppose
that no rational point `w` and no `c : M' → M` satisfy `IsWeylConjugation p l p' l' w c`, i.e.
`P` and `P'` are not associate. Let `Θ` be a wave packet of `P` over `i(𝔞_M^G)^*` and `Θ'` a wave
packet of `P'` over `i(𝔞_{M'}^G)^*` (`IsRelativeWavePacket`), and suppose that both are square
integrable on `[G]`, as functions `y ↦ Θ(y.out)` for the measure
`RestrictionSplitCentre.canonicalMeasure F G`. Then

`∫_{[G]} Θ(y.out) · conj Θ'(y.out) dy = 0`.

## Proof

The Lean proof is one application of `relativeWavePacketOrthogonality_of_innerProduct` (module
`Langlands.Global.AdelicRelativeWavePacketOrthogonalityReduction`). That theorem derives
`RelativeWavePacketOrthogonalityStatement` from four statements; each premise is a Library
theorem:

1. `WavePacketInnerProductStatement` (module
   `Langlands.Global.AdelicWavePacketInnerProductStatement`): Lapid 2011, Proposition 2, for wave
   packets on `G(F) \ G(𝔸)` over all of `i𝔞_P^*`. It is `wavePacketInnerProduct_of_local` (module
   `Langlands.Global.AdelicLocalWavePacketStatement`) applied to `localWavePacketInnerProduct`
   (module `Langlands.Global.AdelicLocalWavePacketProof`), which proves Proposition 2 for wave
   packets in Lapid's space `W_P` (`LocalWavePacketInnerProductStatement`).
2. `EisensteinRegularParameterStatement`, at universe `0`: every region of `R`-regular parameters
   of a presented parabolic is nonempty. This is `eisensteinRegularParameter` (module
   `Langlands.Global.AdelicEisensteinRegularParameterProof`).
3. `LeftCosetSpace.ProductQuotientMeasureStatement`, at universes `0, 0, 0`: for an isomorphism
   of topological groups `E : A × N ≃ G` carrying `1 × H` onto a discrete subgroup `Γ` of `G`, the
   induced homeomorphism `Γ \ G ≃ A × (H \ N)` is measure preserving for the count-normalized
   quotient measures. This is `LeftCosetSpace.productQuotientMeasure` (module
   `Langlands.Global.LeftCosetProductMeasureProof`).
4. `RelativeWavePacketDescentStatement`: a relative wave packet `Θ` is left invariant under
   `A_G G(F)` and satisfies `Θ([g].out) = Θ(g)` for the chosen representatives of `[G]`. This is
   `relativeWavePacketDescent` (module `Langlands.Global.AdelicRelativeWavePacketDescentProof`).

Inside the transfer, Proposition 2 gives the orthogonality of wave packets of non-associate
parabolics on `G(F) \ G(𝔸)` (`nonAssociateWavePacketOrthogonality_of_innerProduct`). The other
three premises pass from `G(F) \ G(𝔸)` to `[G]`. A relative wave packet times the Fourier
transform of one nonzero smooth compactly supported ambient coefficient is a wave packet over
`i𝔞_P^*` (premise 2). The inner product on `G(F) \ G(𝔸) ≅ A_G × [G]` factors as a positive
constant times the inner product on `[G]` (premise 3). The lift of `y ↦ Θ(y.out)` agrees with
that product (premise 4). The Markdown of
`Langlands.Global.AdelicRelativeWavePacketOrthogonalityReduction` describes these steps in
detail.

The theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in:
  On Certain L-Functions, Clay Math. Proc. 13 (2011), pp. 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein`: §3, Proposition 2 and (4),
  printed p.314 (PDF p.323).
- J. Arthur, *An introduction to the trace formula*, in: J. Arthur, D. Ellwood and R. Kottwitz
  (eds.), Harmonic Analysis, the Trace Formula, and Shimura Varieties, Clay Math. Proc. 4 (2005),
  registered as
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`: Theorem 7.2(b), printed p.35
  (PDF p.47).
- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations*, registered as
  `getz-hahn-2024-automorphic-representations`: §2.6, Lemma 2.6.2 and (2.19)–(2.22), printed
  pp.68–69 (PDF pp.85–86); §10.5, printed pp.281–282 (PDF pp.293–294).
