# Central components of the main-term exponents

The module `Langlands.Global.AdelicTruncatedEisensteinFamilyMainTermCentralPairing` shows that
the exponents of the main term in Lapid's asymptotic formula vanish on the central directions
when the two imaginary parameters have equal central components. In E. Lapid, *On Arthur's
asymptotic inner product formula of truncated Eisenstein series*, Clay Math. Proc. 13 (2011),
the main term `M(T)` of Proposition 1 (printed p.313, formula (2)) is a sum over a standard
parabolic `Q` and Weyl elements `w`, `w'` of terms with the factor `e^{⟨Λ, T⟩}`, where
`Λ = wλ + w'λ̄'`. Section 7 (printed p.324) obtains these terms from the summands of
`J_1(T, ω)` at `ω = 0`.

Lapid takes `(λ, λ') ∈ i(𝔞_P^G)^* × i(𝔞_{P'}^G)^*` (Proposition 1, printed p.313, and the end
of the proof in §7, printed p.325), so both central components are zero. The Library allows
imaginary parameters `λ = iμ` and `λ' = iμ'` whose components `μ`, `μ'` in `𝔞_G^*` are equal
but possibly nonzero. This is an extension of Lapid's parameter domain. For such pairs the
module shows that `Λ` vanishes on `𝔞_G`. At zero twist the exponential factor
`e^{⟨Λ, T − T_G⟩}` produced by the factorization of the regularized truncated inner product
therefore equals `e^{⟨Λ, T⟩}`, the form of the terms of `M(T)`.

## Notation

Let `G` be connected reductive over the number field `F`, `i : T → G` a maximal split torus,
`ν` a generic cocharacter and `Δ_0 = simpleRelativeRoots i ν` the simple relative roots. For
`S ⊆ Δ_0` let `P_S = Standard.parabolicScheme i ν S` and let `l_S = Standard.leviToParabolic i ν S`
be the inclusion of its Levi. `V T` is the real cocharacter space and `Vstar T` its dual, with
pairing `pair T`.

- `relativeCentralDirections i ⊆ V T` is `𝔞_G`, the common kernel of the relative roots.
- `relativeRootSpanReal i ⊆ Vstar T` is the real span of the relative roots.
- `restrictToTorus F i ν S` restricts a real parameter of `P_S` to `Vstar T`.
- `toCharacterDual F i ν S : V T → RealCharacterDual F P_S` sends `X` to `X_S`.
- `ArthurRelative.levelProjection hG hi ν D Δ_0 X` is `X_G`, the projection of `X` to `𝔞_G`
  along the coroots of the simple roots.
- For a Weyl conjugation `(w, c)` from `P_J` to `P_S`, `weylParameter l_J c π` and
  `realWeylParameter l_J c π` transport complex and real parameters of `P_J` to `P_S`.

## Results

- `pair_eq_zero_of_mem_relativeRootSpanReal`: if `x` is in the real root span and `y ∈ 𝔞_G`,
  then `pair T x y = 0`. The kernel of `x ↦ pair T x y` contains every relative root, by
  `mem_relativeCentralDirections`, hence the span.
- `levelProjection_mem_relativeCentralDirections`: `X_G ∈ 𝔞_G`. The Library's
  `ArthurRelative.levelProjection_mem_rootAnnihilator` places `X_G` in the annihilator of
  `Δ_0`, and `ArthurRelative.aSpace_simpleRelativeRoots` identifies that annihilator with
  `𝔞_G`.
- `pair_restrictToTorus_realWeylParameter_central`: for a Weyl conjugation `(w, c)` from `P_J`
  to `P_S`, a real parameter `μ` of `P_J` and `Z ∈ 𝔞_G`,
  `⟨(realWeylParameter l_J c π μ)|_T, Z⟩ = ⟨μ|_T, Z⟩`.
  The proof uses `exists_relativeWeyl_of_isWeylConjugation`, which realizes the transport on
  the torus by an element `u` of the relative Weyl group. The relative Weyl group fixes `𝔞_G`
  pointwise (a component of `relativeSplitCentralDirections`). The Weyl invariance of the
  pairing, `RealTorusSpace.pair_relativeWeyl`, then gives the identity.
- `complexParameterPairing_weylParameter_central`: let `(w, c)` and `(w', c')` be Weyl
  conjugations from `P_J` and `P_{J'}` to `P_S`. Let `μ`, `μ'` be real parameters of `P_J`,
  `P_{J'}` with `μ|_T − μ'|_T` in the real root span, and let `Z ∈ 𝔞_G`. Then
  `⟨w(iμ) + w'(conj(iμ')), Z_S⟩ = 0`.
  Since `conj(iμ') = −iμ'` and `weylParameter` commutes with `imaginaryParameter`
  (`weylParameter_imaginaryParameter`), the left side is `i` times
  `⟨wμ − w'μ', Z_S⟩`. By `realParameterPairing_toCharacterDual` this is the pairing on the
  torus. By the previous result it equals `pair T (μ|_T − μ'|_T) Z`, which vanishes by the
  first result.
- `complexParameterPairing_weylParameter_sub_levelProjection`: under the same hypotheses, for
  every `T' ∈ V T`,
  `⟨w(iμ) + w'(conj(iμ')), (T' − T'_G)_S⟩ = ⟨w(iμ) + w'(conj(iμ')), T'_S⟩`.
  This follows from linearity, the previous result with `Z = T'_G`, and
  `levelProjection_mem_relativeCentralDirections`.
- `characterAnnihilator_relativeCentralDirections`: the annihilator of `𝔞_G` in `Vstar T` is
  `relativeRootSpanReal i`. Here `𝔞_G` is the root annihilator, which equals the cocharacter
  annihilator of the root span (`rootAnnihilator_eq_cocharacterAnnihilator`), and the double
  annihilator of a subspace is the subspace itself
  (`characterAnnihilator_cocharacterAnnihilator`).
- `restrictToTorus_realWeylParameter_sub_mem`: for a Weyl conjugation `(w, c)` from `P_J` to
  `P_S` and a real parameter `μ` of `P_J`,
  `(realWeylParameter l_J c π μ)|_T − μ|_T ∈ relativeRootSpanReal i`: a Weyl conjugation does
  not change the central component. By the previous result it suffices that the difference
  vanishes on `𝔞_G`, which is `pair_restrictToTorus_realWeylParameter_central`.

## Use

The hypothesis `μ|_T − μ'|_T ∈ relativeRootSpanReal i` expresses that `μ` and `μ'` have the
same component in `𝔞_G^*`, since the real root span is the annihilator of `𝔞_G` in
`Vstar T` (`characterAnnihilator_relativeCentralDirections`). This equal-center condition
extends Lapid's domain `i(𝔞_P^G)^* × i(𝔞_{P'}^G)^*` (Proposition 1, printed p.313), on which
both central components are zero.

`complexParameterPairing_weylParameter_sub_levelProjection` is an identity at zero twist. It
removes the central correction `T_G` from the exponential in the factorization of a
regularized truncated inner product (Lapid, §5, printed pp.319–320). The summands of
`J_1(T, ω)` displayed in §7, printed p.324, contain `ω` in the exponential and in each
denominator factor. At `ω = 0` each summand of the main term then carries the factor
`e^{⟨Λ, T⟩}`.
