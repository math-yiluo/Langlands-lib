# The norm-one Gram identity for pseudo-Eisenstein packets of cuspidal data of `GL_n`

The module `Langlands.Automorphic.GeneralLinearCuspidalDatumPacketGram` works in the namespace
`Langlands.Automorphic.DiscreteHeckeIsolation`. It applies the compact-height Gram identity of a
standard parabolic family,
`StandardParabolicFamily.exists_integral_compactHeightWavePacketGram_coordinates` (module
`Langlands.Global.AdelicCompactHeightWavePacketGramCoordinates`), to the standard parabolic family
`GeneralLinearStandardFamily.family F n` of `GL_n` and to sections of cuspidal data. Consider the
pseudo-Eisenstein packets `cuspidalDatumPacket` (module
`Langlands.Automorphic.GeneralLinearCuspidalDatumPacket`) of a source and a target cuspidal datum.
The module shows that the packet of the target datum times the complex conjugate of the packet of
the source datum is integrable on the norm-one rational quotient of `GL_n`. Its integral is a
compact average of a finite Weyl sum of contour integrals of intertwining pairings.

## Setting and notation

`F : Type` is a number field with `CompactSpace (AdeleQuotient F)`, `n > 0`, and `fam` is
`family F n`. A cuspidal datum is given by `d : Fin k → ℕ` with `hd : ∑ j, (d j + 1) = n` and
cuspidal realizations `S j` of `GL_{d j + 1}`. `IsCuspidalDatumSection d hd S φ` says that
`φ : AdelicGL F n → ℂ` is a section of the datum. The hypothesis
`CuspidalPairPoles.IsTrivialOnSplitCentre (S j)` says that `S j` is trivial on the positive split
centre of its block. `J = blockIndex F n (cuspidalDatumShape d hd)` is the index of the block shape
of the datum, with standard parabolic `p = fam.p J`, Levi `l = fam.l J` and unipotent radical
`iU = fam.iU J`. `adelicHomeomorph F n` identifies the adelic scheme points of `GL_n` with
`AdelicGL F n`. `standardCompactPoints F n` is the standard maximal compact subgroup, with
`isIwasawaCompact_p F n Q` its Iwasawa property for every standard index `Q` (module
`Langlands.Global.GeneralLinearStandardFamilyCompact`). Projected height vectors, Mellin profiles
and the comparison of packets are those of the module
`Langlands.Automorphic.GeneralLinearCuspidalDatumWavePacket`.

In the Gram identity the source datum is `(d, hd, S)` with section `φ` and index
`𝓘 = blockIndex F n (cuspidalDatumShape d hd)`. The target datum is `(d', hd', S')` with
`d' : Fin k' → ℕ`, section `ψ` and index `𝓙 = blockIndex F n (cuspidalDatumShape d' hd')`.

## Main declarations

- `IsCuspidalDatumSection.isAutomorphicOn`: for `n > 0` and block realizations trivial on their
  positive split centres, the transport `φ ∘ adelicHomeomorph F n` of a section is an automorphic
  function on `U(𝔸) M(F) \ GL_n(𝔸)` for the standard parabolic of the block shape, the standard
  representation and the archimedean part of the standard compact subgroup
  (`fam.IsAutomorphicOn hsmooth Kinf (MatrixRepresentation.standard (Fin n) 𝕜) J`), for every
  smoothness datum `hsmooth`.
- `IsCuspidalDatumSection.isSplitComponentEquivariant`: under the same hypotheses the transport is
  equivariant under the positive split component of that parabolic
  (`IsSplitComponentEquivariant p l`).
- `IsCuspidalDatumSection.exists_compactHeightWavePacket_eq`: under the same hypotheses there is a
  threshold `R` with the following property. Let `eJ : ℝ^{nJ} → X^*(P) ⊗ ℝ` be linear and
  `Φ : ℝ^{nJ} → ℝ^k` injective linear with
  `cuspidalDatumCentreProjection d (cuspidalDatumHeight d hd (adelicHomeomorph F n g)) =
  Φ (hK.mellinHeightCoordinates eJ g)` for all `g`. Then for every `σ` such that `eJ σ` is
  `R`-regular (`IsRegularParameter` of the root presentation of `J`), every smooth compactly
  supported `h₀ : ℝ^k → ℂ` and every scheme point `g`,
  `hK.compactHeightWavePacket (φ ∘ adelicHomeomorph F n) eJ σ (cuspidalDatumMellinProfile Φ h₀) g
  = cuspidalDatumPacket d hd φ h₀ (adelicHomeomorph F n g)`.
- `cuspidalDatumPacketPairing d hd d' hd' φ ψ hI₀ hJ₀` (a definition): the function on the
  norm-one rational quotient `NormOneRationalQuotient F GL_n` whose value at a coset `q` is
  `cuspidalDatumPacket d' hd' ψ hJ₀ x * conj (cuspidalDatumPacket d hd φ hI₀ x)`, where `x` is the
  matrix of the chosen representative `q.out` of `q`.
- `exists_integral_cuspidalDatumPacketGram`: let `φ` and `ψ` be sections of the two data, with
  `n > 0` and all block realizations of both data trivial on their positive split centres. Assume
  that the transports `φ ∘ adelicHomeomorph F n` and `ψ ∘ adelicHomeomorph F n` are cuspidal along
  `𝓘` and `𝓙` (`fam.IsCuspidalAlong`: the constant terms along all smaller standard indices
  vanish). Let `rI : Fin nI ≃ fam.relativeSimpleRoots 𝓘` and
  `rJ : Fin nJ ≃ fam.relativeSimpleRoots 𝓙`. Then there are
  - injective linear maps `eI : ℝ^{nI} → X^*(P_𝓘) ⊗ ℝ` and `eJ : ℝ^{nJ} → X^*(P_𝓙) ⊗ ℝ` whose
    images are exactly the relative parameter spaces `relativeParameterSpace (fam.p 𝓘)` and
    `relativeParameterSpace (fam.p 𝓙)`: every value lies in the relative space, and every
    element of the relative space is a value. So each is a linear isomorphism onto its relative
    parameter space, and contour parameters can be chosen at any relative parameter;
  - injective linear maps `ΦI : ℝ^{nI} → ℝ^k` and `ΦJ : ℝ^{nJ} → ℝ^{k'}` that carry the Mellin
    height coordinates of `eI` and `eJ` (for `isIwasawaCompact_p F n 𝓘` and
    `isIwasawaCompact_p F n 𝓙`) to the projected height vectors of the two data at every point;
  - Weyl representatives `w : Fin m → normalizerPoints fam.i` in bijection with
    `fam.LeviMatchingWeylIndex 𝓘 𝓙`, with Weyl conjugations `c i : M_𝓙 ⟶ M_𝓘` and retractions
    `ret i : P_𝓙 ⟶ M_𝓙` of the Levi;
  - thresholds `RI`, `RJ` and a constant `cJ > 0`.

  For all `σI`, `σJ` such that `sI = eI σI` is `RI`-regular for `𝓘` and `sJ = eJ σJ` is
  `RJ`-regular for `𝓙`, and for all smooth compactly supported `hI₀ : ℝ^k → ℂ` and
  `hJ₀ : ℝ^{k'} → ℂ`, put `fI = cuspidalDatumMellinProfile ΦI hI₀`,
  `fJ = cuspidalDatumMellinProfile ΦJ hJ₀` and `λ(t) = sI + i (2π eI t)`. Then
  `cuspidalDatumPacketPairing d hd d' hd' φ ψ hI₀ hJ₀` is integrable for
  `normOneRationalQuotientHaarMeasure F GL_n`, and its integral equals

  `∫_{x ∈ K} ∑_i ∫_{t ∈ ℝ^{nI}} conj (compactHeightSpectralCoefficient fI σI t) ·
  (cJ · compactHeightLaplace fJ (j ↦ −conj ⟨ν_i(t), α^∨_{rJ j}⟩)) ·
  conj (fam.inducingLeviPairingAt 𝓙 (op_i(t)) (ψ ∘ adelicHomeomorph F n) x) dt dx`.

  Here `K = standardCompactPoints F n` carries its Haar probability measure,
  `ν_i(t) = weylParameter (fam.l 𝓘) (c i) (ret i) (λ t)` is the Weyl-transformed parameter, and
  `α^∨_{rJ j} = fam.relativeCoroot 𝓙 (rJ j)`. `op_i(t)` is the intertwining operator of
  `w i` applied to `φ ∘ adelicHomeomorph F n` at `λ t`
  (`IsIwasawaCompact.intertwiningOperator`). The right side is the right side of
  `exists_integral_compactHeightWavePacketGram_coordinates` for these data, word for word.

The module does not prove that the sections are cuspidal along their block indices. This is the
hypothesis `fam.IsCuspidalAlong`, and the statement
`GeneralLinearCuspidalDatumSectionCuspidalStatement` (module
`Langlands.Automorphic.GeneralLinearCuspidalDatumSectionCuspidalStatement`) asserts it for all
sections of cuspidal data. The module does not compare the norm-one measure with the measure of
`L²([GL_n])`, and it does not shift contours or compute residues.

## Proofs

**Automorphy and split equivariance.** Both are components of
`IsCuspidalDatumSection.isSquareIntegrableInducedForm_family` (module
`Langlands.Automorphic.GeneralLinearCuspidalDatumSquareIntegrable`), applied with the commutator
datum `adelicDifferentialCommutator_of_smooth`. For split equivariance the smoothness datum is
that of the connected reductive group `GL_n`.

**Thresholds.** `StandardParabolicFamily.exists_shiftedEisensteinMajorants` (module
`Langlands.Global.AdelicConvergentPacketPeriodization`) applies to the transport of `φ`. It
needs the left `U(𝔸) M(F)`-invariance and the moderate growth from the automorphy, the standard
representation (a closed subgroup, being the identity of `GL_n`), the Iwasawa compact, and the
finite relative Weyl group (`ArthurRelative.finite_relativeWeylGroup`). It gives `R` such that,
for every `R`-regular parameter and every compact set, the Eisenstein terms have a summable
majorant on that set. Taking the compact set `{g}` gives the absolute summability at `g`
required by `compactHeightWavePacket_eq_cuspidalDatumPacket`, which identifies the two packets.

**The Gram identity.** `exists_relativeSplitHeightTransform` for `𝓘` and `rI` gives `eI` with
values in the relative parameter space and a dual homeomorphism `xI` of the relative split
group, dual to `eI` (`IsRelativeSplitDual`: the pairing of `eI u` with the logarithm of a
point `b` is the inner product of `u` with `xI b`). `exists_cuspidalDatumCoordinates` then gives
`ΦI`.
`exists_integral_compactHeightWavePacketGram_coordinates` is applied with:
- the standard compact subgroup, which is Iwasawa for the minimal standard parabolic, maximal
  compact in `GL_n(𝔸)`, and maximal compact in every standard Levi
  (`isIwasawaCompact_p`, `AdelicBlockEisensteinGeometry.standardCompactPoints_isMaximalCompact`, `isMaximalCompactSubgroup_levi`);
- the standard representation;
- the transports of `φ` and `ψ` with their automorphy, cuspidality and split equivariance;
- `eI` and `rJ`.

It returns `eJ` with the dual homeomorphism `xJ`, the Weyl data, `RI`, `RJ` and `cJ`, and
`exists_cuspidalDatumCoordinates` gives `ΦJ`. The duality gives the remaining properties of
`eI` and `eJ`. Every relative parameter is a value by
`StandardParabolicFamily.exists_eq_of_relativeSplitDual`, using that `xI` and `xJ` are
surjective. Each map is injective: if `eI u = 0`, choose `b` with `xI b = u`; then
`⟪u, u⟫ = ⟪u, xI b⟫` is the pairing of `eI u = 0` with the logarithm of `b`, so `u = 0`. The
same argument applies to `eJ`. The thresholds of the statement are `max RI Rφ`
and `max RJ Rψ`, where `Rφ` and `Rψ` are the thresholds of
`IsCuspidalDatumSection.exists_compactHeightWavePacket_eq` for `𝓘` and `𝓙`. Regularity is
monotone in the bound (`ParabolicRootPresentation.IsRegularParameter.mono`). For smooth compactly
supported `hI₀` and `hJ₀` the profiles `fI` and `fJ` are smooth with compact support
(`cuspidalDatumMellinProfile_contDiff_hasCompactSupport`). The integrand of the compact-height
identity is the product of the compact-height packets of the transports with profiles `fJ` and
`fI`, evaluated at `q.out`. By `IsCuspidalDatumSection.exists_compactHeightWavePacket_eq` these
packets are the datum packets, so the integrand is `cuspidalDatumPacketPairing`.

## Sources

The source analogue of the identity is the initial contour identity at the end of §II.1 of
C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989),
printed pp. 643–645 (`moeglin-waldspurger-1989-residual-spectrum`). Its setting differs from the
Lean one.

- **Setting (pp. 643–644).** The source fixes a unitary character `ξ` of `𝔸^× / F^×`. It
  considers pairs `(M, V)` of a standard Levi subgroup `M = GL(N_1) × ⋯ × GL(N_m)` and an
  irreducible subspace `V = V_1 ⊗ ⋯ ⊗ V_m` of the space of cuspidal automorphic forms on
  `M(F) \ M(𝔸)`. The representation `ρ = ρ_1 ⊗ ⋯ ⊗ ρ_m` of `M(𝔸)` on `V` is unitary, the
  restriction of its central character to `Z_G(𝔸)` is `ξ`, and `V_i = V_j` whenever `N_i = N_j` and
  `ρ_i` is isomorphic to a twist `ρ_j[s]`. It fixes a conjugacy class `χ` of such pairs and works
  in the corresponding space `L²_χ`. Sections `φ ∈ 𝐈(ρ)` are holomorphic, Paley–Wiener and
  `K`-finite functions on `X(M) = {s ∈ ℂ^m : ∑ s_i N_i = 0}` with `φ(s) ∈ I(ρ, s)`. For a second
  triple `(M', V', ρ')` with `(M', V') ∈ χ`, `W(ρ, ρ')` is the set of permutations `σ ∈ 𝔖_m` with
  `σM = M'` and `σV = V'`.
- **Hermitian conventions (p. 643).** The Hermitian product on `V`, given by integration over
  `M(F) \ M(𝔸)`, is linear in the right argument. The product on `I(ρ, −s̄) × I(ρ, s)`,
  `⟨f', f⟩ = ∫_K ⟨f'(k), f(k)⟩ dk`, is linear in the right argument and conjugate-linear in the
  left argument.
- **The identity (p. 645).** For `λ ∈ X(M) ∩ ℝ^m` very dominant and `φ ∈ 𝐈(ρ)`, `φ' ∈ 𝐈(ρ')`,
  the source defines

  `⟨φ', φ⟩ = (2π)^{1−m} ∫_{s ∈ X(M), Re s = λ} ∑_{σ ∈ W(ρ, ρ')} ⟨M(σ⁻¹, −σ s̄) φ'(−σ s), φ(s)⟩ d_x s`.

  Here `d_x s` is the measure on `{s ∈ X(M) : Re s = λ}` deduced from the measure `d_x s` of
  `X(M) ∩ ℝ^m` with `d_x s · d(∑ N_i s_i) = ds_1 ⋯ ds_m` (p. 644). By Langlands' lemma 4.6 (ii)
  there are maps `A : 𝐈(ρ) → L²_χ` and `A' : 𝐈(ρ') → L²_χ` with `⟨φ', φ⟩ = ⟨A' φ', A φ⟩`, the
  second product being that of `L²`. The display prints the target section at `−σ s`. The
  adjunction of p. 644, `⟨f', M(σ, ρ, s) f⟩ = ⟨M(σ⁻¹, σρ, −σ s̄) f', f⟩` for `f ∈ I(ρ, s)` and
  `f' ∈ I(σρ, −σ s̄)`, moves the intertwining operator from the source section to the target
  section. It requires the target section at `−σ s̄`, and we read the display with this
  correction. The source's target section `φ'` corresponds to the Lean `ψ`.

Comparison with the Lean statement:

- `cuspidalDatumPacketPairing` is the target packet times the complex conjugate of the source
  packet. It is linear in the target and conjugate-linear in the source. Its integral therefore
  corresponds to the complex conjugate of the source's `⟨A' φ', A φ⟩`, that is, to the source
  product with the order of its two arguments reversed, `⟨A φ, A' φ'⟩`.
- On the right side, the intertwining operator of `w i` acts on the source section at `λ(t)`. This
  is the form of the pairing before the adjunction of p. 644 is applied. The factor
  `conj (fam.inducingLeviPairingAt 𝓙 (op_i(t)) (ψ ∘ adelicHomeomorph F n) x)` is the complex
  conjugate of the Levi pairing `∫ op_i(t)(m x) · conj (ψ(m x)) dm`, with `m` running over the
  norm-one rational quotient of the Levi `M_𝓙`. It is linear in the
  transported target section and conjugate-linear in the intertwined source section.
- The imaginary part of the contour is parametrized by `t ↦ 2π eI t` with Lebesgue measure on
  `ℝ^{nI}`, the constant `cJ` scales the target Laplace coefficient, and `K` carries its Haar
  probability measure. The module does not compare this normalization with the factor
  `(2π)^{1−m}` and the measure `d_x s` of the source.

The formulation on the norm-one rational quotient, with compact smooth profiles of the projected
height vector, the Mellin coordinates `ΦI`, `ΦJ` and the Levi-matching Weyl index, belongs to the
Library. As stated above, the module does not compare the norm-one measure with the measure of
`L²([GL_n])`.

## Normalization of the target chart

`exists_integral_cuspidalDatumPacketGram_coroot` also identifies the coordinates of `eJ u` on the enumerated relative simple coroots with `u`. The proof uses `exists_integral_compactHeightWavePacketGram_coroot` and keeps this identity when passing to projected heights via `exists_cuspidalDatumCoordinates`. Forgetting the identity gives `exists_integral_cuspidalDatumPacketGram`.
