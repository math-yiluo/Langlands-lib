# Pseudo-Eisenstein packets of a cuspidal datum as compact-height wave packets

The module `Langlands.Automorphic.GeneralLinearCuspidalDatumWavePacket` works in the namespace
`Langlands.Automorphic.DiscreteHeckeIsolation`. It compares the pseudo-Eisenstein packets
`cuspidalDatumPacket d hd φ h₀` of a cuspidal datum of `GL_n` (module
`Langlands.Automorphic.GeneralLinearCuspidalDatumPacket`) with the compact-height wave packets
`IsIwasawaCompact.compactHeightWavePacket` of the standard parabolic family of `GL_n` (modules
`Langlands.Global.AdelicCompactHeightWavePacketGram` and
`Langlands.Global.GeneralLinearStandardParabolicFamily`). The datum packets are defined with
matrices, block determinant heights and a profile `h₀` of the projected height vector. The wave
packets are defined on scheme points, with the Iwasawa height of a standard parabolic and a
profile of Mellin height coordinates. The module shows that the projected height vector is an
injective linear image of the Mellin height coordinates, and that the two packets agree under
the corresponding change of profile wherever the defining Eisenstein terms converge
absolutely.

## Setting and notation

`F : Type` is a number field, `d : Fin k → ℕ`, `hd : ∑ j, (d j + 1) = n` and
`Bd = cuspidalDatumShape d hd` is the block shape with block sizes `n_j = d j + 1`.
`J = blockIndex F n Bd` is its index in `family F n`, the standard parabolic family of `GL_n`,
with standard parabolic `p : P ⟶ GL_n`, standard Levi `l : M ⟶ P` and unipotent radical
`iU : U ⟶ P`. `Brel = relativePositiveSubgroup (l ≫ p) ((family F n).a J)` is the relative
positive split subgroup: the points of the positive split component of `M` of norm one in
`GL_n`. `adelicHomeomorph F n` identifies the adelic scheme points of `GL_n` with the adelic
matrices `AdelicGL F n`. `hK : IsIwasawaCompact p (standardCompactPoints F n)` is the Iwasawa
property of the standard maximal compact subgroup for `P` (module
`Langlands.Global.GeneralLinearStandardFamilyCompact`), and `hK.height g` is the logarithmic
Iwasawa height of `g` along `P`. For a linear map `e : ℝ^m → X^*(P) ⊗ ℝ`, the Mellin height
coordinates `hK.mellinHeightCoordinates e g ∈ ℝ^m` (Euclidean space) have `i`-th coordinate
`⟨e(δ_i), hK.height g⟩`. `χ_j = blockCharacter F Bd j` is the determinant of the `j`-th diagonal
block and `relativeBlockParameter F Bd j = χ_j − (n_j / n) ∑_i χ_i` the centred block parameter
(module `Langlands.Global.GeneralLinearStandardFamilyBlockHeights`).

## Main declarations

- `realParameterPairing_eq_inner_mellinHeightCoordinates`: for any closed parabolic subgroup
  scheme `q : Q ⟶ G` with Iwasawa compact `K` and any linear `e : ℝ^m → X^*(Q) ⊗ ℝ`,
  `⟨e t, hK.height g⟩ = ⟪t, hK.mellinHeightCoordinates e g⟫` for all `t ∈ ℝ^m`. This is the
  private lemma `realParameterPairing_eq_mellinHeightInner` of
  `Langlands.Global.AdelicMellinWeightedHeightInversion`, made public with the same proof.
- `cuspidalDatumHeight_adelicHomeomorph`: for every scheme point `g`, the height vector of the
  datum at the matrix of `g` is `(hK.height g χ_j)_j`. In particular the height vector, which
  is defined with one chosen factorization `g = q κ`, equals the Iwasawa height, which does not
  depend on a choice.
- `cuspidalDatumCentreProjection_height`: the `j`-th coordinate of the projected height vector
  `cuspidalDatumCentreProjection d (cuspidalDatumHeight d hd g)` is
  `⟨relativeBlockParameter F Bd j, hK.height g⟩`.
- `exists_cuspidalDatumCoordinates`: let `rJ : Fin nJ ≃ (family F n).relativeSimpleRoots J`,
  `eJ : ℝ^{nJ} → X^*(P) ⊗ ℝ` linear with values in the relative parameter space of `P`
  (hypothesis `hRel`), and `xJ : Brel ≃ₜ ℝ^{nJ}` a homeomorphism dual to `eJ`
  (`(family F n).IsRelativeSplitDual J eJ xJ`, module
  `Langlands.Global.AdelicCompactHeightWavePacketGramCoordinates`). Then there is an injective
  linear map `Φ : ℝ^{nJ} → ℝ^k` with
  `cuspidalDatumCentreProjection d (cuspidalDatumHeight d hd g) = Φ (hK.mellinHeightCoordinates eJ g)`
  for every scheme point `g`.
- `cuspidalDatumMellinProfile Φ h₀` (a definition): the profile `v ↦ h₀ (Φ v)` on `ℝ^{nJ}`
  attached to a profile `h₀ : ℝ^k → ℂ` of the projected height vector and a linear map
  `Φ : ℝ^{nJ} → ℝ^k`. `cuspidalDatumMellinProfile_apply` unfolds it.
- `cuspidalDatumMellinProfile_contDiff_hasCompactSupport`: for injective `Φ` and smooth
  compactly supported `h₀`, the profile `cuspidalDatumMellinProfile Φ h₀` is smooth with compact
  support.
- `compactHeightWavePacket_eq_cuspidalDatumPacket`: let `Φ` be injective and linear with
  `cuspidalDatumCentreProjection d (cuspidalDatumHeight d hd (adelicHomeomorph F n g)) =
  Φ (hK.mellinHeightCoordinates eJ g)` for all `g` (as given by
  `exists_cuspidalDatumCoordinates`). Let `φ : AdelicGL F n → ℂ` be such that
  `x ↦ φ (adelicHomeomorph F n x)` is left invariant under
  `parabolicQuotientSubgroup F p iU l` (the group `U(𝔸) M(F)`), and let `h₀` be smooth with
  compact support. Then for every `σ ∈ ℝ^{nJ}` and every scheme point `g` at which the defining
  Eisenstein terms `hK.eisensteinTerm (φ ∘ adelicHomeomorph F n) (eJ σ) g a` are absolutely
  summable over `a ∈ P(F) \ GL_n(F)`,
  `hK.compactHeightWavePacket (φ ∘ adelicHomeomorph F n) eJ σ (cuspidalDatumMellinProfile Φ h₀) g
  = cuspidalDatumPacket d hd φ h₀ (adelicHomeomorph F n g)`.

The module assumes neither that `φ` is a section of the datum nor any convergence of the
Eisenstein terms; the summability is a hypothesis at the point `g`. It does not prove that the
packets are square integrable, nor the Gram formula for them.

## Proofs

**Pairing and Mellin coordinates.** Both sides are linear in `t`; expanding `t` in the standard
basis of `ℝ^m` gives `∑_i t_i ⟨e(δ_i), hK.height g⟩`, which is the inner product of `t` with
the Mellin coordinates.

**Heights.** The height vector of the datum at `adelicHomeomorph F n g` is
`log |det q_j|_𝔸` for the chosen factorization `q κ` of that matrix with `q` block upper
triangular and `κ ∈ standardCompact F n`. `height_blockCharacter` evaluates
`hK.height g χ_j` as `log |det q_j|_𝔸` for any such factorization. For the projection, the
coordinate sum `∑_j (d j + 1)` is `n` (`hd`) and the size of the `j`-th block of `Bd` is
`d j + 1`, so the `j`-th projected coordinate is `H(χ_j) − (n_j / n) ∑_i H(χ_i)` with
`H = hK.height g`, which is `realParameterPairing_relativeBlockParameter`.

**The map `Φ`.** Every `relativeBlockParameter F Bd j` lies in the relative parameter space
(`relativeBlockParameter_mem`), so `exists_eq_of_relativeSplitDual` gives `w_j ∈ ℝ^{nJ}` with
`eJ w_j = relativeBlockParameter F Bd j`. Put `Φ v = (⟪w_j, v⟫)_j`. By the previous paragraph
and `realParameterPairing_eq_inner_mellinHeightCoordinates`, the `j`-th projected coordinate is
`⟨eJ w_j, hK.height g⟩ = ⟪w_j, hK.mellinHeightCoordinates eJ g⟫ = Φ(…)_j`. For injectivity,
let `Φ v = 0` and write `v = xJ b` (`xJ` is surjective). Duality gives
`⟨relativeBlockParameter F Bd j, characterLog F P (relP b)⟩ = ⟪w_j, xJ b⟫ = 0` for every `j`,
where `relP b` is the image of `b` in `P(𝔸)`. Hence `characterLog F P (relP b) = 0`
(`characterLog_relativeParabolicSplitPoint_eq_zero`), and duality with `u = xJ b` gives
`‖xJ b‖² = 0`, so `v = 0`.

**Profile.** `h₀ ∘ Φ` is smooth since `Φ` is a continuous linear map. An injective linear map
of finite-dimensional spaces is a closed embedding
(`LinearMap.isClosedEmbedding_of_injective`), and the composition of a compactly supported
function with a closed embedding has compact support.

**Packets.** The compact-height wave packet is the shifted Eisenstein wave packet with the
Fourier–Laplace coefficient of the profile. Where the Eisenstein terms are absolutely summable it
is the sum over `a ∈ P(F) \ GL_n(F)` of the Mellin-weighted section at `γ_a g`, for the chosen
representatives `γ_a` (`IsIwasawaCompact.shiftedEisensteinWavePacket_eq_tsum_mellinWeightedSection`;
the coefficient is integrable by `IsIwasawaCompact.mellinWeightedSection_compactHeight`).
`IsIwasawaCompact.mellinWeightedSection_compactHeight` also identifies the Mellin-weighted
section at `x` with
`φ(x) · (h₀ ∘ Φ)(hK.mellinHeightCoordinates eJ x)`. The Mellin-weighted section inherits the
left `U(𝔸) M(F)`-invariance of `φ`
(`IsIwasawaCompact.mellinWeightedSection_isLeftInvariantUnder_parabolicQuotient`), hence is
left invariant under the rational points of `P`
(`StandardParabolicFamily.isLeftInvariantUnder_rationalImage_of_le`). The cosets
`P(F) \ GL_n(F)` correspond to the right cosets of the rational block upper triangular matrices
(`parabolicCosetsEquiv`, which is induced by
`RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv`). For a coset `a` the representative of
its image differs from the image of the representative `γ_a` by a rational point `c` of `P`, so
the `a`-th term of the datum packet is the value at `c γ_a g` of `φ · h₀(proj H)`. By the
height comparison this is the Mellin-weighted section at `c γ_a g`, which by the rational
invariance is its value at `γ_a g`. Reindexing the sum along `parabolicCosetsEquiv` gives the
equality.

## Sources

The datum packets model the pseudo-Eisenstein series of C. Mœglin and J.-L. Waldspurger,
*Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989), §II.1
(`moeglin-waldspurger-1989-residual-spectrum`). On printed p. 644 they introduce the space
`𝐈(ρ)` of `K`-finite holomorphic functions `φ : X(M) → I(ρ)` of Paley–Wiener type, and on
p. 645 the map `A : 𝐈(ρ) → L²` obtained from Langlands' lemma 4.6 (ii), which sends `φ` to the
sum over `P(F) \ G(F)` of its inverse Fourier transform. When `φ` is the Fourier–Laplace
transform of a smooth compactly supported function `h` of the height modulo the centre times a
fixed section, the inverse transform is the product of the section with `h` of the projected
height, the summand of `cuspidalDatumPacket`. The identification of these packets with the
compact-height wave packets of the scheme-theoretic standard parabolic family, the Mellin height
coordinates and the map `Φ` belong to the Library formulation.
