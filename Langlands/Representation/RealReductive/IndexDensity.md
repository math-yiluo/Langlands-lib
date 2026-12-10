# The index density of a Hermitian grading

Module `Langlands.Representation.RealReductive.IndexDensity`. Two definitions, no theorems.

## Setting

`R : RealReductiveGroup 𝔸 G` is a linear real reductive group, `K = R.maximalCompact` its
maximal compact subgroup. Its Harish-Chandra pair is `R.harishChandraPair` (module
`Langlands.Representation.RealReductive.Pair`): the complex Lie algebra
`𝔤_ℂ = R.complexLieAlgebra`, the group `K`, the subalgebra `𝔨_ℂ = R.kAlgebra`, the adjoint
action `R.pairAdjoint` and the tangent relation `R.IsPairTangent`. The Harish-Chandra module
`(ρ, dπ)` of a representation (`IsHarishChandraModuleOf`) has exactly the types of a module
over this pair. So the Dolbeault cochains and index of the module
`Langlands.Representation.Archimedean.DolbeaultComplex` apply to it with no further
definition.

A Hermitian grading of `R` is a `HermitianGrading R.harishChandraPair` (module
`Langlands.Representation.Archimedean.HermitianGrading`). It is an element `H` of `𝔤_ℂ`,
fixed by `Ad(K)`, such that `ad H` is diagonalizable with eigenvalues in `{−1, 0, 1}` and
`𝔨_ℂ` is its `0`-eigenspace. So `𝔤_ℂ = 𝔨_ℂ ⊕ 𝔭⁺ ⊕ 𝔭⁻`, where `𝔭^±` is the `±1`-eigenspace
(`Hg.plus`, `Hg.minus`). `Hg.minusAd k` is `Ad(k)` restricted to `𝔭⁻`, a complex linear
endomorphism of `𝔭⁻`.

## `RealReductiveGroup.IsKTypeDifferential`

`R.IsKTypeDifferential σK σ` concerns a representation `σK : Representation ℂ K E` and a
Lie algebra map `σ : 𝔨_ℂ → End E`, where `𝔨_ℂ` is `R.harishChandraPair.kAlgebra`. It holds
when:

- for every `e ∈ E` and every linear functional `ℓ` on `E`, `k ↦ ℓ(σ_K(k) e)` is
  continuous on `K`;
- for every curve `γ : ℝ → K` and `X ∈ 𝔨_ℂ` with `R.IsPairTangent γ X` (`γ(0) = 1` and
  `X = 1 ⊗ Y` with `Y` the derivative of `γ` at `0`), the function `t ↦ ℓ(σ_K(γ(t)) e)`
  has derivative `ℓ(σ(X) e)` at `0`.

These are the conditions of `HarishChandraPair.IsGKModule` (module
`Langlands.Representation.Archimedean.HarishChandraPair`) that involve only `K` and `𝔨_ℂ`. For
finite-dimensional `E` they say that `σ_K` is continuous and that `σ` is its differential.
The Dolbeault cochains `Hg.dolbeaultCochains ρ dπ σK σ q` impose a `K`-condition through
`σK` and a `𝔨`-condition through `σ`. When `σ` is the differential of `σ_K`, the second
follows from the first. Then the cochains are the `K`-maps `Λ^q 𝔭⁻ ⊗ E → V`, which is what
the trace of the index density computes.

## `RealReductiveGroup.indexDensity`

`R.indexDensity Hg σK : G → ℂ` is, at `k ∈ K`,

`φ_E(k) = ∑_{i = 0}^{dim 𝔭⁻} (−1)^i tr(Λ^i Ad(k⁻¹)|_{𝔭⁻} ⊗ σ_K(k⁻¹))`,

the trace on `⋀^i 𝔭⁻ ⊗ E` of `TensorProduct.map (exteriorPower.map i (Hg.minusAd k⁻¹))
(σK k⁻¹)`, and `0` at `g ∉ K`. The value off `K` never enters: the density is used through
`∫_K φ_E(k) π(k) dk`, and the statements that take a function `φ : G → ℂ` on `K` (as
`RegularizedMeasureOrbitalStatement` does) only read `φ` on `K`.

In general `φ_E(k) = ∑_i (−1)^i χ_{Λ^i 𝔭⁻ ⊗ E}(k⁻¹)`, the characters evaluated at `k⁻¹`.
For a continuous finite-dimensional representation `τ` of the compact group `K` with
character `χ_τ`, averaging an inner product over `K` makes `τ` unitary, so
`conj χ_τ(k) = χ_τ(k⁻¹)`. So for continuous `σ_K` (and `Ad` on `𝔭⁻` is continuous),
`φ_E = ∑_i (−1)^i conj χ_{Λ^i 𝔭⁻ ⊗ E}` on `K`. Without continuity the two can differ: for
`K = ℝ/ℤ` and `χ(x mod ℤ) = exp(L(x))` with `L` a `ℚ`-linear map, `L(1) = 0`,
`L(√2) = 1`, the conjugate at `√2 mod ℤ` is `e` and the inverse is `e⁻¹`. The inverse is
the convention under which the trace of `∫_K φ_E(k) π(k) dk` (`dk` of mass one) on an
admissible `π` is `∑_i (−1)^i dim Hom_K(Λ^i 𝔭⁻ ⊗ E, π)`. By Schur orthogonality,
`∫_K conj χ_τ(k) π(k) dk` has trace `dim Hom_K(τ, π)`. Labesse 1991, §2, p. 609, uses the
same convention: `π(conj ϕ) = ∫_K π(k) conj χ(k) dk`.

For finite-dimensional `E`, `∑_i (−1)^i tr Λ^i A = det(1 − A)` and
`tr(A ⊗ B) = tr A · tr B` give `φ_E(k) = tr σ_K(k⁻¹) · det(1 − Ad(k⁻¹) | 𝔭⁻)`. This module
proves nothing. The identity is stated, together with the continuity, the class-function
property and the `K`-finiteness of `φ_E` on `K`, in the design note
`notes/representation/real-reductive-groups-design.md`, item S10.5‴.

## Sources

- J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991),
  607–616, §§1–2, pp. 608–609. There `ϕ_{P,γ}` is the Haar measure of `K` times the
  virtual character `χ_{P,γ} = tr(γ ⊗ ([S⁺] − [S⁻]))`, where `S⁺` and `S⁻` are the two
  half-spin representations of the spin double cover `K̃` of `K` attached to a choice `P_n`
  of positive noncompact roots of a maximal torus `T ⊂ K`, `γ` is a genuine virtual
  representation of `K̃`, and `I(π; P, γ) = tr π(conj ϕ_{P,γ})`. Labesse first displays the
  spin module as an exterior algebra, `S = Λ𝔭⁺ = S⁺ ⊕ S⁻` with `S⁺` and `S⁻` its even and
  odd parts, and then prints the character of the difference (p. 609, before
  Proposition 1): for `t̃ = exp_{K̃} H` in the inverse image `T̃` of `T` in `K̃`,
  `tr S⁺(t̃) − tr S⁻(t̃) = ∏_{α ∈ P_n} (e^{α(H)/2} − e^{−α(H)/2})`. The values are those of
  genuine characters of `K̃`: they change sign with the lift of `t ∈ T`.

  *The labels used here.* The comparison below uses the half-spin labels fixed by the
  printed product. A Hermitian grading forces `rank G = rank K`, and the roots of `T` in
  the grading's `𝔭⁺` are the noncompact roots of a positive system. Take `P_n` to be this
  set, `ρ_n` half their sum and `d = dim 𝔭⁻ = |P_n|`. Let `e^{ρ_n}` be the genuine character
  of `K̃` whose square is the pullback of the character `det(Ad | 𝔭⁺)` of `K` (its weight
  on `T̃` is `ρ_n`). The weights of `T` on `𝔭⁻` are the `−α`, `α ∈ P_n`, so on `T̃`
  `∏_{α ∈ P_n} (e^{α/2} − e^{−α/2}) = e^{ρ_n} ∏_{α ∈ P_n} (1 − e^{−α}) =
  e^{ρ_n} ∑_i (−1)^i ch Λ^i 𝔭⁻`. Every element of `K̃` is conjugate into `T̃`, because
  every element of `K` is conjugate into `T` (`K` is connected in the setting of p. 608).
  Hence `[S⁺] − [S⁻] = e^{ρ_n} · ([Λ^{ev} 𝔭⁻] − [Λ^{odd} 𝔭⁻])` as genuine virtual
  representations of `K̃`, with `Λ 𝔭⁻` pulled back to `K̃`: the printed labels are the even
  and odd exterior degrees of the negative-root polarization `𝔭⁻`, twisted by `e^{ρ_n}`. With
  the genuine coefficient `γ = E ⊗ e^{−ρ_n}`, the product
  `γ ⊗ ([S⁺] − [S⁻]) = ∑_i (−1)^i [Λ^i 𝔭⁻ ⊗ E]` is trivial on the kernel of `K̃ → K` and
  descends to a virtual representation of `K`. So `χ_{P,γ}` is a character of `K`, and, for
  continuous `σ_K`, `conj χ_{P,γ} = φ_E` on `K` and
  `I(π; P_n, E ⊗ e^{−ρ_n}) = tr π(φ_E dk)`, with no sign.

  *The exterior display read with `𝔭⁺`.* If the exterior algebra of Labesse's display is
  read as `Λ` of the grading's `𝔭⁺` (the positive-root space for `P_n`), with the genuine
  twist `S^± = e^{−ρ_n} Λ^{ev/odd} 𝔭⁺`, then on `T̃` the difference is
  `e^{−ρ_n} ∏_{α ∈ P_n} (1 − e^{α}) = (−1)^d ∏_{α ∈ P_n} (e^{α/2} − e^{−α/2})`. The same
  identity follows from `Λ^i 𝔭⁻ ≅ Λ^{d−i} 𝔭⁺ ⊗ Λ^d 𝔭⁻` (the trace form pairs `𝔭⁺` and `𝔭⁻`
  `K`-invariantly, and `Λ^d 𝔭⁻` has weight `−2ρ_n`). So in odd dimension these labels swap
  relative to the printed product, and with them the index carries the factor `(−1)^d`:
  `I(π; P_n, E ⊗ e^{−ρ_n}) = (−1)^d tr π(φ_E dk)`. For the opposite chamber `−P_n` the
  printed product also changes by `(−1)^d`.

  *Check on `U(1, 1)`* (`d = 1`, `𝔭⁺` of weight `z`, `𝔭⁻` of weight `z⁻¹`). The printed
  product is `z^{1/2} − z^{−1/2} = z^{1/2} (1 − z⁻¹)`, the alternating character of
  `Λ 𝔭⁻` times `e^{ρ_n} = z^{1/2}`; at `z = −1` its two lifts give `2i` and `−2i`. For trivial
  `E` and trivial `π`, `γ = z^{−1/2}` gives index `1` with the labels of the printed product,
  which is the Dolbeault index `dim Hom_K(ℂ, ℂ) − dim Hom_K(𝔭⁻, ℂ) = 1 − 0`, and index `−1`
  with the exterior labels of `Λ 𝔭⁺`. Source ID
  `labesse-1991-pseudo-coefficients-tres-cuspidaux`.
- The definition of `IsKTypeDifferential` follows the conditions of a `(𝔤, K)`-module in
  A. W. Knapp, D. A. Vogan, *Cohomological induction and unitary representations*,
  Princeton University Press, 1995, p. 75, (1.86), restricted to `K` and `𝔨`.
