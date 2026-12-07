# Orbital integrals of test functions killing the tempered characters of one central character

Module `Langlands.BaseChange.CentralCharacterOrbitalDensity`, namespace `Langlands.BaseChange`.

Throughout, `F : Type u` is a nonarchimedean local field (`[Field F] [ValuativeRel F]
[TopologicalSpace F] [IsNonarchimedeanLocalField F]`), `0 < n`, `G = GL_n(F) =
GeneralLinear n F` and `Z = Subgroup.center G`. The theorems about `G` take the instances
`[MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
[TotallyDisconnectedSpace G]` as arguments, so that they apply under the local instances of the
Library statements. `d(g) = (determinantOrder F n g).toAdd ∈ ℤ` is the valuation of `det g`.
A character means a homomorphism `Z →* ℂˣ`, a test function a `SchwartzBruhat G`, and the
trace of an admissible `π` at `φ` is `Character.distribution μ π hπ φ`. Orbital integrals are
`orbitalIntegral γ νγ`, with the measure on `G_γ \ G` from `leftQuotientMeasurableSpace`.

## Main results

- `orbitalIntegral_eq_zero_of_temperedTraces` (untwisted tempered density). Let `μ` be a Haar
  measure on `G` and let `φ` be a test function at which the trace of every irreducible
  admissible tempered representation on a complex vector space in `Type uW` vanishes. Then
  `orbitalIntegral γ νγ φ = 0` for every regular semisimple `γ`, every right-invariant Haar
  measure `μγ` on `glCentralizer γ` and every `νγ` with `IsCompatible (glCentralizer γ) μ μγ νγ`.
  This is Arthur–Clozel 1989, Chapter 1, Proposition 2.7, at `E = F`, `σ = 1`, and Kazhdan
  1986, Theorem 0, (d) ⇒ (b), without the hypothesis that the centre is compact.

- `centralAverage_orbitalIntegral_eq_zero_of_temperedTraces` (density with a fixed central
  character). Let `F` have characteristic zero and let `χ` be a character with open kernel
  and `‖χ z‖ = 1` for all `z`. Let `φ` be a test function at which the trace of every
  irreducible admissible tempered representation (carrier in `Type uW`) with
  `HasCentralCharacterRep π χ` vanishes. Then for every Haar measure `μZ` on `Z` and every
  `γ`, `μγ`, `νγ` as above,

  `∫ z, χ(z) * orbitalIntegral γ νγ (fun x => φ (z * x)) ∂μZ = 0`.

  By Fubini the left side is the orbital integral at `γ` of the central average
  `φ^χ(x) = ∫_Z χ(z) φ(z x) dμZ(z)`, a function in `C^∞_c(G, χ)` whose traces are those of
  `φ`. The theorem is therefore Henniart–Lemaire 2011, II.5.14, Proposition 1 (2), at
  `E = F`, `σ = 1`, applied to `φ^χ`; this module states it for the `χ`-weighted central
  average of the orbital integrals of a compactly supported `φ`, and does not form `φ^χ`.

- `centralAverage_orbitalIntegral_eq_of_temperedTraces`. If two test functions `φ₁`, `φ₂` have
  the same traces at every irreducible admissible tempered representation with central
  character `χ`, their `χ`-weighted central averages of orbital integrals agree at every
  regular semisimple `γ`. For two pseudo-coefficients of a discrete series representation this
  is Henniart–Lemaire 2011, II.5.14, Corollaire 1 (second assertion), at `σ = 1`.

- `integrable_centralAverage_orbitalIntegral`: for `χ` with open kernel, the function
  `z ↦ χ(z) · orbitalIntegral γ νγ (φ(z ·))` is `μZ`-integrable at every regular semisimple
  `γ`, for every measure `νγ` that is finite on compacts.

## Proof

Henniart–Lemaire prove II.5.14, Proposition 1 (2), by a global argument. The proof here is
local: it reduces the fixed-central-character statement to the untwisted density theorem by
folding the central average into one test function and by twisting tempered representations
by unramified unitary characters. The folding and twisting tools are those of the module
`Langlands.BaseChange.TwistedCharacter.CentralFolding`.

### Untwisted density

`orbitalIntegral_eq_zero_of_twist_eq_id` (module
`Langlands.BaseChange.ProperInducedVanishingOrbitalUntwisted`) reduces the orbital integral to
the σ-orbital integrals of `twistedTemperedOrbitalDensity` (module
`Langlands.BaseChange.TwistedTemperedOrbitalDensity`) at `E = F`, `σ = 1`, `l = 1`; there
σ-regularity is regular semisimplicity (`isSigmaRegular_one_one_iff`). The hypothesis of
`twistedTemperedOrbitalDensity` concerns the twisted traces `tr(π(φ) ∘ A)` for the
intertwiners `A` of `π` with `π ∘ σ = π`. By Schur's lemma
(`exists_twistedDistribution_eq_smul_of_equiv`) each is a scalar multiple of the twisted trace
for the intertwiner `sigmaIntertwinerOne`, which is the identity, so it is a multiple of the
ordinary trace `Character.distribution μ π hπ φ = 0`. The proof first writes `n = r + 1` and
replaces the given σ-algebra by the Borel σ-algebra, which it equals.

### The determinant degree on the centre (section `Degree`)

Every central element is a scalar `a · 1` (`exists_scalar_of_mem_center`), of degree
`d(a · 1) = n · v(a)` (`determinantOrder_toAdd_scalar`). Hence `n` divides the degree of every
central element (`dvd_determinantOrder_toAdd_center`), the scalar of a uniformizer has degree
`n` (`exists_center_determinantOrder_toAdd_eq`), and the central elements of degree `0` are
the scalars of the units of the valuation ring, a compact set
(`isCompact_center_determinantOrder_eq_zero`). `d` is locally constant
(`isLocallyConstant_determinantOrder_toAdd`), a class function
(`determinantOrder_toAdd_conj`) and a homomorphism (`determinantOrder_toAdd_mul`).

### Functions on an abelian group invariant under a finite-index subgroup of the degree-zero part

Sections `CosetSum` and `CosetIntegral` work in a commutative group `C` with a homomorphism
`D : C → ℤ` with values in `nℤ`, an element `ϖ` with `D ϖ = n`, and a subgroup `U` of finite
index of `C⁰ = ker D`. Let `g : C → ℂ` be invariant under right translation by `U` and vanish
at `z` unless `D z + j` lies in a finite set `s`.

- `eq_sum_indicator_of_invariant`: `g` is the finite sum, over representatives `u` of
  `C⁰ / U` (`quotientRepresentatives`) and over `k ∈ s` with `k ≡ j (mod n)`, of the value
  `g(u ϖ^{(k-j)/n})` times the indicator of the coset `u ϖ^{(k-j)/n} U`. Each `z` lies in
  exactly one of these cosets: write `D z = n a`, then `z ϖ^{-a} ∈ C⁰` lies in `u U` for one
  representative `u`, and `k = j + n a`; if `D z + j ∉ s` both sides vanish.
- `integrable_and_integral_eq_of_invariant`: if moreover `U` is open with `μ(U) < ∞` for a
  left-invariant measure `μ`, then `g` is integrable and
  `∫ g dμ = μ(U) · ∑_u ∑_{k ≡ j} g(u ϖ^{(k-j)/n})`, since every coset has measure `μ(U)`.

### Central averages as orbital integrals of a central fold (section `Fold`)

`integrable_orbitFunction` shows that the orbital integrand at a regular semisimple `γ` of a
continuous compactly supported function is continuous with compact support on `G_γ \ G`
(`regularSemisimpleOrbitFunction_eq_comp`, `hasCompactSupport_regularSemisimpleOrbitFunction`,
module `Langlands.BaseChange.RegularSemisimpleOrbit`), hence integrable for every measure
finite on compacts. `orbitalIntegral_translate_sub` gives the additivity of orbital integrals
of translates.

`integrable_and_integral_centralAverage_eq_centralFold` (Lemma B). Let `Z⁰ = {z ∈ Z : d z = 0}`
and let `U ≤ Z⁰` be an open subgroup of finite index on which `χ` is trivial and such that
`φ(u⁻¹ x) = φ(x)` for `u ∈ U`. Let `s` be a finite set of degrees such that the slice
`1_{d = k} φ` (`sliceTest`) vanishes for `k ∉ s`, and let `ϖ ∈ Z` have degree `n`. Then for a
regular semisimple `γ`, the function `g(z) = χ(z) · orbitalIntegral γ νγ (φ(z ·))` on `Z` is
`μZ`-integrable, and

  `∫_Z g dμZ = μZ(U) · orbitalIntegral γ νγ ψ`,

where `ψ = centralFold d _ n Q ϖ χ s (d γ) φ` is the central fold with residue `d γ`:
`ψ = ∑_{u ∈ Q} ∑_{k ∈ s, k ≡ d γ} χ(u ϖ^a) · 1_{d = d γ} · φ(u ϖ^a ·)` with
`a = (k - d γ)/n` and `Q` the representatives of `Z⁰ / U`. Proof: `g` is invariant under `U`
(by the invariance of `φ` and `χ(u) = 1`), and `g(z) = 0` unless `d z + d γ ∈ s`, because the
conjugates of `γ` have degree `d γ` and `φ` vanishes off the degrees in `s`. So
`integrable_and_integral_eq_of_invariant` applies with `D = d|_Z` and `j = d γ`. On the orbit
of `γ` the indicator `1_{d = d γ}` is `1`, so the orbital integral of `ψ` is the same finite
sum of the values `g(u ϖ^a)` (`schwartzBruhat_sum_apply`).

### The central folds have vanishing tempered traces (section `FoldTraces`)

`character_centralFold_eq_zero_of_temperedTraces`. Let `χ` be unitary, let `φ` kill the traces
of the irreducible admissible tempered representations with central character `χ`, and let
`U`, `s`, `ϖ` be as above, with `φ = ∑_{k ∈ s} 1_{d = k} φ`. Then the trace of every
irreducible admissible tempered `π` (with any central character) vanishes at every central
fold `ψ_j` of `φ`. Suppose instead that `Θ_π(ψ_j) ≠ 0`. Temperedness gives `π` a unitary
central character `ω` with open kernel. `centralFold_consequences` then gives `ω = χ` on `Z⁰`
and, for every `x ≠ 0` with `xⁿ = χ(ϖ) ω(ϖ)⁻¹`, `∑_{k ∈ s, k ≡ j} x^k Θ_π(1_{d = k} φ) ≠ 0`.
Take such an `x`; it has absolute value `1`. `exists_rootOfUnity_twist_sum_ne_zero` (discrete
Fourier inversion over `ℤ/n`) gives `t = x ζ^{-m}`, `ζ = e^{2πi/n}`, with
`∑_{k ∈ s} t^k Θ_π(1_{d = k} φ) ≠ 0`; again `|t| = 1` and `tⁿ = χ(ϖ) ω(ϖ)⁻¹`. Let
`η(g) = t^{d g}`, a unitary character of `G` with open kernel (`isOpen_ker_of_degree`). The
twist `π ⊗ η` is admissible (`isAdmissible_twist_iff`), irreducible
(`isIrreducible_twist_iff`), tempered (`isTemperedModCenter_unitaryTwist`) and has central
character `χ` (`hasCentralCharacterRep_twist_of_degree`, from `ω = χ` on `Z⁰` and
`η(ϖ) = tⁿ`). Its trace at `φ` is `∑_{k ∈ s} t^k Θ_π(1_{d = k} φ) ≠ 0`
(`twistedDistribution_twist_ne_zero_of_degree`), against the hypothesis on `φ`.

### Density with a fixed central character (section `FixedCentralCharacter`)

- `exists_foldingSubgroup`: `U = K₀ ∩ ker χ ∩ Z⁰`, with `K₀` an open subgroup of `G` under
  whose left translations `φ` is invariant (`exists_openSubgroup_leftTranslate_eq`). It is
  open, and of finite index in the compact group `Z⁰` (`Subgroup.quotient_finite_of_isOpen`).
- `exists_centralAverage_eq_centralFold` assembles the folding data: `U` as above, `s` from
  `exists_finset_sliceTest` (module `Langlands.BaseChange.TwistedCharacter.CentralSlices`),
  `ϖ` from `exists_center_determinantOrder_toAdd_eq`, and `μZ(U) ≤ μZ(Z⁰) < ∞` by compactness;
  then it applies Lemma B. `integrable_centralAverage_orbitalIntegral` is its integrability
  part.
- `centralAverage_orbitalIntegral_eq_zero_of_temperedTraces`: by Lemma B the central average
  is `μZ(U) · orbitalIntegral γ νγ ψ` for the fold `ψ` with residue `d γ`. All tempered traces
  of `ψ` vanish (`character_centralFold_eq_zero_of_temperedTraces`), so its orbital integral
  at `γ` vanishes by `orbitalIntegral_eq_zero_of_temperedTraces`. The compatible quotient
  measure `νγ` is regular (`IsCompatible.regular`), hence finite on compacts.
- `centralAverage_orbitalIntegral_eq_of_temperedTraces` applies the previous theorem to
  `φ₁ - φ₂` and splits the central average by `orbitalIntegral_translate_sub` and the
  integrability above.

## Sources

- Guy Henniart and Bertrand Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle*, Mém. Soc. Math. Fr. 124 (2011). Retained source
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61` (PDF page =
  printed page + 8). II.5.14, Proposition 1 (printed p. 114): for a unitary character `χ` and
  `φ ∈ C^∞_c(G(E), χ)` whose twisted traces vanish at the tempered representations with
  central character `χ`, the σ-orbital integrals `Λ(φ, δ)` vanish at the σ-regular `δ`;
  Corollaire 1 (printed p. 115): two pseudo-coefficients have the same orbital integrals.
- James Arthur and Laurent Clozel, *Simple algebras, base change, and the advanced theory of
  the trace formula*, Ann. of Math. Stud. 120 (1989). Source
  `arthur-clozel-1989-base-change`. Chapter 1, Proposition 2.7: twisted tempered density, the
  source of `twistedTemperedOrbitalDensity`.
- David Kazhdan, *Cuspidal geometry of p-adic groups*, J. Analyse Math. 47 (1986), 1–36.
  Source `kazhdan-1986-cuspidal-geometry` (PDF page = printed page). Theorem 0 (printed p. 2):
  for a group with compact centre, a test function at which every tempered trace vanishes has
  vanishing regular orbital integrals.
