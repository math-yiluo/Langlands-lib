# Folding a test function along central translates

Module `Langlands.BaseChange.TwistedCharacter.CentralFolding`, namespace `Langlands.BaseChange`.
These are the local steps of `Langlands.TraceFormula.sigmaEllipticTwistedTraceCentralCharacterReduction`,
stated for an abstract group `G`. Throughout:

- `d : G → ℤ` is locally constant with `d (z x) = d z + d x` for central `z`;
- `ϖ` is central with `d ϖ = n`, where `n > 0`;
- `Z₀ ⊂ Z(G)` consists of central elements of degree zero, and `U ≤ Z₀` has finite index.

## Discrete Fourier inversion over `ℤ / n`

- `sum_range_sum_filter_emod`: summing over the classes `k ≡ j (mod n)` for `j = 0, …, n-1` gives the
  sum over all of `s`.
- `sum_range_zpow_pow_eq`: `∑_{m < n} (ζ^a)^m` equals `n` if `n ∣ a` and `0` otherwise, for a
  primitive `n`-th root of unity `ζ`. The second case is `geom_sum_eq`.
- `exists_rootOfUnity_twist_sum_ne_zero`: suppose `∑_{k ∈ s, k ≡ j} x^k c_k ≠ 0`. Then
  `∑_{k ∈ s} (x ζ^{-m})^k c_k ≠ 0` for some `m < n`. The proof multiplies the `m`-th sum by
  `(ζ^m)^j` and sums over `m`. The geometric sums give `n · ∑_{k ≡ j} x^k c_k ≠ 0`, so one of the
  `n` sums is nonzero.

## The central fold

- `apply_zpow_of_central_add`: `d (z^a) = a · d z` for central `z` and `a ∈ ℤ`.
- `centralFold d hd n Q ϖ χ s j φ` is the test function
  `∑_{u ∈ Q} ∑_{k ∈ s, k ≡ j} χ(u ϖ^{(k-j)/n}) · 1_{d = j} · φ(u ϖ^{(k-j)/n} ·)`.
- `twistedDistribution_centralFold`: let `ρ` have central character `ω`, and suppose `d = 0` on `Q`.
  The twisted trace of the fold is then
  `∑_{u ∈ Q} ∑_{k ∈ s, k ≡ j} χ(u ϖ^a) ω((u ϖ^a)⁻¹) · tr (ρ(1_{d = k} φ) ∘ A)` with
  `a = (k-j)/n`. Each term comes from `sliceTest_leftTranslate` and
  `twistedDistribution_leftTranslate_of_hasCentralCharacterRep`. The degree of `u ϖ^a` is `k - j`,
  so the slice `j` of the translate is the translate of the slice `k`.

## Orthogonality on a finite quotient

- `quotientRepresentatives Z₀ U` is a finite set of representatives in `C` of `Z₀ / U`, formed with
  `Quotient.out`. Its elements lie in `Z₀` (`mem_of_mem_quotientRepresentatives`), and it is nonempty
  (`quotientRepresentatives_nonempty`).
- `sum_quotientRepresentatives_eq_zero`: let `U` be normal in `Z₀`. If a character `λ` is trivial on
  `U` but not on `Z₀`, then `∑_{u} λ(u) = 0` over the representatives. The proof passes to the
  character of the finite group `Z₀ / U` (`QuotientGroup.lift`) and applies Mathlib's
  `sum_hom_units_eq_zero`.

## Selection

- `exists_twistedDistribution_centralFold_ne_zero`: let `τ` have central character `χ` and
  `tr (τ(φ) ∘ A) ≠ 0`. Then some fold with `j < n` has nonzero twisted trace on `τ`. For `ω = χ`
  every coefficient is `1`, so the trace of the fold with residue `j` is
  `|Q| · ∑_{k ≡ j} tr (τ(1_{d = k} φ) ∘ A)`. Summed over `j`, these give `|Q| · tr (τ(φ) ∘ A)`.
- `centralFold_consequences`: let `π` have central character `ω`. Suppose `χ` is trivial on `U`, `φ`
  is invariant under left translation by `U`, and the fold with residue `j` has nonzero twisted trace
  on `π`. Then:
  - `ω = χ` on `Z₀`;
  - for every `x ≠ 0` with `xⁿ = χ(ϖ) ω(ϖ)⁻¹`, the sum `∑_{k ≡ j} x^k tr (π(1_{d = k} φ) ∘ A)` is
    nonzero.

  The proof has three steps.
  1. `ω` is trivial on `U`. Otherwise every slice of `φ`, being `U`-invariant, would have twisted
     trace zero.
  2. With `λ = χ ω⁻¹`, the trace of the fold factors as
     `(∑_{u ∈ Q} λ(u)) · ∑_{k ≡ j} λ(ϖ)^{(k-j)/n} tr (π(1_{d = k} φ) ∘ A)`. Orthogonality then forces
     `λ = 1` on `Z₀`.
  3. Finally `x^k = x^j · λ(ϖ)^{(k-j)/n}`.

## The averaging subgroup

- `exists_openSubgroup_leftTranslate_eq`: a test function is invariant under left translation by an
  open subgroup. This is from `Hecke.TestFunction.commonCompactOpenBiInvariance`.
- `exists_openSubgroup_centralCharacter_eq_one`: a central character of a nonzero smooth
  representation is trivial on the central elements of the stabilizer of a nonzero vector.
- `exists_averagingSubgroup`: suppose `Z₀ = {d = 0}` is compact. Then there is `U ≤ Z₀` of finite
  index on which `χ` is trivial and under whose left translations `φ` is invariant. `U` is the
  intersection with `Z₀` of the central elements of the two open subgroups above. It is open in `Z₀`,
  and an open subgroup of a compact group has finite index (`Subgroup.quotient_finite_of_isOpen`).

## Twists by powers of the degree

- `isOpen_ker_of_degree`: a character `η(g) = t^{d g}` has open kernel, since `d` is locally constant.
- `hasCentralCharacterRep_twist_of_degree`: suppose
  - `π` has central character `ω`, with `ω = χ` on `Z₀`;
  - every central degree is divisible by `n`;
  - `η(g) = t^{d g}` with `tⁿ = χ(ϖ) ω(ϖ)⁻¹`.

  Then `π ⊗ η` has central character `χ`. Write a central `z` as `z₁ ϖ^k` with `d z₁ = 0`. Then
  `η(z) ω(z) = (χ(ϖ) ω(ϖ)⁻¹)^k χ(z₁) ω(ϖ)^k = χ(z)`.
- `twistedDistribution_twist_ne_zero_of_degree`: if `η(g) = t^{d g}`, the twisted trace of `π ⊗ η`
  at `φ` is `∑_{k ∈ s} t^k tr (π(1_{d = k} φ) ∘ A)`. Hence it is nonzero when that sum is. The proof
  uses the Library's `twistedDistribution_twist_eq_comp` and `apply_multiplyTest_eq_sum_slice`.

## Provenance

These internal lemmas implement finite central averaging, character orthogonality, and the Fourier
selection of an unramified twist in the central-character reduction
(`Langlands.TraceFormula.SigmaEllipticTwistedTraceCentralCharacterReduction`). The averaging over a
finite quotient of the compact part of the centre selects the central character on units. The
unramified twists `|det|^{s}` together with the Fourier inversion over `ℤ / n` adjust it at a
uniformizer. The orthogonality relation is the standard one for characters of finite groups. The
central fold is a finite form of the weighted average `φ ↦ φ_χ`, `φ_χ(δ) = ∫ χ(z) φ(zδ) dz` over the
centre, of Henniart–Lemaire, *Changement de base et induction automorphe pour `GL_n` en
caractéristique non nulle*, Mém. SMF 124 (2011), I.2.10 (printed pp. 22–23) and II.2.6 (printed
p. 66). Unlike `φ_χ`, it is a finite sum, cut off to one slice `d = j`, and stays compactly
supported.
