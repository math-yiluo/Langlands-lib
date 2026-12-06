# Exchanging the central and orbital integrals at a regular elliptic element

The module `Langlands.BaseChange.EllipticCentralOrbitalFubini` shows that at a regular elliptic
element of `G = GL_n(F)` the central orbital average
`centralOrbitalAverage χ μZ μQ f x = ∫_{G/Z} ∫_Z χ(z) f(z · out q · x · (out q)⁻¹) dμZ dμQ`
(module `Langlands.BaseChange.CentralCharacterTwist`) may be computed with the two integrals in
the other order, and deduces that it is locally constant on the regular elliptic set,
assuming the local constancy of orbital integrals modulo the centre. Here `Z` is the centre of
`G`, `F` is a non-archimedean local field and `out q` is the chosen representative of a coset
`q ∈ G / Z`.

## Statements

General groups:

- `centralConj x : G / Z → G` is conjugation of `x` descended to `G / Z`:
  `centralConj_mk` gives `centralConj x [t] = t x t⁻¹`, `centralConj_eq_out` gives
  `centralConj x q = out q · x · (out q)⁻¹`, and `continuous_centralConj` states continuity for
  a topological group.

For `G = GL_n(F)` with `0 < n`:

- `isCompact_center_determinantOrder_mem`: for a finite set `S ⊆ ℤ`, the central elements
  `z` with `ord_F(det z) ∈ S` form a compact set.
- `exists_isCompact_centralConjugators`: for compact sets `U, K ⊆ G` with `U` consisting of
  regular elliptic elements, there are compact sets `A ⊆ G / Z` and `B ⊆ Z` such that
  `z · (t g t⁻¹) ∈ K` with `g ∈ U`, `t ∈ G`, `z ∈ Z` implies `[t] ∈ A` and `z ∈ B`.
- `centralOrbitalAverage_eq_integral_center`: let `G` carry its Borel σ-algebra and `G / Z` a
  σ-algebra containing the open sets; let `χ` be a character of `Z` continuous as a function
  `Z → ℂ`, `μZ` and `μQ` measures on `Z` and `G / Z` finite on compact sets, `f : G → ℂ`
  continuous with compact support and `x` regular elliptic. Then
  `centralOrbitalAverage χ μZ μQ f x = ∫_Z χ(z) ∫_{G/Z} f(z · out q · x · (out q)⁻¹) dμQ(q) dμZ(z)`.
- `eventually_centralOrbitalAverage_eq`: assume
  `EllipticHeckeOrbitalLocalConstancyStatement` and that `F` has characteristic zero. Let
  `G / Z` carry its Borel σ-algebra, `χ` and `μZ` be as above, and `μQ` be a Haar measure on
  `G / Z`. For every test function `f` (`SchwartzBruhat G`) and every regular elliptic `γ`,
  `centralOrbitalAverage χ μZ μQ f x = centralOrbitalAverage χ μZ μQ f γ` for all `x` in a
  neighbourhood of `γ`.

## Proofs

`centralConj x` is well defined because `(a w) x (a w)⁻¹ = a x a⁻¹` for central `w`
(`conj_mul_center`); it is continuous because `t ↦ t x t⁻¹` is continuous and `G / Z` carries
the quotient topology (`Continuous.quotient_lift`). Since `[out q] = q`, it equals conjugation
by `out q`.

For `isCompact_center_determinantOrder_mem`: every central element is a scalar `a · 1`
(`exists_scalar_of_mem_center`), and `ord(det(a · 1)) = n · ord(a)`
(`determinantOrder_scalar_mul`). If `|s| ≤ M` for `s ∈ S`, then `|ord(a)| ≤ M` because
`n ≥ 1`, so `a = ϖ^j u` with `|j| ≤ M` and `u` a unit of the valuation ring. The set is
therefore contained in the image of the compact set `⋃_{|j| ≤ M} ϖ^j O^×`
(`isCompact_unitGroup`) under the continuous map `a ↦ a · 1`, and it is closed because
`ord ∘ det` is continuous with values in the discrete space `ℤ`.

For `exists_isCompact_centralConjugators`: `ord ∘ det` is continuous to `ℤ`, so it takes
finitely many values on `K` and on `U`. If `z (t g t⁻¹) ∈ K` with `g ∈ U` then
`ord det z = ord det (z t g t⁻¹) − ord det g` lies in the finite set of such differences, and
`B` is the compact set of the previous statement for that finite set. Then
`t g t⁻¹ ∈ K' = {b⁻¹ k : b ∈ B, k ∈ K}`, which is compact, and
`exists_isCompact_ellipticConjugators` (module
`Langlands.JacquetLanglands.EllipticConjugatorCompactness`) applied to `U` and `K'` and to the
conjugator `t⁻¹` gives a compact `C` and a scalar `a` with `a · t⁻¹ ∈ C`. Hence `[t]` lies in
the image `A` of `C` under the continuous map `c ↦ [c⁻¹]`.

For `centralOrbitalAverage_eq_integral_center`: the function
`Φ(q, z) = χ(z) f(z · centralConj x q)` on `G / Z × Z` is continuous, and by the previous
statement (with `U = {x}` and `K` the closed support of `f`) it vanishes off the compact set
`A × B`; `G / Z` is Hausdorff because `Z` is closed (`isClosed_center`). Mathlib's Fubini theorem
for continuous compactly supported functions and measures finite on compact sets
(`integral_integral_swap_of_hasCompactSupport`, which needs no σ-finiteness) exchanges the
integrals, and `χ(z)` is pulled out of the inner integral.

For `eventually_centralOrbitalAverage_eq`: there is a compact open subgroup `K` such that `f`
is bi-invariant under `K` (`Hecke.TestFunction.commonCompactOpenBiInvariance`). The local
constancy statement gives an open neighbourhood `U` of `γ` on which, for every `K`-bi-invariant
compactly supported `φ`, `x ↦ ∫_{G/Z} φ(out q · x · (out q)⁻¹) dμQ` is constant. Each central
translate `φ_z(y) = f(z y)` is `K`-bi-invariant, because `z` commutes with `K`, and compactly
supported. On the neighbourhood `U ∩ E` of `γ`, where `E` is the open set of regular elliptic
elements (`isOpen_regularElliptic`), the previous statement writes the central orbital average
at `x` as `∫_Z χ(z) ∫_{G/Z} φ_z(out q · x · (out q)⁻¹) dμQ dμZ`, and the inner integral does not
change when `x` is replaced by `γ`.

## Sources

Henniart–Lemaire, *Changement de base et induction automorphe pour `GL_n` en caractéristique
non nulle*, Mém. SMF 124 (2011), DOI 10.24033/msmf.436, source ID
`provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`, at `E = F`: I.2.10 (printed pp. 22–23) records the absolute convergence of the double
integral over `G_γ \ G` and the centre, and the resulting exchange
`Λ(f_ω, γ) = ∫_Z ω(z) Λ(f, z γ) dz`. II.4.10 (printed p. 93) uses the compactness of `Z \ G_γ`
at regular elliptic `γ`, which makes orbital integrals modulo the centre finite there. The
proofs here are derived from the compactness of conjugators modulo scalars on the regular
elliptic locus and from Mathlib's Fubini theorem for compactly supported continuous functions.
