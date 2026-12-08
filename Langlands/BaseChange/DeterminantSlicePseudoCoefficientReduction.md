# Pseudo-coefficients normalized on determinant slices: a reduction

The module `Langlands.BaseChange.DeterminantSlicePseudoCoefficientReduction` proves that
`DeterminantSlicePseudoCoefficientExistenceStatement` follows from
`CuspidalPseudoCoefficientExistenceStatement` and `DeterminantSliceEllipticNonvanishingStatement`.
A compactly supported pseudo-coefficient `f₀` with clauses (a) and (b) is replaced by a finite
combination `f` of central translates of cut-offs of `f₀`. This `f` is normalized on
determinant slices and keeps (a) and (b). Clause (d) for `f` is the nonvanishing statement.
The construction uses finite sums only: there is no integration over the centre.

Sources: Henniart–Lemaire, *Changement de base et induction automorphe pour GL_n en
caractéristique non nulle*, Mém. SMF 124 (2011), cited as HL, for `E = F` and `σ = 1`: II.5.13
(printed pp. 113–114), II.5.14, Proposition 2 (printed pp. 115–117), and II.6.7 (printed
pp. 123–124); Kazhdan, *Cuspidal geometry of p-adic groups*, J. Analyse Math. 47 (1986),
Theorem K (printed p. 7).

## Statement

`DeterminantSlicePseudoCoefficientNormalizationStatement` starts with a
pseudo-coefficient `f₀` of an irreducible admissible `π` on which the proper
induced characters vanish (`ProperInducedCharactersVanish`). It gives a
determinant-slice-normalized pseudo-coefficient of `π` with the same vanishing
property. Its proof uses the character properties of the compact lift.

`DeterminantSlicePseudoCoefficientReductionStatement.{u, uV}` is the implication

`CuspidalPseudoCoefficientExistenceStatement.{u, uV} →
DeterminantSliceEllipticNonvanishingStatement.{u, uV} →
DeterminantSlicePseudoCoefficientExistenceStatement.{u, uV}`

with the same universe parameters in the premises and in the conclusion: `u` for the field `F`,
and `uV` for the carrier `V` of `π`, the tempered representations in clause (a) and the carrier
`X` in clause (b). The three propositions are in the Library:

- `CuspidalPseudoCoefficientExistenceStatement` (module
  `Langlands.BaseChange.CuspidalPseudoCoefficientExistenceStatement`): for a nonarchimedean
  local field `F` of characteristic zero, `0 < n`, an irreducible admissible square-integrable
  `π` of `GL_n(F)` with central character `χ` and a Haar measure `μ`, some `f₀ ∈ C^∞_c(GL_n(F))`
  is a pseudo-coefficient of `π` (a), has vanishing characters at the proper inductions (b),
  has orbital integrals vanishing off the elliptic set (c), and has nonzero orbital integrals at
  the regular elliptic elements near `1` (d).
- `DeterminantSliceEllipticNonvanishingStatement` (module
  `Langlands.BaseChange.DeterminantSliceEllipticNonvanishing`): in the same setting, every
  `f` with clauses (a), (b) and (n) of the conclusion also has its clause (d).
- `DeterminantSlicePseudoCoefficientExistenceStatement` (module
  `Langlands.BaseChange.DeterminantSlicePseudoCoefficientStatement`): in the same setting,
  some `f ∈ C^∞_c(GL_n(F))` has clauses (a) and (b), is normalized on determinant slices for
  `χ` (n, `IsDeterminantSliceNormalized`), and has clause (d).

The module `Langlands.BaseChange.DeterminantSliceEllipticNonvanishing` states the second premise
and does not prove it; its Markdown explains its origin in HL, II.6.7.

The theorem `determinantSlicePseudoCoefficientReduction` applies
`determinantSlicePseudoCoefficientNormalization` to the pseudo-coefficient
from the first premise and uses the second premise for orbital nonvanishing.

## The proof

Write `G = GL_n(F)`, `Z` for its centre, `v` for the normalized valuation of `F`, and
`O = FML.unitGroup F` for the units of the valuation ring. `L_a h` is the left translate
`x ↦ h(a⁻¹ x)` (`Hecke.TestFunction.leftTranslate`). Fix `π`, `χ` and `μ`, and let `f₀` have
the pseudo-coefficient and proper induced vanishing properties (a) and (b).

1. **An open subgroup.** `π` is irreducible, so `V` is nontrivial. Choose `v ≠ 0` and an open
   subgroup `K_v` fixing `v` (smoothness, `hπ.1`). The Library theorem
   `Hecke.TestFunction.commonCompactOpenBiInvariance` gives a compact open `K ≤ K_v` with
   `f₀` bi-invariant under `K`. For central `z ∈ K`, `v = π(z) v = χ(z) v`, so `χ(z) = 1`.
2. **The lift.** `exists_sliceNormalized_average` (below), applied to `f₀`, `K` and `χ`, gives
   `f` normalized on determinant slices, with two transfer properties.
3. **Clause (a).** For every representation `ρ` with central character `χ`, the character
   `D = Θ_ρ` satisfies `D(L_z h) = χ(z) D(h)` (`distribution_leftTranslate_of_smul`). The first
   transfer property gives `Θ_ρ(f) = Θ_ρ(f₀)`. This holds for `π` and for every tempered `π'`
   of central character `χ`, so clause (a) for `f₀` gives clause (a) for `f`.
4. **Clause (b).** Let `B` have at least two blocks and `Ξ` be irreducible admissible.
   A central `z` acts on `Ind_B(Ξ)` by a scalar `c` (`exists_smul_smoothInduced_center`), so
   the character `D` of `Ind_B(Ξ)` satisfies `D(L_z h) = c D(h)`. The cut-off `f₀^{(j)}` of
   `f₀` to the determinant slice `j` has `D(f₀^{(j)}) = 0`
   (`distribution_smoothInduced_degreeWeight_eq_zero`). The second transfer property gives
   `D(f) = 0`.
5. **Clause (d).** `DeterminantSliceEllipticNonvanishingStatement`, applied to `f` with (a),
   (b) and (n), gives (d).

## The lift

`exists_sliceNormalized_average`: let `0 < n`, `χ` a character of `Z`, `f₀` a test function on
`G` with `f₀(k x) = f₀(x)` for `k` in an open subgroup `K`, and `χ(z) = 1` for central `z ∈ K`.
Then some test function `f` satisfies:

- `IsDeterminantSliceNormalized χ ⇑f`;
- every distribution `D` with `D(L_z h) = χ(z) D(h)` for all central `z` and all `h` has
  `D(f) = D(f₀)`;
- every distribution `D` vanishing at all `L_z f₀^{(j)}`, for central `z` and `j ∈ ℤ`, has
  `D(f) = 0`.

Here `f₀^{(j)} = sliceCut j f₀` is `x ↦ 1[⌊v(det x)/n⌋ = j] · f₀(x)` (`sliceWeight`). Its
construction:

- `H ⊆ O` is the subgroup of units `c` whose scalar matrix lies in `K`. It is open, and `O` is
  compact, so `O/H` is finite (`Subgroup.quotient_finite_of_isOpen`). Put `N = |O/H|`.
- `ϖ` is a uniformizer (`fieldOrderUnits_surjective`). `J` is the finite set of slices met by
  the support of `f₀`; it is finite because `v ∘ det` is locally constant and the support is
  compact.
- For `j ∈ ℤ` and a representative `c` of `q ∈ O/H`, put `z_{j,c} = c ϖ^j · 1`
  (`centralUnitShift`). Then

  `f = N⁻¹ ∑_{j ∈ J} ∑_{q ∈ O/H} χ(z_{j,c_q}) · L_{z_{j,c_q}⁻¹} f₀^{(j)}`.

Since `v(det(z_{j,c} x)) = n j + v(det x)` (`determinantOrder_centralUnitShift_mul`), this is,
pointwise,

`f(x) = 1[0 ≤ v(det x) < n] · N⁻¹ ∑_{j ∈ J} ∑_{q ∈ O/H} χ(z_{j,c_q}) f₀(z_{j,c_q} x)`.

The proof of the three properties:

- **(n1).** A central `z` with `|det z| = 1` is `b · 1` with `b ∈ O`. Then `v(det(z g)) =
  v(det g)`. The summand `c ↦ χ(c ϖ^j) f₀(c ϖ^j g)` is invariant under `c ↦ c h` for `h ∈ H`:
  `χ` is trivial on `h · 1 ∈ K`, and `f₀` is left `K`-invariant. Reindexing the sum over `O/H`
  by `q ↦ q b` (`sum_quotient_out_mul`) gives `f(z g) = χ(z)⁻¹ f(g)`.
- **(n2).** If `f(g) ≠ 0` then `0 ≤ v(det g) < n`. If moreover `z = b · 1` has
  `v(det(z g)) = n v(b) + v(det g) = 0`, then `v(b) = 0` and `v(det g) = 0`.
- **First transfer.** Each term has `D(χ(z) L_{z⁻¹} f₀^{(j)}) = χ(z) χ(z⁻¹) D(f₀^{(j)}) =
  D(f₀^{(j)})`. Summing over `O/H` gives `N · D(f₀^{(j)})`. The slices `j ∈ J` cover the support
  of `f₀`, so `∑_{j ∈ J} f₀^{(j)} = f₀` (`sum_sliceCut`) and `D(f) = D(f₀)`.
- **Second transfer.** `f` is a linear combination of the `L_z f₀^{(j)}`.

On the slice `0 ≤ v(det x) < n`, `f₀(z_{j,c} x) ≠ 0` forces `j ∈ J`, so the sum over `J` is a
sum over all `j ∈ ℤ`. Hence `f = 1_Ω · N⁻¹ ∑_{z ∈ Z / Z_H} χ(z) f₀(z ·)`, with
`Ω = {0 ≤ v(det g) < n}` and `Z_H` the scalars of `H`. In terms of Haar measure on `Z`, this is
`1_Ω · f₀^χ / vol(Z ∩ GL_n(O_F))`, where `f₀^χ(x) = ∫_Z χ(z) f₀(z x) dz` is the central average.
That is the lift `β · φ₀` of the pseudo-coefficient `φ₀ = f₀^χ ∈ C^∞_c(G, χ)` of HL, II.5.13,
described in the Markdown of `DeterminantSlicePseudoCoefficientStatement`. The Lean proof does
not use this identification; it proves the three properties from the finite formula directly.

## The vanishing at slice cut-offs

`distribution_smoothInduced_degreeWeight_eq_zero`: let `Ξ` be irreducible admissible on `X`.
Suppose the characters of all admissible inductions `Ind_B(Ξ')`, for irreducible admissible
`Ξ'` on `X`, vanish at `f₀`. Then the character of `Ind_B(Ξ)` vanishes at `w(v(det g)) · f₀` for
every weight `w : ℤ → ℂ`. Two steps:

- `distribution_degreeWeight_eq_zero`: let `p : G →* Multiplicative ℤ` be locally constant.
  A distribution vanishing at `ψ(p(g)) · f₀` for every character `ψ` of `ℤ` vanishes at
  `w(p(g)) · f₀`. The support of `f₀` meets finitely many degrees `k`. For one degree `m`,
  choose `N` larger than every `|k - m|`. Then `1[k = m] = N⁻¹ ∑_η η(k - m)` on these degrees,
  the sum running over the additive characters of `ZMod N` (`AddChar.sum_apply_eq_ite`).
  Each `η` defines a character `zmodCharacter N η` of `ℤ`, and `w(p)` is a finite combination of
  the indicators.
- `distribution_induced_characterMultiplyTest`: let `ψ` be a smooth character of `G` whose
  restriction to `P` is `η ∘ p`. Multiplying tests by `ψ` turns the character of
  `Ind_P(Ξ ∘ p)` into the character of `Ind_P((Ξ ⊗ η) ∘ p)`. It combines
  `twistedDistribution_twist_eq_comp` (identity twist) with
  `Induction.smoothInductionTwistEquiv`. For `ψ = ψ₀ ∘ v ∘ det`, the determinant of a block
  upper triangular matrix equals that of its Levi part (`determinant_blockParabolic`), so `η` is
  `ψ₀ ∘ v ∘ det` on the Levi product. The twist `Ξ ⊗ η` is irreducible admissible
  (`isAdmissible_twist_iff`, `isIrreducible_twist_iff`), so the hypothesis applies to it.

## Other auxiliary results

- `distribution_leftTranslate_of_smul`: if `a` acts on an admissible `ρ` by the scalar `c`, then
  `Θ_ρ(L_a h) = c Θ_ρ(h)`. The integrated action of `L_a h` is `ρ(a) ∘ ρ(h)`
  (`Hecke.integratedAction_leftTranslate`).
- `exists_smul_smoothInduced_center`: a central `z` of `G` acts by a scalar on
  `Ind_B(Ξ)`, for irreducible admissible `Ξ`. Its image in the centre of the Levi product
  (`B.centerToLeviCenter`) acts on `Ξ` by an intertwining operator, which is a scalar by
  `admissibleSchur_scalarEndomorphism`. Then `Induction.smoothInduced_central_apply` gives the
  action on the induction.
- `isLocallyConstant_determinantOrder`, `degreeWeight`, `testEval`, `sliceWeight_add_mul`,
  `determinantNorm_eq_one_iff` (`|det g| = 1` iff `v(det g) = 0`), `fieldOrderUnits_unitGroup`
  and `centralUnitShift_mul`: small lemmas used above.

## Sources

- Guy Henniart and Bertrand Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle*, Mém. Soc. Math. Fr. 124 (2011). Retained source
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`, SHA-256
  `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0` (PDF page = printed
  page + 8). II.5.13 (printed pp. 113–114): pseudo-coefficients in `C^∞_c(G, χ)`; II.5.14,
  Proposition 2 (printed pp. 115–117): their characters at proper inductions and their orbital
  integrals; II.6.7 (printed pp. 123–124): nonvanishing near `1`.
- David Kazhdan, *Cuspidal geometry of p-adic groups*, J. Analyse Math. 47 (1986). Retained
  source `kazhdan-1986-cuspidal-geometry`, SHA-256
  `06821a391bee5ae07e42cd1c5dfacb0a040f1e6bf0a636c88401309a35b3a886`. Theorem K (printed
  p. 7): pseudo-coefficients of square-integrable representations.

The passage from `f₀` to a function normalized on determinant slices is not in these sources
in this form. HL and Kazhdan work with functions compactly supported modulo the centre. The
finite-sum lift above is derived for the Library's compactly supported test functions.
