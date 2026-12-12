# Representatives of the classes on a regular twisted norm fibre at the places of `ℚ`

The module `Langlands.Shimura.Unitary.HarrisClozelPlaceRepresentatives` (namespace
`Langlands.Shimura.HarrisClozel`) shows that, for the Harris division datum `D` and a unit `δ`
of `A` with regular twisted norm `a`, the local sets of classes indexed by the
`ConjugacyRepresentatives` arguments of `IsPlaceStableFibreMatching` (module
`HarrisClozelPlaceStableFibreMatching`) have systems of representatives at every place `v` of
`ℚ`:

- the twisted classes of the local fibre `placeTwistedFibre D a v`, the points `y` of
  `G_ℚ(ℚ_v)` with `y θ_v(y) = 1 ⊗ a`;
- for unitary `a`, the conjugacy classes of `placeUnitaryStableSet D a v`, the points of
  `G₀(ℚ_v)` whose image in `G_ℚ(ℚ_v)` is conjugate to `1 ⊗ a`.

## Setting

`D : CentralSimpleUnitaryData E F A n` is the Harris division datum: `E` totally real, `F / E`
a totally complex quadratic extension, `A` a central division algebra over `F` with the
involution `D.involution` of the second kind; the results at the places of `ℚ` also assume
`A` finite dimensional over `E`. `G_ℚ = divisionRationalGroup D` is the group scheme over `ℚ` of
units of `A`, with the twist `divisionRationalLocalTwist D v` at a place `v`, and
`G₀ = D.rationalUnitaryGroupScheme` its unitary group, embedded by `unitaryDivisionInclusion D`.
`δ ∈ Aˣ` has twisted norm `a = D.involution.twistedNorm δ`, assumed regular
(`Fact (JacquetLanglands.IsRegular F A a)`), and unitary where stated. At the infinite place
the archimedean charts `C : HarrisSignatureCharts D.toSecondKindInvolution n Φ` of the Library
(module `Shimura/Unitary/HarrisLevels`) are used: for each real place `τ` of `E` an
`ℝ`-algebra isomorphism `C.equiv τ : ℝ ⊗_{E,τ} A ≃ M_n(ℂ)` carrying the involution to the
signature involution of the factor at `τ`.

## Group-theoretic results

- `subgroupMulEquivOfMem e h : K ≃* K₂`: for a group isomorphism `e : G ≃* G₂` and subgroups
  `K`, `K₂` with `x ∈ K ↔ e x ∈ K₂` for all `x`, the restriction of `e`
  (`subgroupMulEquivOfMem_apply`).
- `nonempty_fibreRepresentatives_of_pi e he hp h`: if `e : G ≃* Π_{i < m} G_i` carries the twist
  `θ` to the product twist `piTwist θ_i` and the point `p` to `P = (P_i)`, and every factor fibre
  `twistedNormFibre (θ_i) (P_i)` has a system of twisted class representatives, then so does
  `twistedNormFibre θ p`.
- `nonempty_stableRepresentatives_of_pi eG eH hje hp h`: if `eG : G ≃* Π_i G_i` and
  `eH : H ≃* Π_i H_i` carry `j : H →* G` to the componentwise `piMapHom j_i` and `p` to `(P_i)`,
  and every `conjugateStableSet (j_i) (P_i)` has a system of conjugacy class representatives, then
  so does `conjugateStableSet j p`.

## Factors

At a finite place `u` of `E`:

- `nonempty_placeFactorFibreRepresentatives D δ u`: the twisted classes of the fibre of
  `1 ⊗ a` for the twist `placeFactorTwist D u` (`x ↦ σ_u(x)⁻¹` on `(E_u ⊗_E A)ˣ`) have a system
  of representatives.
- `nonempty_placeFactorStableRepresentatives D δ ha u`: for unitary `a`, the conjugacy classes of
  the points of the unitary group `U_u` conjugate to `1 ⊗ a` in `(E_u ⊗_E A)ˣ` have a system of
  representatives.

At a real place `τ` of `E`, with the factor `GL_n(ℂ)` (`ClozelRealPlace.ComplexGroup n`), its
involution `realFactorInvolution D C τ` and the point `realFactorPoint D C a τ` of the module
`HarrisClozelRealPlaceCharts`:

- `realChartUnits D C τ : (ℝ ⊗_{E,τ} A)ˣ ≃* GL_n(ℂ)`: the units of `C.equiv τ`, with values in
  the units of the one-factor matrix algebra `Unit → M_n(ℂ)` (`realChartUnits_val`).
- `realChartUnits_twist`: it carries the twist `x ↦ σ_τ(x)⁻¹`, for the scalar extension `σ_τ`
  of `D.involution` to `ℝ` through `τ`, to the twist of the factor (from `C.compatible`).
- `realChartUnits_point`: it carries `1 ⊗ a` to `realFactorPoint D C a τ` (from the module's
  `realFactorsEquiv_point`).
- `realChartUnitary D C τ`: its restriction to the unitary groups of `σ_τ` and of
  `realFactorInvolution D C τ`.
- `nonempty_realFactorFibreRepresentatives D C δ τ` and
  `nonempty_realFactorStableRepresentatives D C δ ha τ`: the twisted classes of the fibre of
  `realFactorPoint D C a τ`, and (for unitary `a`) the conjugacy classes of the points of the
  unitary group of the factor conjugate to it, have systems of representatives.

## Main results

- `nonempty_placeFibreRepresentatives_finite D δ q` and
  `nonempty_placeStableRepresentatives_finite D δ ha q`: at a prime `q`.
- `nonempty_placeFibreRepresentatives_real D C δ` and
  `nonempty_placeStableRepresentatives_real D C δ ha`: at the infinite place.
- `nonempty_placeFibreRepresentatives D C δ v`:
  `Nonempty (ConjugacyRepresentatives (divisionRationalLocalTwist D v) (placeTwistedFibre D a v))`
  for every place `v` of `ℚ`.
- `nonempty_placeStableRepresentatives D C δ ha v`:
  `Nonempty (ConjugacyRepresentatives (MonoidHom.id (G₀(ℚ_v))) (placeUnitaryStableSet D a v))`
  for every place `v` of `ℚ`, for unitary `a`.

The charts `C` enter the statements of the last four results only as an argument used in the
proof.

## Proofs

- The product results build the product system of representatives (`piFibreRepresentatives`,
  `piStableRepresentatives`, module `HarrisClozelProductStableMatching`) and carry it back along
  `e⁻¹` (`mapFibreRepresentatives`, `mapStableRepresentatives`, module
  `HarrisClozelStableMatchingTransport`).
- Factors: the module `HarrisClozelRegularFibreRepresentatives` gives representatives on the
  fibre of `(σ_R).twistedNorm (1 ⊗ δ)` in `(R ⊗_E A)ˣ` for a commutative `E`-algebra `R`,
  provided the squares have finite index in `(K ⊗_E R)ˣ`, `K` the fixed field
  `regularNormFixedField` of the centralizer of `a`; `K` is a number field
  (`NumberField.of_module_finite`). The finiteness is
  `finite_quotient_sq_tensor_adicCompletion` for `R = E_u` and `finite_quotient_sq_tensor_real`
  for `R = ℝ` through `τ` (module `HarrisClozelPlaceSquareClasses`), and the Library's
  `AlgebraInvolution.twistedNorm_baseChange` identifies `(σ_R).twistedNorm (1 ⊗ δ)` with
  `1 ⊗ a`. At a real place the representatives are then carried to `GL_n(ℂ)` along
  `realChartUnits` and `realChartUnitary`.
- At a prime `q` the decomposition is `placeFactorsFinEquiv D q σ` over an enumeration `σ` of the
  places of `E` above `q`, with `placeFactorsFinEquiv_twist`, `placeFactorsFinEquiv_point` and
  `placeFactorsUnitaryEquiv_apply` (module `HarrisClozelRationalPlaceProduct`); at the infinite
  place it is `realFactorsFinEquiv D C s` over an enumeration `s` of the real places of `E`,
  with `realFactorsFinEquiv_twist`, `realFactorsFinEquiv_point` and
  `realFactorsUnitaryEquiv_apply` (module `HarrisClozelRealPlaceCharts`). The infinite places of
  `ℚ` form a subsingleton.

## Origin

Clozel (1991, Section 4.3, printed p. 122 onwards) compares, place by place, finite sums of
twisted orbital integrals over the twisted classes of a regular norm fibre with sums of orbital
integrals over the classes of a stable class of the unitary group; the stable matching of
functions at a place (association (4.15)(i), Section 4.4, printed p. 125) is a statement about
these finite sums. Clozel uses the finiteness of these sets of classes without stating it
separately. This module derives the existence of finite systems of representatives at every
place of `ℚ` from the place decompositions and the finiteness of square classes; the
derivation is internal.
