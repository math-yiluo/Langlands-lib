# Integral points of a regular norm fibre at almost all places

The module `Langlands.Shimura.Unitary.HarrisClozelPlaceIntegralFibre` fixes a regular unitary
unit `a` of the division algebra `A`. It proves three conditions at all but finitely many finite
places `q` of `ℚ`. Any two integral points of the local twisted norm fibre over `1 ⊗ a` are
twisted conjugate by an integral unit. Any two integral points of the corresponding unitary set
are conjugate by an integral unitary element. The coset condition for ordinary conjugacy holds at
`1 ⊗ a`. The module does not prove that these intersections are nonempty, so it bounds the number
of integral classes on each side by one. The three conditions are packaged as the predicate
`IsPlaceIntegralFibre`. The proofs rest on two lemmas about an algebra with involution
and a finite integral subalgebra over a complete local ring, and on their versions in the `p`-adic
matrix charts.

## Setting

Algebra with involution (namespace `Langlands.Shimura.AlgebraInvolution`):

- `σ : AlgebraInvolution k A` is an involution of the `k`-algebra `A`. `σ.unitary` is the group of
  units `g` with `g σ(g) = 1`. `σ.inverseUnits y = σ(y⁻¹) = σ(y)⁻¹` and
  `σ.twistedNorm y = y σ(y)⁻¹` (module `UnitaryTwistedNorm`).
- `O` is a complete noetherian local ring with finite residue field and `R` is a subalgebra of
  `A` over `O` that is finite as an `O`-module. `subalgebraUnits R` is the group of units `y` of
  `A` with `y, y⁻¹ ∈ R`, and `subalgebraCentralizer R g` is the set of elements of `R` commuting
  with `g` (module `UnitarySubalgebraCoset`).
- `IsTwistedCosetCondition θ δ K` says that every `x` with `x⁻¹ δ θ(x) ∈ K` is `c k` with `c` in
  the twisted centralizer of `δ` and `k ∈ K`. For `θ = MonoidHom.id` it concerns ordinary
  conjugation and the ordinary centralizer.

Matrix charts at a prime (namespace `Langlands.Shimura.KottwitzUnramified.PadicCharts`):

- `K` is a CM field with totally real subfield `E`, `σ : SecondKindInvolution E K A`, and
  `φ : PlaceCharts K A (rationalPrimePlace p) n` are matrix charts at the places `w ∣ p` of `K`.
  `M = MatrixProduct K (rationalPrimePlace p) n = ∏_{w ∣ p} M_n(K_w)`, and
  `ρ = padicMatrixInvolution σ φ` is the involution of `M` transported from `σ`.
- `integralMatrixOrder p K n = ∏_{w ∣ p} M_n(O_w)`, and `integralMatrixUnits p K n` is its group of
  units `∏_{w ∣ p} GL_n(O_w)`. `IsIntegralRegular g` says that every component of `g` lies in
  `GL_n(O_w)` with characteristic polynomial separable over `O_w`.
- The fixed-place hypothesis `hfixed` asks that every place `w ∣ p` fixed by complex conjugation
  carries an integral `a ∈ O_w` with `a - ā` a unit. The Library theorem
  `hasFixedPlaceUnitDifference_of_isUnramifiedAt` gives it when `K` is unramified at `p`.

Places of `ℚ` (namespace `Langlands.Shimura.HarrisClozel`):

- `D : CentralSimpleUnitaryData E F A n`: `F/E` is a CM extension and `A` is a central division
  algebra over `F` with the involution `D.involution` of the second kind.
  `a ∈ D.involution.unitary` says that `σ(a) a = 1`. `JacquetLanglands.IsRegular F A a` says that
  the reduced characteristic polynomial of `a` is separable.
- `G_ℚ = divisionRationalGroup D` has points the units of `R ⊗_ℚ A`. `G₀ = D.rationalUnitaryGroupScheme`
  is the unitary group, with the closed embedding
  `ι = affinePointsTarget (unitaryDivisionInclusion D)` of its points into `G_ℚ`.
- At a place `q`, `θ_q = divisionRationalLocalTwist D q` is `x ↦ σ(x)⁻¹` in the coordinates
  `ℚ_q ⊗_ℚ A`, and `divisionRationalLocalPoint D q a` is the point `1 ⊗ a`.
  `divisionGoodLevels D q` is the good level `K_q` of `G_ℚ(ℚ_q)`, and `unitaryGoodLevels D q` is the
  good level `K₀,q` of `G₀(ℚ_q)`, the preimage of `K_q` under `ι`.
- `placeTwistedFibre D a q` is the set of `y ∈ G_ℚ(ℚ_q)` with `y θ_q(y) = 1 ⊗ a`.
  `placeUnitaryStableSet D a q` is the set of `y' ∈ G₀(ℚ_q)` with `ι(y')` conjugate in `G_ℚ(ℚ_q)`
  to `1 ⊗ a` (module `HarrisClozelPlaceStableFibreMatching`).
- At a good place `q = (p)`, `divisionGoodChart D hq` is an unramified chart `c`, and
  `divisionRationalChartUnits D c : G_ℚ(ℚ_p) ≃* ∏_{w ∣ p} GL_n(F_w)` gives the matrix coordinates.

## Definitions

`IsPlaceIntegralFibre D a q`, for `a ∈ Aˣ` and a finite place `q` of `ℚ`, is the conjunction of:

1. `1 ⊗ a ∈ K_q`, and `IsTwistedCosetCondition (MonoidHom.id _) (1 ⊗ a) K_q`: every
   `x ∈ G_ℚ(ℚ_q)` with `x⁻¹ (1 ⊗ a) x ∈ K_q` is `c k` with `c` commuting with `1 ⊗ a` and
   `k ∈ K_q`;
2. for all `y, y' ∈ placeTwistedFibre D a q` with `y, y' ∈ K_q` there is `l ∈ K_q` with
   `l⁻¹ y θ_q(l) = y'`;
3. for all `y₁, y₂ ∈ placeUnitaryStableSet D a q` with `y₁, y₂ ∈ K₀,q` there is `k ∈ K₀,q` with
   `k⁻¹ y₁ k = y₂`.

## Results

Algebra with involution:

- `commute_of_twistedNorm_eq_of_mem_unitary`: if `g ∈ σ.unitary` and `σ.twistedNorm y = g`, then
  `y` commutes with `g`.
- `exists_subalgebraUnits_twistedConj_eq`: let `g ∈ σ.unitary` be such that elements of `R`
  commuting with `g` commute with each other. Suppose `σ` preserves `R`, `σ(a · 1) = c(a) · 1`
  for a ring automorphism `c` of `O`, and some `τ ∈ subalgebraCentralizer R g` has `τ - σ(τ)`
  invertible with inverse `d ∈ R`. If `y, y' ∈ subalgebraUnits R` both have twisted norm `g`, then
  `l⁻¹ y σ(l)⁻¹ = y'` for some `l ∈ subalgebraUnits R`.
- `exists_unitary_subalgebraUnits_conj_eq`: under the same hypotheses for `g₁ ∈ σ.unitary`,
  suppose also `IsTwistedCosetCondition (MonoidHom.id _) g₁ (subalgebraUnits R)`. If
  `g₂ ∈ σ.unitary ∩ subalgebraUnits R` and `x⁻¹ g₁ x = g₂` for some unit `x`, then `k⁻¹ g₁ k = g₂`
  for some `k ∈ σ.unitary ∩ subalgebraUnits R`.

Matrix charts:

- `exists_central_sub_involution_unit σ φ hfixed g`: there are `τ` in
  `subalgebraCentralizer (integralMatrixOrder p K n) g` and `d ∈ integralMatrixOrder p K n` with
  `(τ - ρ(τ)) d = d (τ - ρ(τ)) = 1`.
- `exists_integralMatrixUnits_twistedConj_eq σ φ hstable hfixed hg hreg hy hy' hyN hy'N`: if `ρ`
  preserves `integralMatrixOrder p K n`, `g ∈ ρ.unitary` is integral regular, and
  `y, y' ∈ integralMatrixUnits p K n` both have `ρ`-twisted norm `g`, then `l⁻¹ y ρ(l)⁻¹ = y'` for
  some `l ∈ integralMatrixUnits p K n`.
- `exists_unitary_integralMatrixUnits_conj_eq σ φ hstable hfixed hg₁ hg₂ hreg hg₂R hx`: if `ρ`
  preserves the integral order, `g₁, g₂ ∈ ρ.unitary`, `g₁` is integral regular,
  `g₂ ∈ integralMatrixUnits p K n` and `x⁻¹ g₁ x = g₂`, then `k⁻¹ g₁ k = g₂` for some
  `k ∈ ρ.unitary ∩ integralMatrixUnits p K n`.

Places of `ℚ`:

- `isIntegralRegular_divisionRationalChartUnits_conj D c a g hmem hr0 hrq`: let `r` be the
  resultant of the reduced characteristic polynomial `P` of `a` and its derivative. If the matrix
  coordinates of `g⁻¹ (1 ⊗ a) g ∈ G_ℚ(ℚ_p)` lie in `∏_{w ∣ p} GL_n(O_w)`, `r ≠ 0`, and the image of
  `r⁻¹` in `F_w` is integral at every `w ∣ p`, then these coordinates are integral regular.
- `eventually_isTwistedCosetCondition_id_divisionGoodLevels D a hreg`: for `a` regular, condition 1
  of `IsPlaceIntegralFibre` holds at all but finitely many finite places.
- `eventually_exists_divisionGoodLevels_twistedConj_eq D ha hreg`: for `a` unitary and regular,
  condition 2 holds at all but finitely many finite places.
- `eventually_exists_unitaryGoodLevels_conj_eq D a hreg`: for `a` regular, condition 3 holds at all
  but finitely many finite places.
- `eventually_isPlaceIntegralFibre D ha hreg`: for `a` unitary and regular, `IsPlaceIntegralFibre
  D a q` holds at all but finitely many finite places `q`.
- `exists_finset_isPlaceIntegralFibre D ha hreg`: for `a` unitary and regular there is a finite set
  `S` of places of `ℚ` with `IsPlaceIntegralFibre D a q` for every finite place `q ∉ S`.

## Proofs

`commute_of_twistedNorm_eq_of_mem_unitary`. From `g = y σ(y)⁻¹` and `σ(g)⁻¹ = g`, one gets
`σ(y)⁻¹ y = y σ(y)⁻¹`, so `y` commutes with `σ(y)⁻¹` and hence with `g = y σ(y)⁻¹`.

`exists_subalgebraUnits_twistedConj_eq`. Both `y` and `y'` commute with `g`, so they commute with
each other, and `u = y⁻¹ y'` lies in `subalgebraUnits R` and commutes with `g`. A direct computation
with `σ(y)⁻¹ = y⁻¹ g` and `σ(y') = g⁻¹ y'` gives `σ(u) = u`. The Library theorem
`exists_norm_of_mem_subalgebraUnits` (module `UnitarySubalgebraCoset`) then gives
`w ∈ subalgebraUnits R` commuting with `g` with `u = σ(w) w`. Since `w`, `σ(w)` and `y` all lie in
`R` and commute with `g`, they commute with each other. Hence `w y σ(w) = y σ(w) w = y u = y'`,
and `l = w⁻¹` works.

`exists_unitary_subalgebraUnits_conj_eq`. The coset condition writes `x = z k` with `z` commuting
with `g₁` and `k ∈ subalgebraUnits R`, so `k⁻¹ g₁ k = g₂`. Applying `σ` and using
`σ(g₁) = g₁⁻¹`, `σ(g₂) = g₂⁻¹` shows that `k σ(k)` commutes with `g₁`. Also `k σ(k)` lies in
`subalgebraUnits R` and its inverse is `σ`-fixed. The same Library theorem gives `w` commuting with
`g₁`, in `subalgebraUnits R`, with `(k σ(k))⁻¹ = σ(w) w`. Then
`(w k) σ(w k) = w (k σ(k)) σ(w) = 1`, so `w k` is unitary, and `(w k)⁻¹ g₁ (w k) = k⁻¹ g₁ k = g₂`.

Matrix charts. `exists_central_sub_involution_unit` copies the construction in the Library proof of
`isTwistedCosetCondition_padicUnitary_integral` (module `PadicUnitaryIntegralCoset`):
`exists_scalar_sub_involution_unit` gives integral scalar families `t, s` with
`(t_w - conj(t_{w̄})) s_w = 1`. The scalar matrices `τ = (t_w)` and `d = (s_w)` are central and
integral, and `padicMatrixInvolution_scalars` computes `ρ(τ)`. The two chart theorems apply the
lemmas above with `O = ℤ_p`, `R = integralMatrixOrder p K n` and `c` the identity. The residue
field of `ℤ_p` is finite by `PadicInt.residueField`, and `R` is finite over `ℤ_p` by
`integralMatrixOrder_fg`. `σ(a · 1) = a · 1` for `a ∈ ℤ_p` because `ρ` is `ℚ_p`-linear. The
commutation hypothesis is `commute_of_isIntegralRegular`, and the coset hypothesis is
`isTwistedCosetCondition_integralMatrixUnits`.

`isIntegralRegular_divisionRationalChartUnits_conj`. By `charpoly_divisionRationalChartUnits_conj`
the characteristic polynomial of the coordinate at `w` is the image of `P` in `F_w[X]`, so its
discriminant resultant is the image of `r` (`resultant_derivative_map`).
`separable_charpoly_integralMatrixOf` turns `r ≠ 0` and `r⁻¹ ∈ O_w` into separability over `O_w`.

The three place theorems restrict to the places `q` at which: `q` is good
(`eventually_isDivisionGoodPlace`); `r⁻¹` is integral at every place of `F` above `q`
(`eventually_all_placesAbove` applied to `eventually_integralCoefficients`); and, for conditions 1
and 2, `1 ⊗ a ∈ K_q` (`eventually_divisionRationalLocalPoint_mem_divisionGoodLevels`). The value
`r ≠ 0` comes from `resultant_derivative_ne_zero`. Write `q = (p)`
(`exists_eq_rationalPrimePlace`), take the chart `c = divisionGoodChart D hq` and
`e = divisionRationalChartUnits D c`. Then `K_q = divisionRationalChartLevel D c`
(`divisionGoodLevels_of_isDivisionGoodPlace`), and `e(z) ∈ ∏ GL_n(O_w)` exactly when `z ∈ K_q`
(`mem_divisionRationalChartLevel_iff_linearLevel`, `linearLevel_eq_integralMatrixUnits`). Also
`e(θ_q z) = ρ.inverseUnits (e z)` (`divisionRationalChartUnits_localTwist`,
`chartTwist_eq_inverseUnits`). The transported involution preserves the integral order
(`padicMatrixInvolution_mem_integralMatrixOrder`), and `hfixed` follows from `F` being unramified
at a good place (`hasFixedPlaceUnitDifference_of_isUnramifiedAt`).

- Condition 1: `e(1 ⊗ a)` is integral regular by the previous theorem with `g = 1`. The coset
  condition `isTwistedCosetCondition_integralMatrixUnits` pulls back along `e` by
  `isTwistedCosetCondition_comap`.
- Condition 2: `θ_q(1 ⊗ a) = 1 ⊗ a` because `a` is unitary (`divisionRationalLocalTwist_localPoint`),
  so `e(1 ⊗ a) ∈ ρ.unitary`. A fibre point `z` has `ρ.twistedNorm (e z) = e(1 ⊗ a)`. The first
  chart theorem gives `l`, and `e⁻¹(l) ∈ K_q` does the job.
- Condition 3: write `ι(y_i) = g_i⁻¹ (1 ⊗ a) g_i`. The points `e(ι y_i)` are `ρ`-unitary because
  `θ_q` fixes the image of `ι` (`divisionRationalLocalTwist_unitaryDivisionInclusion`). They are
  conjugate by `e(g₁⁻¹ g₂)`, `e(ι y₁)` is integral regular, and `e(ι y₂)` is integral. The second
  chart theorem gives `k'`, unitary and integral. Then `e⁻¹(k')` is `θ_q`-fixed, so it equals
  `ι(k)` for some `k ∈ G₀(ℚ_q)` (`exists_unitaryDivisionInclusion_eq_of_twist`), and `k ∈ K₀,q`.
  The equation `k⁻¹ y₁ k = y₂` follows from the injectivity of `ι`, a closed embedding
  (`isClosedEmbedding_affinePointsTarget`).

`eventually_isPlaceIntegralFibre` intersects the three eventual statements.
`exists_finset_isPlaceIntegralFibre` takes for `S` the image in the places of `ℚ` of the finite set
of finite places where the predicate fails.

## Scope

- The statements do not name the exceptional finite set of places. By the proofs it is contained
  in the union of the places that are not good, the places where `1 ⊗ a` is not in the good level,
  and the places below some place of `F` at which `r⁻¹` is not integral, where `r` is the
  resultant of the reduced characteristic polynomial of `a` and its derivative.
- Conditions 1 and 3 use only that `a` is regular; condition 2 also uses that `a` is unitary.
- The chart theorems need `ρ` to preserve the integral order and the fixed-place hypothesis; the
  module uses them only at good places of `D`.
- The module proves no statement about orbital integrals and does not factor global sums over
  fibre classes into local sums.

## Origin

That integral units of an unramified extension of local fields with finite residue fields are
norms of integral units is Serre, *Local Fields*, Chapter V, §2, Proposition 3 b), its Corollary
and Remark 1, printed p. 82 (`serre-1979-local-fields`). The module uses this fact through the
Library theorem `exists_norm_of_mem_subalgebraUnits`. Comparisons of trace formulas commonly use
the fact that, at almost all places, the integral points of a regular semisimple local class form
one integral class. The statements here are derived for the Library as the uniqueness half of
that fact, without the existence of an integral point: for twisted conjugacy on the fibre of the
twisted norm over `1 ⊗ a`, for conjugacy on the corresponding set of the unitary group, and in the
coordinates of `HarrisClozelPlaceStableFibreMatching`.
