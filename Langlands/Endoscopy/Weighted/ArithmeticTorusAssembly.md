# Proof of the arithmetic torus class statement

`Langlands.Endoscopy.Weighted.ArithmeticTorusAssembly` proves
`Langlands.Endoscopy.Weighted.ArithmeticTorusClassStatement` as
`ArithmeticComparison.arithmeticTorusClass`. Let `F` be a nonarchimedean local field,
`Ω = F^sep` and `I` the separable inertia group. For every torus over `F`, the statement asks
for an inertia trivialization of every locally constant cocycle. For every such
trivialization and every arithmetic Frobenius lift `Fr`, it asks for an unramified
representative value whose torus Kottwitz value has the cup-normalized class in full
coinvariants.

## Route

1. `ArithmeticComparison.reduce` (module `ArithmeticTorusReduction`) reduces the statement
   to one cocycle. Over a finite Galois splitting field `E` of degree `n = [E:F] ≥ 2`, take
   a `2`-cocycle `a` with invariant `1/n` (`IsFiniteFundamentalClass`) and a cocharacter `x`
   with `∑_g g·x = 0`. The cocycle is
   `z(σ) = ext_Ω(coefficientEvaluation(Tate.normZeroCochain a x (σ|_E)))`.
   The reduction needs some `b` trivializing `z` on inertia, and for that `b` a point `t`
   of `T` over the maximal unramified extension and a cocharacter `y` with
   `HasUnramifiedValue F T hT Fr z b t y` and `[y]_Γ = [x]_Γ`.
2. `explicit_representative` proves this. It takes the unramified extension `U ⊆ Ω` of
   degree `n` (`exists_finiteUnramified_finrank`) and the compositum `L = E ⊔ U`.
3. `exists_corrected_representative` does the computation over any such `L`, given that an
   element of `Gal(L/F)` trivial on `E` and on `U` is trivial. In `explicit_representative`
   this is checked by lifting to `Ω` and using `IntermediateField.fixingSubgroup_sup`
   together with `mem_fixingSubgroup_of_restrictNormal`.
4. `frobenius_value` (module `ArithmeticTorusValue`) turns the corrected permutation point at
   `Fr` into the unramified point `t` and computes its Kottwitz value.

## Results

- `sepClosureValuation_unitsGaloisRep`: the spectral valuation of `Ω` is invariant under
  `Gal(L/F)` acting on `L^×`. The proof lifts to `Ω` and uses
  `CompositumUniformizer.sepClosureValuation_map`.
- `sepClosureValuation_prod_of_trace`: let `ρ : Gal(L/F) → G` with `|G| = n ≠ 0`,
  `Q : G → L^×` and `φ ∈ Gal(L/F)`. Suppose that for every `r`,
  `∏_{i<n} φ^i(Q(ρ(φ^i)⁻¹ r)) = π`. Then `∏_r Q(r)` and `π` have the same spectral
  valuation. Multiplying the hypothesis over `r` gives `∏_{i<n} φ^i(∏_r Q(r)) = π^n`. The
  valuation is Galois invariant, so `v(∏_r Q(r))^n = v(π)^n`, and `n`-th powers are injective
  on `ℝ≥0`.
- `restrictNormal_inertia`: separable inertia restricts trivially to a finite unramified
  `U`, because `U` lies in the inertia fixed field (`unramified_le`).
- `exists_corrected_representative`: the main comparison. It assumes `E/F` and `L/F` finite
  Galois with `E ⊆ L ⊆ Ω`, `U ⊆ L` finite Galois arithmetically unramified of degree
  `[E:F]`, `T` split over `L`, `a`, `x`, `z` as above, and the injectivity of
  `Gal(L/F) → Gal(E/F) × Gal(U/F)`. It produces `b` with `z(i) = b·i(b)⁻¹` on inertia and a
  family `Q : Gal(E/F) → L^×` with
  - `b⁻¹ z(Fr) Fr(b) = ext_Ω(permutationPoint F E L T x Q)`;
  - `Q(i|_E r) = i(Q(r))` for `i ∈ I`;
  - if `Fr` is an arithmetic Frobenius lift and `n ≥ 2`, `∏_r Q(r)` has the spectral
    valuation of `localUniformizer F`.
- `mem_fixingSubgroup_of_restrictNormal`: an automorphism of `Ω` restricting trivially to a
  normal intermediate field fixes it pointwise.
- `explicit_representative`: the hypothesis of `reduce`.
- `arithmeticTorusClass : ArithmeticTorusClassStatement`: `reduce` applied to
  `explicit_representative`.

## Proof of `exists_corrected_representative`

Let `ρ : Gal(L/F) → Gal(E/F)` be restriction, `χ : Gal(L/F) → ℤ/n` the cyclic coordinate of
`Gal(U/F)` composed with restriction (`finiteUnramifiedCyclicCoordinate`), `π` the uniformizer
`localUniformizer F` and `a' = inflatedCochain F E L a`.

- `ArithmeticTorusCarry.exists_carry_correction` gives `β` with
  `a'(ρh₁, ρh₂) - carry(χh₁, χh₂)·π = h₁(β h₂) - β(h₁h₂) + β h₁`. Both classes have
  invariant `1/n` after inflation to `L`. `inflatedCochain_cocycle` gives the cocycle
  hypothesis on `a'`.
- Injectivity of `Gal(L/F) → Gal(E/F) × Gal(U/F)` gives the hypothesis of
  `ArithmeticTorusCochain` that an element of `ker χ` is determined by its restriction to
  `E`.
- The image of `π` in `E^×` has infinite order, since `π` has normalized order one.
  `relativeExtend_normZeroCochain_decomp` with `K = Ω` then gives
  `z(σ) = Z(σ)·σ(B)·B⁻¹`, where `Z(σ) = ext_Ω(P(corrected (σ|_L)))` and `B = ext_Ω(P(corr))`.
  Take `b = B⁻¹`. The points of `T` over `Ω` form a commutative group.
- Inertia: for `i ∈ I`, `χ(i|_L) = 1` by `restrictNormal_inertia`, so `corrected (i|_L) = 0`
  (`corrected_ker`). Hence `Z(i) = 1` and `z(i) = b·i(b)⁻¹`.
- Frobenius: put `Q = corrected (Fr|_L)`. Then `b⁻¹ z(Fr) Fr(b) = Z(Fr)`. Inertia
  equivariance of `Q` is `corrected_inv` applied to `i|_L`, using `(i|_L)|_E = i|_E`
  (`restrictNormal_tower`).
- For an arithmetic Frobenius lift, `Fr|_U` is the Frobenius of `U` (`restrict_frobenius`),
  so `χ(Fr|_L)` is the generator `1` (`cyclicCoordinateGenerator_finiteUnramified`).
  `corrected_norm` gives the hypothesis of `sepClosureValuation_prod_of_trace`, with
  `|Gal(E/F)| = [E:F] = [U:F]`.

## Origin

The method is the classical computation of the fundamental class of a local field through an
unramified extension of the same degree. Over the compositum `L = E·U`, the inflated
fundamental class of `E/F` agrees with the inflated class of the cyclic carry cocycle of a
uniformizer. This class has a direct description at Frobenius. The torus Kottwitz map is
then evaluated through its norm characterization (`ArithmeticTorusValue`). The statement and
its sources are described in `ArithmeticTorusClass.md`.
