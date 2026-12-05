# Central scaling and additive shift of the cyclic induction transfer factor

`Langlands.BaseChange.CyclicInductionTransferFactorShift` proves
`cyclicInductionTransferFactorShift : CyclicInductionTransferFactorShiftStatement`. It computes how
the Henniart–Herb transfer factor of unramified cyclic automorphic induction changes when an
element of `GL_m(E)` is multiplied by a scalar of `F^×`, when a scalar of `F` is added to it, and
under the combination `x ↦ a(1 + x)`. The last formula is Waldspurger's lemma VII 6.

## Setting

`F` and `E` are finite extensions of `ℚ_p` (`PadicField p`, in independent universes), `E` is a
finite-dimensional `F`-algebra compatibly with `ℚ_p`, and `E/F` is unramified: the two
ramification indices `canonicalTopologicalData.ramificationIndex` are equal. `b` is an `F`-basis
of `E` indexed by `Fin d`, and `σ` is an `F`-automorphism of `E` of order `d = [E : F]` with
fixed field `F` (`IsCyclicAlgebra σ d`). `κ` is a
character `F^× → 𝕋` whose kernel is the norm subgroup `N_{E/F}(E^×)`, and `e ∈ E` has
`|e|_E = 1` and `σ e = (-1)^{m(d-1)} e`. Here `|·|_E = LocalField.residueNormalizedAbsoluteValue E`
is the normalized absolute value and `ord_F = F.canonicalTopologicalData.ord` the normalized
valuation. These are the hypotheses on `E/F`, `κ` and `e` of
`CyclicInductionFundamentalLemmaStatement`.

For `γ ∈ GL_m(E)`, `restrictionEmbedding b m γ ∈ GL_{md}(F)` is `γ` viewed as an `F`-linear
automorphism of `E^m` in the basis `b`. The transfer factor `inductionTransferFactor b κ σ e γ`
is Henniart–Herb's `Δ(γ) = Δ^1(γ) Δ^2(γ)`, where

- `Δ^1(γ) = |D_G(γ)|_F^{1/2} / |N_{E/F} D_H(γ)|_F^{1/2}` with `weylDiscriminant` the Weyl
  discriminants `D_G` of the restriction in `GL_{md}(F)` and `D_H` of `γ` in `GL_m(E)`;
- `Δ^2(γ) = κ(e Δ̃(γ))` with `Δ̃(γ) = ∏_{0 ≤ i < j < d} r(σ^i γ, σ^j γ)`
  (`cyclicResultantProduct`), `r(x, y)` the resultant of the characteristic polynomials of `x`
  and `y` (`charpolyResultant`) and `σ` acting on matrices entrywise (`entrywiseAut`).

Henniart–Herb define `Δ` for `γ` whose restriction to `GL_{md}(F)` is regular semisimple; there
`e Δ̃(γ)` is the image of an element of `F^×`, so `κ` can be applied to it, and the Library's
`cyclicInductionSign` evaluates `Δ^2(γ)` on this locus. The Library's `inductionTransferFactorTwo`
is `κ(a)` when `e Δ̃(γ)` is the image of some `a ∈ F^×` and `0` otherwise; for instance for
`d = 2` and `γ = 1` one has `Δ̃(γ) = 0` and `Δ^2(γ) = 0`. Every formula below concerns elements
whose restriction is regular semisimple.

## Statement

`CyclicInductionTransferFactorShiftStatement` (universes of `F` and `E`) says, in this setting:

1. Central scaling. For `a ∈ F^×` and `γ ∈ GL_m(E)` whose restriction to `GL_{md}(F)` is
   regular semisimple,
   `Δ(a γ) = (-1)^{m(d-1) ord_F(a)} Δ(γ)`.
2. Additive shift. For `γ, η ∈ GL_m(E)` and `c ∈ F` with `η = γ + c`, the restriction of `γ`
   regular semisimple and `|det η|_E = 1`,
   `Δ(η) = (|det γ|_E^{1/2})^{md-m} Δ(γ)`.
3. Waldspurger VII 6. For `a ∈ F^×` and `x, z ∈ GL_m(E)` with `z = 1 + x`, the restriction of
   `x` regular semisimple and `|det z|_E = 1`,
   `Δ(a z) = (-1)^{m(d-1) ord_F(a)} (|det x|_E^{1/2})^{md-m} Δ(x)`.

Here `a γ` is the product with the scalar matrix of the image of `a` in `E`, and `γ + c` is the
sum with the scalar matrix `c · 1` (as matrices).

The parts are also proved as separate theorems: `inductionTransferFactor_scalar_algebraMap`
(part 1), `inductionTransferFactor_add_scalar_of_unit_det` (part 2, for any `σ`, `κ`, `e` and
`d > 0`, assuming `γ` regular semisimple both in `GL_m(E)` and after restriction) and
`inductionTransferFactor_scalar_mul_one_add` (part 3). Along the way the module proves, for
invertible matrices over any field, that a scalar shift `y = x + c` preserves regular
semisimplicity
(`isRegularSemisimple_of_add_scalar`), the identity
`D(y) det(y)^{n-1} = D(x) det(x)^{n-1}` (`weylDiscriminant_mul_det_pow_eq_of_add_scalar`) and the
invariance of `r` under simultaneous shifts (`charpolyResultant_eq_of_add_scalar`), and that
regularity of the restriction implies regularity in `GL_m(E)`
(`isRegularSemisimple_of_regular_restriction`).

## Proof

Central scaling. The restriction embedding sends the scalar `a` of `GL_m(E)` to the scalar `a`
of `GL_{md}(F)` (`restrictionEmbedding_fieldScalar`, from the fact that the restriction map
is an `F`-algebra map). Weyl discriminants are invariant under multiplication by central elements
(`weylDiscriminant_center_mul`), so `Δ^1(a γ) = Δ^1(γ)`, and `a γ` again has regular semisimple
restriction (`isRegularSemisimple_scalar_mul`). For `Δ^2` the Library's
`cyclicInductionSign` gives `Δ^2 = 1` when `d` is odd and `Δ^2(γ) = (-1)^{ord_E r(γ, σ^k γ)}`
when `d = 2k`. In the odd case the sign `(-1)^{m(d-1) ord_F(a)}` is `1` because `m(d-1)` is
even. In the even case: `σ^k` fixes the scalar `a`; the characteristic polynomial of `a γ` is
that of `γ` with roots scaled by `a` (`Polynomial.scaleRoots`, proved by comparing values on the
infinite field `E`), so by Mathlib's `Polynomial.resultant_scaleRoots`
`r(a γ, σ^k(a γ)) = a^{m·m} r(γ, σ^k γ)`, where `r(γ, σ^k γ) ≠ 0` by coprimality of the
characteristic polynomials of distinct conjugates
(`separable_charpoly_entrywiseAut_of_regular_restriction`). Since `E/F` is unramified,
`ord_E(a) = ord_F(a)` (`ord_unramified_algebraMap_eq`, from
`LocalClassField.ramificationIndex_mul_ord_relative_algebraMap`). Hence the sign changes by
`(-1)^{m^2 ord_F(a)}`, and `m^2 ≡ m(d-1) mod 2` because `m(m-1)` and `m(d-2)` are even.

Additive shift. The characteristic polynomial of `x + c` is the Taylor shift of that of `x` by
`-c` (`Matrix.charpoly_sub_scalar`); the Taylor shift is a ring automorphism commuting with
differentiation, so it preserves separability, giving `isRegularSemisimple_of_add_scalar`. The
commutator map `ad y : Z ↦ yZ - Zy` does not change when `y` is shifted by a scalar, and for
regular semisimple `y ∈ GL_n` Harish-Chandra's coefficient `adjointEta` of `ad y` (the coefficient
of `t^n` in `det(t - ad y)`) is `D(y) det(y)^{n-1}` (`adjointEta_generalLinear_eq`); this gives
`weylDiscriminant_mul_det_pow_eq_of_add_scalar`. The restriction map is a unital `F`-algebra map,
so the restrictions of `γ` and `η` differ by the same scalar `c`
(`restrictionEmbedding_val_of_add_scalar`), and the determinant of a restriction is the norm of
the determinant (`det_restrictionMatrixAlgHom`), with `|N_{E/F} y|_F = |y|_E`
(`LocalClassField.normalizedAbs_relative_norm`). Applying the absolute values to the two identities
in ranks `md` and `m`, with `|det η|_E = 1`,

`|D_G(η)|_F = |D_G(γ)|_F |det γ|_E^{md-1}` and `|D_H(η)|_E = |D_H(γ)|_E |det γ|_E^{m-1}`,

so `Δ^1(η) = |det γ|_E^{(md-m)/2} Δ^1(γ)`; `D_H(γ) ≠ 0` because `γ` is regular semisimple
(`det_ordinaryWeylDifferential`). Every conjugate `σ^i η` is `σ^i γ + c` because `c ∈ F`, and the
resultant is invariant under a simultaneous Taylor shift (Mathlib's `Polynomial.resultant_taylor`),
so `Δ̃(η) = Δ̃(γ)` and `Δ^2(η) = Δ^2(γ)`.

Combination. With `c = 1`, `1 + x` has regular semisimple restriction by the first step of the
additive shift, and `x` is regular semisimple in `GL_m(E)` because its restriction is
(`isRegularSemisimple_of_regular_restriction`, the case `i = 0` of
`separable_charpoly_entrywiseAut_of_regular_restriction`). Part 1 applied to `1 + x` and part 2
applied to `x` and `1 + x` give part 3.

## Relation to the source

In Waldspurger's notation (II 1) `r = [E : F]` is our `d`, `n = mr`, `G = GL(n, F)` and
`H = GL(m, E)`. His transfer factor (II 4) is
`Δ^1(γ) = |∏_{σ ≠ τ} r(σγ, τγ)|_F^{1/2} |det_G(γ)|_F^{(m-n)/2}`, with `r(γ, δ) = ∏_{i,j} (c_i - d_j)`
over the eigenvalues, and `Δ^2(γ) = (-1)^{v_E(r(γ, σ_+ γ))}` for `r` even, `σ_+` the element of
order two of the Galois group, and `Δ^2 = 1` for `r` odd. The Library's `inductionTransferFactor`
follows Henniart–Herb §3.3; Henniart–Herb's lemma 4.1 shows that the two definitions agree for
`E/F` unramified and `e` a unit, and the Library proves the corresponding form of the second
factor as `cyclicInductionSign`. The proof above works with the Weyl-discriminant form of `Δ^1`; in
Waldspurger's form, part 2 says that `r` is unchanged by the shift and that only the determinant
term changes.

Lemma VII 6 is stated under the hypotheses of VII 4: `γ ∈ H` is elliptic and `G`-regular, `F(γ)/F`
is tamely ramified, `γ ≡ 1 mod 𝔭_{F(γ)}`, `n > 1`, and `γ = η(1 + δγ')` with `η ∈ F^×`, `η ≡ 1 mod 𝔭_F`,
`δ, γ' ∈ F(γ)^×` as in VII 4 (ii)–(iii) and `γ'' = δγ'`. There `e` is the ramification index of
`F' = F(δ)` over `F` and `d = v_{F'}(δ)`; this `d` is not the degree of `E/F`. The lemma states
`q^{(n-m)nd/2e} Δ(γ) = Δ(γ'')`, and its proof notes `r(σγ, τγ) = r(σγ'', τγ'')`,
`|det_G γ|_F = 1` and `|det_G γ''|_F = |det_G δ|_F = q^{-nd/e}`, and concludes from the
definitions II 4. The printed resultant equality omits a unit factor: each eigenvalue difference
of `σγ` and `τγ` is `η` times the corresponding difference for `σγ''` and `τγ''`, so II 4 gives
`r(σγ, τγ) = η^{m²} r(σγ'', τγ'')` (the Lean proof uses the same factor `a^{m·m}`, from
`Polynomial.resultant_scaleRoots`). Since `η` is a unit, the product over `σ ≠ τ` keeps its
normalized absolute value and `r(γ, σ_+ γ)` keeps its valuation, so both factors of II 4 behave as
the printed proof states and the lemma holds as printed. Part 3 is this computation with `a = η`, `x = γ''` and `z = 1 + γ''`: `η` is a
unit, so `ord_F(η) = 0` and the sign is `1`, and `|det γ''|_E = |det_G γ''|_F = q^{-nd/e}`, so
`(|det γ''|_E^{1/2})^{n-m} = q^{-(n-m)nd/2e}`. Part 3 allows any `a ∈ F^×` and uses only that the
restriction of `γ''` is regular semisimple and that `|det(1 + γ'')|_E = 1`; the other hypotheses of
VII 4 are not needed for it.

## Source

- J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires: un lemme
  fondamental*, Canad. J. Math. 43 (1991), 852–896, <https://doi.org/10.4153/CJM-1991-049-5>:
  II 1 (notation, printed pp. 856–857), II 4 (the transfer factor, printed pp. 857–858), VII 4
  (the decomposition `γ = η(1 + γ'')`, printed p. 889) and lemma VII 6 (printed p. 890).
- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local non-archimedean fields)*,
  Duke Math. J. 78 (1995), 131–192: §§3.2–3.3 (the transfer factor `Δ = Δ^1 Δ^2`, printed
  pp. 139–140) and lemma 4.1 (comparison with Waldspurger's II 4, printed p. 147).
