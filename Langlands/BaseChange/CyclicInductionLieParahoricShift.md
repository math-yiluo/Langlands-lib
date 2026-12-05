# Parahoric functions at `η(1 + γ'')` and Lie parahoric functions at `γ''`

`Langlands.BaseChange.CyclicInductionLieParahoricShift` proves
`cyclicInductionLieParahoricShift : CyclicInductionLieParahoricShiftStatement`. It is
Waldspurger's equality VII 5 (3): if `γ = η(1 + γ'')` with `η ≡ 1` modulo the maximal ideal and
`det γ` a unit, then the weighted orbital integral at `γ` of the normalized characteristic
function of a parahoric subgroup equals the weighted orbital integral at `γ''` of the normalized
characteristic function of the invertible elements of its parahoric order, cut down to the
determinant valuation of `γ''`.

## Setting

`F` is a field with a valuative relation (Mathlib's `ValuativeRel`) and any topology,
`valuation F` its valuation, `𝒪[F] = {a | valuation F a ≤ 1}` its integer ring and
`{a | valuation F a < 1}` the maximal ideal. `GL_n(F)` carries the topology of Mathlib's units of
the matrix algebra.

`blk : Fin n → ℕ` is a block function. The Library's `InOrd blk x`
(module `Langlands.BushnellKutzko.SplitTypeJacquet.IntegralOrder`) says that every entry of the
matrix `x` is integral and that the entry in row `p` and column `q` lies in the maximal ideal when
`blk q < blk p`. `J0 F blk` is the subgroup of `g ∈ GL_n(F)` with `InOrd blk g` and
`InOrd blk g⁻¹`. For a block shape `α = (α_1, …, α_t)` of `n` and `blk = blkOf α` (the index of the
block containing a coordinate), `{x | InOrd blk x}` is Waldspurger's parahoric subalgebra
`Lie I_α` of `M(n, 𝒪)`, the matrices whose reduction lies in the standard upper block parabolic
subalgebra, and `J0 F blk` is the parahoric subgroup `I_α`, the preimage in `GL_n(𝒪)` of the
standard parabolic subgroup with Levi `GL_{α_1} × ⋯ × GL_{α_t}` (`CompositionParahoric.md`).

For a group `G`, `δ ∈ G` and a character `ω : G → 𝕋` trivial on the centralizer `C_δ` of `δ`
(`twistedCentralizer (MonoidHom.id G) δ`), the Library's
`weightedOrbitalIntegral ω δ hω ν f` is the Bochner integral
`∫_{C_δ \ G} ω(x) f(x⁻¹ δ x) dν(x)` for a measure `ν` on the coset space `C_δ \ G`
(`LeftQuotient`). If two subgroups are equal, `leftQuotientEquivOfEq` is the resulting
homeomorphism of their coset spaces (module `Langlands.BaseChange.ConcordantScalarTranslate`).

## Statement

`CyclicInductionLieParahoricShiftStatement` (universe of `F`) says: for every such `F`, every `n`
and `blk`, every `η ∈ F` with `valuation F (η - 1) < 1`, and all `γ, γ'' ∈ GL_n(F)` with
`γ = η · (1 + γ'')` as matrices and `valuation F (det γ) = 1`:

1. `γ` and `γ''` have the same centralizer `h : C_γ = C_γ''`;
2. for every `x ∈ GL_n(F)`, `x⁻¹ γ x ∈ J0 F blk` if and only if
   `valuation F (det(x⁻¹ γ'' x)) = valuation F (det γ'')` and `InOrd blk (x⁻¹ γ'' x)`;
3. for every character `ω` of `GL_n(F)` trivial on `C_γ` (equivalently on `C_γ''`), all Borel
   measurable structures on the two coset spaces, every measure `ν` on `C_γ \ GL_n(F)` and every
   `c ∈ ℂ`, the `ω`-weighted orbital integral at `γ''`, for the measure `ν` transported by
   `leftQuotientEquivOfEq h`, of
   `x ↦ c · 1[valuation F (det x) = valuation F (det γ'') ∧ InOrd blk x]` equals the
   `ω`-weighted orbital integral at `γ`, for `ν`, of `x ↦ c · 1_{J0 F blk}(x)`.

The first condition in part 2 always holds, the valuation of the determinant being a conjugation
invariant (`val_det_conj`); it is kept to match the factor `1_{nd/e}` of the source.

The module also proves, for any finite index type:

- `inOrd_inv`: if `InOrd blk x` and `valuation F (det x) = 1`, then `InOrd blk x⁻¹`; hence
  `mem_J0_iff_inOrd`: an invertible matrix with unit determinant lies in `J0 F blk` exactly when
  it satisfies `InOrd blk`;
- `mem_J0_iff_inOrd_of_eq_smul`: if `z = η(1 + y)` with `η ≡ 1` and `det z` a unit, then
  `z ∈ J0 F blk ↔ InOrd blk y`;
- `twistedCentralizer_eq_of_eq_smul`: `γ = η(1 + γ'')` with `η ≠ 0` gives `C_γ = C_γ''`;
- `weightedOrbitalIntegral_eq_of_centralizer_eq`, for any topological group: if `C_γ = C_γ''` and
  `φ(x⁻¹ γ x) = φ''(x⁻¹ γ'' x)` for all `x`, the weighted orbital integral of `φ''` at `γ''` for the
  transported measure equals that of `φ` at `γ`;
- `weightedOrbitalIntegral_parahoric_eq`: part 3.

## Proof

Closure properties of the order. Besides the Library's `InOrd.add`, `InOrd.mul`, `InOrd.neg` and
`inOrd_one`, the order is stable under multiplication by integral scalars (`inOrd_smul`), finite
sums (`inOrd_sum`, by `Finset.sum_induction`) and powers (`inOrd_pow`); so
`P(x)` satisfies `InOrd blk` whenever `x` does and the polynomial `P` has integral coefficients
(`inOrd_aeval`, writing `P(x) = ∑_k P_k x^k` by `Polynomial.aeval_eq_sum_range`). Multiplication by
a scalar of valuation one preserves and reflects `InOrd blk` (`inOrd_smul_iff`), and so does adding
`1` (`inOrd_one_add_iff`).

Integral characteristic polynomial. If all entries of `x` are integral, `x` is the image of a
matrix over the subring `𝒪[F]`, and Mathlib's `Matrix.charpoly_map` shows that the coefficients of
the characteristic polynomial `χ` of `x` are images of elements of `𝒪[F]`
(`val_charpoly_coeff_le_one`).

Inverses (`inOrd_inv`). By Cayley–Hamilton (`Matrix.aeval_self_charpoly`) and
`χ = X · divX χ + c₀` (`Polynomial.X_mul_divX_add`) one has `x · (divX χ)(x) + c₀ = 0`, where
`c₀ = (-1)^n det x` (`Matrix.det_eq_sign_charpoly_coeff`) has valuation one. Hence
`x⁻¹ = -c₀⁻¹ (divX χ)(x)` (`Matrix.inv_eq_right_inv`). The coefficients of `divX χ` are those of
`χ` shifted by one (`Polynomial.coeff_divX`), hence integral, so `(divX χ)(x)` satisfies `InOrd blk`,
and so does its product with the scalar `-c₀⁻¹` of valuation one. For `g ∈ GL_n(F)` the inverse in
`GL_n(F)` is the matrix inverse (`Matrix.coe_units_inv`), which gives `mem_J0_iff_inOrd`.

Pointwise identity. If `valuation F (η - 1) < 1` then `valuation F η = 1`
(`Valuation.map_one_add_of_lt`) and `η ≠ 0`. For `z = η(1 + y)` with `det z` a unit,
`mem_J0_iff_inOrd`, `inOrd_smul_iff` and `inOrd_one_add_iff` give
`z ∈ J0 F blk ↔ InOrd blk (1 + y) ↔ InOrd blk y`.

Conjugation. As matrices, `x⁻¹ γ x = η(1 + x⁻¹ γ'' x)` (`coe_conj_of_eq_smul`). Since `η ≠ 0`,
`x⁻¹ γ x = γ` if and only if `x⁻¹ γ'' x = γ''`, which is part 1. The valuation of the determinant
of `x⁻¹ γ x` is that of `det γ`, namely one, so the pointwise identity applies to
`z = x⁻¹ γ x` and `y = x⁻¹ γ'' x`; with `val_det_conj` for `γ''` this is part 2.

Orbital integrals. The homeomorphism `leftQuotientEquivOfEq h` is a measurable equivalence of the
Borel coset spaces, so Mathlib's `integral_map_equiv` turns the integral at `γ''` for the
transported measure into an integral over `C_γ \ GL_n(F)` for `ν`. Both integrands are descended
from `GL_n(F)`, and on the coset of `x` they are `ω(x) φ''(x⁻¹ γ'' x)` and `ω(x) φ(x⁻¹ γ x)`,
which agree by part 2 (`weightedOrbitalIntegral_eq_of_centralizer_eq`). This gives part 3.

## Relation to the source

Waldspurger (IV 1) writes `I_α` for the parahoric subgroup of `G = GL(n, F)` attached to
`α ∈ 𝒫(n)` and `f^0_α` for its characteristic function divided by `mes(I_α)`; (IV 2) `Lie I_α` for
the parahoric subalgebra of `M(n, 𝒪)`, `f_α` for the characteristic function of `G ∩ Lie I_α`
divided by `mes(I_α)`, and `1_a f_α` for its restriction to `{g | v_F(det g) = a}`. Under the
hypotheses of VII 4, `γ ≡ 1 mod 𝔭_{F(γ)}`, `γ = η(1 + δγ')` with `η ∈ F^×`, `η ≡ 1 mod 𝔭_F`, and
`γ'' = δγ'`. In the proof of proposition VII 5, for `α ∈ 𝒫(m)` and the composition `rα` of `n`,
Waldspurger computes for `g ∈ G`

`f^0_{rα}(g⁻¹ γ g) = f^0_{rα}(g⁻¹(1 + γ'')g) = f_{rα}(g⁻¹(1 + γ'')g) = f_{rα}(g⁻¹ γ'' g) = (1_{nd/e} f_{rα})(g⁻¹ γ'' g)`

and deduces equality (3), `I^ε_G(f^0_{rα}, γ) = I^ε_G(1_{nd/e} f_{rα}, γ'')`.

With `blk = blkOf(rα)`, `c = mes(I_{rα})⁻¹` and `ω = ε ∘ det`, `c · 1_{J0 F blk}` is `f^0_{rα}`, and
`c · 1[valuation F (det x) = valuation F (det γ'') ∧ InOrd blk x]` is `1_{nd/e} f_{rα}` because
`|det_G γ''|_F = |det_G δ|_F = q^{-nd/e}` (proof of lemma VII 6). The hypothesis that `det γ` is a
unit is `|det_G γ|_F = 1`, noted there as well. The two orbital integrals of (3) are taken for the
same measure on `T \ G`, `T` the common centralizer of `γ` and `γ''`; this is the transported
measure of part 3. Part 2 is the displayed chain: its first step uses that `η` is a central unit,
its second that an element of `G ∩ Lie I_{rα}` with unit determinant lies in `I_{rα}` (here
`inOrd_inv`), its third that `Lie I_{rα}` contains `1`. The statement holds for every field with a
valuation, every block function, every `η ≡ 1` and every `γ` with unit determinant, and for every
character `ω` trivial on the centralizer; ellipticity, tameness and the shape of `γ''` from VII 4
are not used.

## Source

- J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires: un lemme
  fondamental*, Canad. J. Math. 43 (1991), 852–896, <https://doi.org/10.4153/CJM-1991-049-5>:
  IV 1 and IV 2 (the functions `f^0_α`, `f_α` and `1_a f_α`, printed p. 862), VII 4 (the
  decomposition `γ = η(1 + γ'')`, printed p. 889), the proof of proposition VII 5 with equality
  (3) (printed pp. 889–890) and the proof of lemma VII 6 (printed p. 890).
