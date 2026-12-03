# Torus points and heights on the Siegel chart of a parabolic quotient

Let `G` be a connected reductive group over a number field `F`, given with a standard parabolic
family (maximal split torus `T`, generic cocharacter `ν`, coroots, simple roots `Δ_0`). Let
`P = M U` be the standard parabolic subgroup of an index `J` (so `Δ_0^P = J`), with Levi `M`,
unipotent radical `U` and relative positive split component `B` (the group
`relativePositiveSubgroup`, a copy of `A_P^G`), and let `K` be an Iwasawa compact subgroup of
`G(𝔸)` for the minimal standard parabolic. Write `H₀ = minimalHeight hK` for the minimal Iwasawa
height `G(𝔸) → 𝔞_0 = V T`.

The module computes `H₀` at the points

`n · b · b_M(x) · y · κ`, with `n ∈ U(𝔸)`, `b ∈ B`, `x` a positive point of a Siegel torus of `M`,
`y ∈ M(𝔸)`, `κ ∈ K`,

and records the linear algebra needed to bound a function of `H₀` at such points. Points of this
shape represent `P(F) \ G(𝔸)` in the proof of Lemma 5.1 of J. Arthur, *A trace formula for
reductive groups I: terms associated to classes in G(Q)*, Duke Math. J. 45 (1978), 911–952,
printed p. 936. The lemmas themselves are derived statements, not results quoted from the
literature.

Notation used below: `y_α` (`α ∈ Δ_P`, the type `relativeSimpleRoots J`) are the coroot
coordinates of `b` (`relativeSplitCoordinatesEquiv`), and
`H_P(b) = relativeSplitVector J (y) = ∑_α y_α α̌_P` (`relativeSplitVector_apply`, with
`α̌_P = projectedSimpleCoroot J α`). The subspace `𝔞_0^P` is `corootSubspace D J`, spanned by
the coroots of `J`, and `𝔞_P` is the annihilator of `J` (`aSpace`). The projection `H ↦ H_P` is
`levelProjection … J`.

## Two general lemmas

- `abs_le_add_two_abs_of_le`: if `c ≤ t` then `|t| ≤ t + 2|c|`.
- `exists_abs_le_mul_of_forall_eq_zero`: let `W` be a subspace of a real vector space and `f_i`
  finitely many linear forms whose common kernel meets `W` only in `0`. For every linear form `g`
  there is `C ≥ 0` with `|g(w)| ≤ C R` whenever `w ∈ W` and `|f_i(w)| ≤ R` for all `i`. Proof:
  the map `Φ = (f_i)_i : W → ℝ^I` is injective, so it has a linear left inverse `L`
  (`LinearMap.exists_leftInverse_of_injective`); then `g(w) = (g ∘ L)(Φ w)` is a linear
  combination of the coordinates `f_i(w)`, and `C` is the sum of the absolute values of its
  coefficients.

## The relative split component

- `exists_torusPoint_relativeSplitPoint`: every `b ∈ B` is the image `i(t)` of a positive point
  `t` of the intrinsic subgroup of `T(𝔸)` with `H₀(i(t)) = H_P(b)`. This is the Library lemma
  `exists_torusPoint_relativeSplitAdelicPoint` applied to the coordinates of `b`, together with
  `minimalHeight_eq_of_torusLog`.
- `minimalHeight_relativeSplitPoint`: `H₀(b) = H_P(b)`.
- `minimalHeight_chart`: for `n ∈ U(𝔸)`, `b ∈ B`, `m ∈ M(𝔸)` and `κ ∈ K`,
  `H₀(n · b · m · κ) = H_P(b) + H₀(m)`. The factor `κ` drops out by right `K`-invariance
  (`minimalHeight_mul_right`), `n` by `minimalHeight_relativeRadical_mul`, and the product
  `b · m` splits by `minimalHeight_relativeSplit_mul`.
- `eval_relativeSplitVector`: every root `β ∈ J` vanishes on `H_P(b)`, because `H_P(b) ∈ 𝔞_P`
  (`relativeSplitVector_mem`).
- `levelProjection_relativeSplitVector`: `(H_P(b))_P = H_P(b)`; the level projection is the
  projection onto `𝔞_P` along `𝔞_0^P` (`levelProjection_eq_projectionOnto`).
- `exists_abs_relativeSplitVector_le`: every linear form `L` on `𝔞_0` satisfies
  `|L(∑_α y_α α̌_P)| ≤ C ∑_α |y_α|` with `C = ∑_α |L(α̌_P)|`.

## The Levi coroot subspace `𝔞_0^P`

- `weightCoordinate_eq_zero_of_mem_corootSubspace`: the weight coordinates `ϖ_α` (`α ∈ Δ_P`,
  `weightCoordinate`) vanish on `𝔞_0^P`. It suffices to check this on the spanning coroots `β̌`,
  `β ∈ J`, where `ϖ_α(β̌) = 0` because `α ≠ β` (`weight_coroot`).
- `levelProjection_eq_zero_of_mem_corootSubspace`: `H_P = 0` for `H ∈ 𝔞_0^P`.
- `exists_abs_le_of_mem_corootSubspace`: every linear form `L` on `𝔞_0` satisfies
  `|L(v)| ≤ C R` for `v ∈ 𝔞_0^P` with `|β(v)| ≤ R` for all `β ∈ J`. The roots of `J` have no
  common zero on `𝔞_0^P` other than `0`, since `𝔞_0^P ∩ 𝔞_P = 0`
  (`isCompl_corootSubspace_aSpace`); the bound is `exists_abs_le_mul_of_forall_eq_zero`.

## The Siegel torus of the Levi

Here `k : T₁ → T` is a homomorphism of commutative group schemes, `b_M = positiveMap` sends the
positive points `x` of `T₁` to `M(𝔸)` through `k` and the torus of `M`, `σ_M(x)` is
`siegelRootLogSize`, equal to `1 + ∑_{β ∈ J} |log |β(x)||`, `δ_M(x)` is `siegelModulusNN`, the
product `∏_{β > 0} |β(x)|^{m_β}` over the positive roots of `M`, and `weakSimpleRootChamber` for
`M` at a positive threshold `t` consists of the points with `|β(x)| ≥ t` for all `β ∈ J`.

- `map_positiveMap_eq`: in `G(𝔸)`, `b_M(x)` is the image of the torus point `k(x)` of `T(𝔸)`.
- `minimalHeight_torus_mul`: `H₀(i(t) g) = H₀(i(t)) + H₀(g)` for a torus point `t`; the torus
  factors through the minimal standard parabolic (`torusToStandardParabolic_comp`) and
  `minimalHeight_map_mul` applies.
- `eval_minimalHeight_positiveMap`: `β(H₀(b_M(x))) = log |β(k(x))|` for every character `β` of
  `T` (`eval_height_torus`, `characterLog_map`).
- `minimalHeight_positiveMap_mem`: if `(T₁, k)` is an algebraic Siegel setup of `M`, then
  `H₀(b_M(x)) ∈ 𝔞_0^P`. The point `b_M(x)` lies in `M(𝔸)¹`
  (`IsSiegelAlgebraicSetup.positiveMap_mem_normOne`), and `minimalHeight_normOneLevi_mem`
  applies.
- `minimalHeight_positiveMap_mul`: `H₀(b_M(x) m) = H₀(b_M(x)) + H₀(m)` for `m ∈ M(𝔸)`.
- `exists_chartTorusPoint`: `b · b_M(x)` is the image of a positive torus point `a` of `T(𝔸)`
  with `H₀(a) = H_P(b) + H₀(b_M(x))`. Take `a = t · k(x)` with `t` from
  `exists_torusPoint_relativeSplitPoint`.
- `exists_leviChamber_exp_le`: let `S` be a finite set with the same elements as `J`. For every
  positive threshold `t`, real `ρ` and natural `d` there are `n ∈ ℕ` and `C ≥ 0` such that for every `x`
  in the chamber with threshold `t`

  `exp(ρ σ_M(x) − n ∑_{β ∈ S} log |β(x)|) ≤ C δ_M(x) σ_M(x)^{−d}`.

  Proof. Put `c = |log t|` and `s = ∑_{β ∈ S} |log |β(x)||`, so `σ_M(x) = 1 + s`. On the
  chamber `log |β(x)| ≥ log t ≥ −c`, so `abs_le_add_two_abs_of_le` gives
  `s − 2c|S| ≤ ∑_β log |β(x)|`. The modulus is a product of powers `|α(x)|^{e_α}` of the simple
  roots (`exists_simpleRoot_exponents`), so `δ_M(x) ≥ exp(−E c)` with `E = ∑_α e_α`. Finally
  `σ_M(x)^d ≤ exp(d s)`. Take the natural ceiling `n = max(0, ⌈ρ + d⌉)`. Since `n ≥ 0`, the
  lower bound for `∑_β log |β(x)|` gives
  `ρ(1 + s) − n ∑_β log |β(x)| + d s ≤ ρ + 2 n c |S| + (ρ + d − n) s ≤ ρ + 2 n c |S|`.
  The choice `C = exp(ρ + 2 n c |S| + E c)` then works.
