# Galois-equivariant characters of the finite levels `u_{E/F,n}`

Module `Langlands.Endoscopy.Rigid.ClassMap.Characters`.

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
proof of Theorem 3.1 (printed p. 571): the Galois-invariant characters of
`u_{E/F,n} = Res_{E/F} μ_n / μ_n` are the characters `a · N_{E/F}` with `n ∣ a [E : F]`.
The module proves this on `K`-points, for the Library's model of `u_{E/F,n}(K)`
(`LevelU i`, the quotient of `R_{E/F}[n](K) = Maps(Γ_{E/F}, μ_n(K))` by the constant maps,
with the action `(σ f)(τ) = σ(f(σ⁻¹ τ))`), and the characters `levelCharacter i a ha`
(`[f] ↦ ∏_τ f(τ)^a`) of `Langlands.Endoscopy.Rigid.Gerbe`.

## Declarations

- `levelRDelta i τ y hy`: the element of `R_{E/F}[n](K)` supported at the coset `τ` with value
  the `n`-th root of unity `y`. `levelRDelta_apply` gives its values. `levelRDelta_pow` says that
  `y ↦ levelRDelta i τ y _` is multiplicative in the exponent. `levelRAction_levelRDelta` says that
  `σ` sends the element at `τ` with value `y` to the element at `σ τ` with value `σ(y)`.
- `prod_levelRDelta`: every `f ∈ R_{E/F}[n](K)` is `∏_τ levelRDelta i τ (f τ) _`.
- `units_map_inv_apply`: `σ(σ⁻¹(y)) = y` for `y ∈ Kˣ`, written with `Units.map`.
- `exists_eq_levelCharacter`: for `K` separably closed of characteristic `0` and a character
  `l : LevelU i →* Kˣ` with `l (σ • x) = σ (l x)` for all `σ` and `x`, there are `a : ℕ` and
  `ha : n ∣ a · [Γ : N]` with `l = levelCharacter i a ha`.

## Proof of `exists_eq_levelCharacter`

Let `n` be the order of the level and `ζ` a primitive `n`-th root of unity in `K`
(`HasEnoughRootsOfUnity` holds for separably closed fields in characteristic `0`).

1. Every element of `u_{E/F,n}(K)` is killed by `n`, so `l(levelRDelta 1 ζ)` is an `n`-th root of
   unity, hence a power `ζ^a` of `ζ`.
2. Every `n`-th root of unity `y` is a power `ζ^k`. Since `levelRDelta 1 (ζ^k) = (levelRDelta 1 ζ)^k`,
   the value of `l` at `levelRDelta 1 y` is `y^a`.
3. For the coset `τ` of `σ`, `levelRDelta τ y` is `σ` applied to `levelRDelta 1 (σ⁻¹ y)`.
   Equivariance gives `l(levelRDelta τ y) = σ((σ⁻¹ y)^a) = y^a`.
4. Decomposing `f = ∏_τ levelRDelta τ (f τ)` gives `l [f] = ∏_τ f(τ)^a`.
5. The constant map with value `ζ` is trivial in `u_{E/F,n}(K)`. So
   `1 = ζ^{a · |Γ/N|}`, and `n ∣ a · [Γ : N]` because `ζ` is primitive. The two characters agree
   on the generators `[f]` of the quotient (`QuotientGroup.monoidHom_ext`).
