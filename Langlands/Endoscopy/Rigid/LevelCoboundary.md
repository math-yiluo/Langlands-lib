# Finite-level cocycles of `u` that become coboundaries two levels down

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184
(2016), 559–632 (source id `kaletha-rigid-inner-forms-2016`), proof of Theorem 3.1
(printed p. 571). The objects are those of `Langlands.Endoscopy.Rigid.Gerbe`; the auxiliary
maps `levelConst`, `levelInv`, `levelNorm` and the lemmas on them are in
`Langlands.Endoscopy.Rigid.LevelTransition`. Throughout `K/F` is Galois, `Γ = Gal(K/F)`, and
a level `j = (N, n)` stands for `(E/F, n)` with `N = Gal(K/E)`.

Kaletha proves `H¹(Γ, u) = 0` by showing that for every level `l` there are levels
`k > j > l` such that `H¹(Γ, u_k) → H¹(Γ, u_l)` is zero. By the exact sequence
`H¹(Γ, R_k) → H¹(Γ, u_k) → H²(Γ, μ_{n_k})` it suffices that `H²(Γ, μ_{n_k}) → H²(Γ, μ_{n_j})`
and `H¹(Γ, R_j) → H¹(Γ, R_l)` vanish. For the second, Shapiro's lemma and Kummer theory
identify `H¹(Γ, R_j)` with `E_j^×/E_j^{×n_j}` and the transition map with the norm
`N_{E_j/E_l}`, and `j` is chosen with `N_{E_j/E_l}(E_j^×) ⊆ E_l^{×n_l}`. This file carries out
both steps on explicit cochains, with `n_l = n_j` and `k = (N_j, n_j [Γ : N_j])`; the norm
condition enters as a hypothesis of the Shapiro step. In the step from `k` to `j` the
vanishing on `H²(Γ, μ)` is replaced by a norm map, Hilbert 90 and the existence of `n`-th
roots, so no `H²` appears.

## Hilbert 90 for crossed homomorphisms into `Kˣ`

- `toMul_unitsModule_ρ`, `isLocallyConstant_units_map`: the action of `Γ` on the
  representation `unitsModule F K` is `Units.map σ`, and `σ ↦ σ(e)` is locally constant.
- `exists_eq_of_crossedHom_openSubgroup`: for an open subgroup `U` of `Γ`, every locally
  constant `f : U → Kˣ` with `f(gh) = f(g) · g(f(h))` is `g ↦ g(b)/b` for some `b ∈ Kˣ`. This
  is the vanishing of `H¹(U, Kˣ)` (`isZero_cohomology_one_res_unitsModule`, Hilbert 90 for
  the fixed field of `U`) turned into an explicit statement by
  `exists_eq_sub_of_crossedHom`.
- `exists_eq_of_crossedHom`: the same for `Γ` itself (`U = Γ`).

## From `u_{E/F, n[E:F]}` to `R_{E/F}[n]`

`Level.card j` is the index `[Γ : N]` as a positive integer.

`exists_levelR_cocycle_lift`: let `j = (N, n)`, `D = [Γ : N]` and `k = (N, nD)`
(`j.scale j.card`), and assume every unit of `K` has an `n`-th root. For every locally constant
`1`-cocycle `z : Γ → u_k(K)` there is a locally constant `1`-cocycle `y : Γ → R_{E/F}[n](K)`
whose class in `u_j(K)` is the transition image of `z`.

Proof as implemented. Lift `z` to `z̃ : Γ → R_k = Maps(Γ/N, μ_{nD})` through a fixed section of
the quotient map. Because `z` is a cocycle, `z̃(σ) · σz̃(τ) = z̃(στ) · c(σ, τ)` with a constant
`c(σ, τ) ∈ μ_{nD}`. Apply the norm `w(σ) = ∏_{x ∈ Γ/N} z̃(σ)(x)`: it is `Γ`-equivariant and
sends the constant `c` to `c^D`, so `w(σ) · σw(τ) = w(στ) · c(σ, τ)^D`, and `w(σ)^{nD} = 1`.
Hence `σ ↦ w(σ)^n` is a crossed homomorphism into `Kˣ`, and by Hilbert 90 equals
`σ(β)/β`. Choose `γ` with `γ^n = β` and put `v(σ) = w(σ) · (σ(γ)/γ)⁻¹`; then `v(σ)^n = 1`
and `v(σ) · σv(τ) = v(στ) · c(σ, τ)^D`. Finally `y(σ) = z̃(σ)^D · v(σ)⁻¹` (the transition map
`k → j` is `f ↦ f^D` by `transitionMaps_scale`, and the constant `v(σ)` is subtracted along the
diagonal): the defects `c(σ, τ)^D` cancel, so `y` is a cocycle with values in `R_j`, and its
class modulo the diagonal is the transition image of `z(σ)`.

## The Shapiro step

`exists_transitionMaps_eq_coboundary`: let `l ≤ j` be levels of the same order `n`, and
assume that for every `e ∈ Kˣ` fixed by `N_j` the product `∏ τ(e)`, over the cosets
`τ N_j ⊆ N_l` (the fibre of `Γ/N_j → Γ/N_l` over the trivial coset, with `levelInv` choosing
representatives), is the `n`-th power of an element fixed by `N_l`. This is the condition
that `N_{E_j/E_l}(e)` is an `n`-th power in `E_l^×`. Then for every locally constant
`1`-cocycle `y : Γ → R_{E_j/F}[n](K)` there is `g ∈ R_{E_l/F}[n](K)` with
`p(y(σ)) = σ(g) · g⁻¹` for all `σ`, where `p` is the transition map `j → l`.

Proof as implemented (an explicit Shapiro lemma).
1. For `ν ∈ N_j`, `ν` fixes the trivial coset, so `ν ↦ y(ν)(N_j)` is a locally constant
   crossed homomorphism `N_j → Kˣ`; Hilbert 90 on the open subgroup `N_j` gives
   `y(ν)(N_j) = ν(β)/β`. Since `y(ν)(N_j)^n = 1`, the element `e = β^n` is fixed by `N_j`.
2. Define `b(σN_j) = σ(β) · y(σ)(σN_j)⁻¹`, using a representative of each coset; the cocycle
   identity and step 1 show that the value does not depend on the representative, and then
   that `y(τ) = τ(b) · b⁻¹` for every `τ`. As `y` takes values in `μ_n`,
   `b^n = (σN_j ↦ σ(β^n))`, the invariant map `levelInv j e`.
3. The transition image of the invariant map `levelInv j e` is invariant, hence equal to
   `levelInv l` of its value at the trivial coset, which is the product in the hypothesis
   (the exponent `n_j / n_l` is `1`); by the hypothesis it is `levelInv l (g₀)^n` with `g₀`
   fixed by `N_l`. So `g = p(b) · (levelInv l g₀)⁻¹` satisfies `g^n = 1`, i.e.
   `g ∈ R_{E_l/F}[n]`, and since `levelInv l g₀` is `Γ`-invariant,
   `p(y(σ)) = σ(p(b)) · p(b)⁻¹ = σ(g) · g⁻¹`.
