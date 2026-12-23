# Independence of the class of `levelCocycle` from the choices

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016)
(source id `kaletha-rigid-inner-forms-2016`), §4.2 (`H¹(Γ, Maps(Γ_{E/F}, Kˣ)) = 0` and the
cochain `α` splitting the image of `ξ_s` modulo constants) and §4.6 (the proof of Theorem 4.8, where
the class attached to `ȳ` is checked not to depend on the choices). The theorems are the
well-definedness statements of that construction, written for the cocycle `levelCocycle` of
`Langlands.Endoscopy.Rigid.TorusRigidCocycle`.

The module builds on `Langlands.Endoscopy.Rigid.TorusRigidCocycle` (`levelCocycle`,
`D.IsLevelSplitting`, `sectionCocycle_eq_of_ratio`, `sectionCocycle_congr`),
`Langlands.Endoscopy.Rigid.LevelCoboundary` (Hilbert 90 in the form
`exists_eq_of_crossedHom_openSubgroup`) and `Langlands.Endoscopy.Rigid.LiftLevel`
(`torusAction_out_mul`).

## Shapiro's lemma

- `levelMaps_exists_coboundary j y hyc hcoc`: every locally constant `1`-cocycle
  `y : Γ → Maps(Γ_{E/F}, Kˣ)` (`y(στ) = y(σ) · σ(y(τ))`) is `τ ↦ τ(b) b⁻¹` for some
  `b ∈ Maps(Γ_{E/F}, Kˣ)`. The proof applies Hilbert 90 for `K/E` to `ν ↦ y(ν)(1)` on the open
  subgroup `Gal(K/E)`, giving `β`, and sets `b(x) = x̃(β) · y(x̃)(x)⁻¹` for the chosen
  representative `x̃` of `x ∈ Γ_{E/F}`.

## The evaluation as a function of `λ`

`levelEval_add`, `levelEval_neg`, `levelEval_zero`, `levelEval_zsmul`: `λ ↦ Ψ_λ(f)` is a group
homomorphism `Y → S(K)`. `levelEval_nsmul`: `Ψ_{kλ}(f) = Ψ_λ(f^k)` for `k ∈ ℕ`.

## Independence of the level splitting

- `isLevelSplitting_ratio`: for two level splittings `α, α'` the ratio `β = α'/α` satisfies
  `σ(β(τ)) β(στ)⁻¹ β(σ) ∈ Kˣ` (a constant map) for all `σ, τ`.
- `levelCocycle_eq_of_splitting`: let `μ ∈ Y` be fixed by `Gal(K/E)` with `∑_b bμ = 0` and
  `λ = [E : F] μ`. Then the class in `RigidH1` of `levelCocycle` for `(λ, α)` equals the class for
  `(λ, α')`. In the proof, `β^{[E:F]}` divided by the constant map of the norm of `β` is a
  locally constant `1`-cocycle in `Maps(Γ_{E/F}, Kˣ)`, hence `σ ↦ σ(g) g⁻¹` by
  `levelMaps_exists_coboundary`; with `Ψ_λ(β) = Ψ_μ(β^{[E:F]})` (`levelEval_nsmul`) and `Ψ_μ`
  trivial on constant maps, the two splittings `σ ↦ Ψ_λ(α(σ))` and `σ ↦ Ψ_λ(α'(σ))` differ by
  `a⁻¹ σ(a)` with `a = Ψ_μ(g)`, and `sectionCocycle_eq_of_ratio` applies.

## Independence of the representative of `ȳ`

Here the level `i = (E/F, n)` is one whose subgroup `Gal(K/E)` acts trivially on `Y`.

- `levelRight i τ`: right translation `f ↦ (b ↦ f(b τ⁻¹))` on `Maps(Γ_{E/F}, Kˣ)`, a
  homomorphism (`levelRight_apply`); it fixes constant maps (`levelRight_levelConst`) and commutes
  with the Galois action (`smul_levelRight`).
- `levelEval_torusAction`: `Ψ_{τy}(f) = Ψ_y(levelRight i τ f)`.
- `exists_levelEval_coboundary`: if `γ : Γ → Maps(Γ_{E/F}, Kˣ)` is locally constant with
  `σ(γ(τ)) γ(στ)⁻¹ γ(σ)` constant for all `σ, τ`, and `m` lies in the augmentation submodule
  `I Y = span_ℤ {τy − y}`, then `σ ↦ Ψ_m(γ(σ))` is `σ ↦ a⁻¹ σ(a)` for some `a ∈ S(K)`. For
  `m = τy − y` the map `σ ↦ levelRight i τ (γ σ) · (γ σ)⁻¹` is a `1`-cocycle (the constants cancel),
  hence a coboundary by `levelMaps_exists_coboundary`, and `Ψ_y` of it is `Ψ_m(γ(σ))` by
  `levelEval_torusAction`; sums and integer multiples of such `m` follow by induction on the span.
- `isLevelSplitting_pow`: for a level splitting `α`, the cochain `σ ↦ α(σ)^n` is a cocycle modulo
  constant maps, because the representative in `R_{E/F}[n](K)` has `n`-th power `1`.
- `levelCocycle_eq_of_sub`: for `λ' = λ + n m` with `m ∈ I Y` (both `λ, λ'` fixed by `Gal(K/E)`
  with `∑_b bλ = ∑_b bλ' = 0`), the classes of `levelCocycle` for `(λ, α)` and `(λ', α)` agree:
  `levelHom i λ' = levelHom i λ` (`levelEval_order_zsmul_eq_one`), and the two splittings differ
  by `Ψ_m(α(σ)^n) = a⁻¹ σ(a)` (`exists_levelEval_coboundary` applied to `σ ↦ α(σ)^n`).

## Independence of the level

- `isLevelSplitting_transitionMaps`: for `i ≤ j`, the image `σ ↦ p(α(σ))` of a level splitting
  at level `j` under the transition map `p = transitionMaps h` is a level splitting at level `i`.
- `levelCocycle_transition`: for `i ≤ j` and `λ_j = (n_j / n_i) λ_i`, the cocycle `levelCocycle`
  of `(j, λ_j, α)` equals the cocycle of `(i, λ_i, p ∘ α)` (an equality of cocycles, by
  `levelHom_transition` and `levelEval_transitionMaps`).
