# A rigid `SL₂` cocycle with non-trivial restriction to `u`

Module `Langlands.Endoscopy.Rigid.SL2RigidExistence`, namespace `Langlands.Endoscopy.Rigid.SL2`.

## Main result

`exists_restrictCocycle_ne_one (hinv : IsLocalInvariant F K inv) (W : UExtension F K)
(hW : W.IsCanonical inv) : ∃ z : RigidCocycle W (SpecialLinearGroup (Fin 2) K) center,
restrictCocycle W z ≠ 1`, for `F` a nonarchimedean local field of characteristic `0` and `K` a
separable closure of `F`. It provides the non-trivial class of `H¹(u → W, μ₂ → SL₂)` used in
`Langlands.Endoscopy.Rigid.SL2RigidH1Proof`.

Mathematical origin: the non-trivial class of `H¹(Γ, PGL₂)` is the class of the quaternion
division algebra over `F`, and by T. Kaletha, *Rigid inner forms of real and p-adic groups*,
Ann. of Math. 184 (2016) (source id `kaletha-rigid-inner-forms-2016`), Proposition 3.6, every
class of `H¹(Γ, G/Z)` lifts to `H¹(u → W, Z → G)`. The module writes down an explicit cocycle of
`Γ` in `SL₂(K)/μ₂` for the quaternion algebra `(ϖ, b)` and lifts it.

## The quaternion cocycle

- `uniformizer_not_isSquare`: the uniformizer `ϖ` (`LocalField.uniformizer F`) is not a square,
  since its valuation `1` is odd.
- `exists_not_sq_sub_mul_sq`: some `b ∈ F` is not of the form `x² − ϖ y²`. This is the
  non-triviality of the Hilbert symbol `(ϖ, ·)`: the Library theorems
  `Langlands.LocalClassField.exists_hilbertSymbol_eq_neg_one` and
  `Langlands.LocalClassField.hilbertSymbol_eq_neg_one_iff` (module
  `Langlands.ClassFieldTheory.Local.HilbertSymbol`), applied to the universe-`0` model
  `Shrink F` of `F` and transported back along `Shrink.ringEquiv`.
- `eq_zero_of_norm_eq_mul_norm`: for a non-square `p` of a field `k` and `b` not of the form
  `x² − p y²`, `P² − pQ² = b(R² − pS²)` forces `P = Q = R = S = 0`. It uses
  `eq_zero_of_sq_sub_mul_sq_eq_zero`: `x² − p y² = 0` only for `x = y = 0`.
- `quotientAction`: the Galois action on `SL₂(K) ⧸ μ₂` induced by the entrywise action
  (`smul_mk`).
- `quatMatrix b μ h = μ · [[0, b], [1, 0]] ∈ SL₂(K)` for `μ² b = −1`. Its class modulo `μ₂` is
  Galois invariant when `b ∈ F` (`smul_mk_quatMatrix`) and has square `1` modulo `μ₂`
  (`mk_quatMatrix_mul_self`).
- `quatCocycleFun α M σ` is `1` if `σ α = α` and the class of `M` otherwise, where `α² = ϖ`.
  It is a cocycle (`quatCocycleFun_mul`), because `σ ↦ (σ α = α)` is a character of `Γ` of order
  `2` (`apply_eq_or_eq_neg`, `exists_apply_eq_neg`). It is locally constant
  (`isLocallyConstant_quatCocycleFun`).
- `not_coboundary`: let `a ∈ F` be a non-square with `α² = a`. If `b` is not of the form
  `x² − a y²`, the quaternion cocycle is not a coboundary. Suppose it equals `σ ↦ g⁻¹ σ(g)`
  modulo `μ₂`, and put `Y = g⁻¹ E₀₀ g`, a non-zero matrix of determinant `0`. Then `Y` is fixed
  entrywise by every `σ` with `σ α = α`, so `Y₀₀ = P + Qα` and `Y₁₀ = R + Sα` with
  `P, Q, R, S ∈ F` (`exists_eq_add_mul_of_fixed`). For `σ₀` with `σ₀ α = −α`, the descent equation
  `M σ₀(Y) = Y M` gives `Y₁₁ = P − Qα` and `Y₀₁ = b(R − Sα)`. Then `det Y = 0` becomes
  `P² − aQ² = b(R² − aS²)`, so `P = Q = R = S = 0` by `eq_zero_of_norm_eq_mul_norm`. That makes
  `Y = 0`, a contradiction. `conj_of_mem_center` handles the ambiguity by `±1`, and
  `mk_eq_mk_of_coe_eq_smul` compares classes modulo `μ₂`.

## Proof of the main result

Choose `b` by `exists_not_sq_sub_mul_sq`, and `α` with `α² = ϖ` and `μ` with `μ² = −b⁻¹` in the
separably closed field `K` (characteristic `0`). The quaternion cocycle defines a locally
constant class in `H¹(Γ, SL₂(K)/μ₂)`. The Library theorem `toQuotientH1_surjective` (module
`Langlands.Endoscopy.Rigid.QuotientMapSurjective`) lifts it to a rigid cocycle
`z ∈ Z¹(u → W, μ₂ → SL₂)`. Its hypothesis on `H²` is the first clause of the Library theorem
`Langlands.Endoscopy.Rigid.classMapStatement` for the canonical `W`, and the centre is finite
(`Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity`). If `restrictCocycle W z = 1`, then
`rigidH1_mk_eq_trivial_of_restrictCocycle_eq_one` (with `sl2_hilbert90`) makes the class of `z`
trivial, so its image, the quaternion cocycle, is a coboundary. This contradicts
`not_coboundary`.
