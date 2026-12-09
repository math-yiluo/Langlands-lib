# The two sides of the adjoint identity as integrals of the coefficient function

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.CoefficientIntegrals`.
Notation as in `CoefficientFunction` and `SliceIntertwining`; `t = w' w`, the measures `μK i` on
the compact blocks are finite, and `Ψ` is the coefficient function of `f ∈ I(π, s)` and
`g ∈ I(σπ, σ(−s̄))`.

- `exists_bound_of_continuous_compact`, `continuous_orbitWeight`: bounded continuity of the
  weights of the orbit functionals.
- `eval_slice_intertwining_forward`: for a tensor datum `D` and `k ∈ K`,
  `D.eval (leviPullback σ (slice σB (σ s) (A f) k)) = ∫_x D.eval (slice B s f (w⁻¹ n(x) k)) dx`.
  The left side is `D.eval` of `m ↦ ∫_x slice B s f (w⁻¹ n(x) k) m`
  (`slice_intertwining_forward`), and the exchange is `TensorDatum.eval_integral` with the joint
  integrability `integrable_levi_inversion` for `φ = f` (the integrability of the intertwining
  integrand is part of `IsIntertwiningIntegral`, and `f` is `K`-finite); the inducing character at
  `y κ` equals that at `y` (`inducingCharacter_mul_compact`).
- `eval_slice_intertwining_reverse`: the same for `A'` and `g`, with
  `slice_intertwining_reverse`, for the shape `σB` and the compact family `κ ↦ σ κ`.
- `pairing_forward`: `H(g(k), (A f)(k)) = ∫_x Ψ(w⁻¹ n(x) k) dx`. By
  `apply_eq_apply_leviPullback` and `TensorDatum.apply_eq_eval` the left side is
  `Du.eval (leviPullback (A f)(k))` for a datum `Du` of the pulled-back value of `g` at `k`;
  `eval_slice_intertwining_forward` turns it into an integral, and at `z = w⁻¹ n(x) k` the value
  of `g` at `w z = n(x) k` is its value at `k` (invariance under `U_{σB}`), so the integrand is
  `Ψ(z)` (`coefficientFunction_of_gValue_eq`).
- `pairing_reverse`: `H₀((A' g)(k), f(t k)) = ∫_y Ψ(t⁻¹ n'(y) k) dy`. By Hermitian symmetry
  (`apply_eq_conj_apply`) the left side is `conj (Df.eval ((A' g)(k)))` for a datum `Df` of
  `f(t k)`; `eval_slice_intertwining_reverse` and `integral_conj` turn it into an integral, and at
  `z = t⁻¹ n'(y) k` the value of `f` is `f(t k)` (`t⁻¹ n'(y) t ∈ U_B`,
  `reverseRadicalPoint_mem_source`, and `t² = 1`) while `w z = w'⁻¹ n'(y) k`, so the integrand is
  `Ψ(z)` (`coefficientFunction_of_slice_eq`).

## Mathematical content

These identities express the two sides `⟨g, A f⟩` and `⟨A' g, f⟩` of the adjoint identity, at a
point of `K`, as integrals of the same function `Ψ` over the forward and the reverse radical.
This route belongs to the Library's proof of the unnormalized adjoint identity from the bridge
(module `UnnormalizedAdjointReductionProof`); the adjoint property itself, for the normalized
operators, is stated without proof in Mœglin–Waldspurger 1989, §I.1 (4), printed pp. 607–608.
