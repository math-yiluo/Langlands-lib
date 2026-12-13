# Scaling the additive character of the rank-two Whittaker coefficient

`Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerCharacterScaling` shows how the
Whittaker coefficient `borelWhittakerCoefficient` of a function on a cover of `GL₂(𝔸_K)` changes
when the additive character `ψ` of `𝔸_K` is replaced by `x ↦ ψ(a x)` for some `a ∈ Kˣ`.

## Statements

- `adeleQuotientMulLeft a`: multiplication by `a ∈ K` on `𝔸_K / K`, the map induced by
  `x ↦ a x` on `𝔸_K` (which maps `K` into `K`). `continuous_adeleQuotientMulLeft`,
  `adeleQuotientMulLeft_mul` and `adeleQuotientMulLeft_one` give its continuity and
  `m_a ∘ m_b = m_{ab}`, `m_1 = id`.
- `map_matrixQuotientHaar_mulLeft`: for `a ≠ 0`, entrywise multiplication by `a` preserves the
  Haar probability measure `matrixQuotientHaar K m k` on the `m × k` matrices over `𝔸_K / K`.
- `matrixQuotientMulLeftHomeomorph`: the same entrywise multiplication as a homeomorphism, with
  inverse the multiplication by `a⁻¹`.
- `kpRankTwoWhittakerLocalJacquetIntegral_scale`: the local version, for the Jacquet integral
  `kpRankTwoWhittakerLocalJacquetIntegral` over any field `F`. If `m u(x) m⁻¹ = u(a x)`,
  `f₀(w₀ m⁻¹ w₀⁻¹ g) = c f₀(g)` for all `g`, and `μ.map (a ·) = cμ • μ`, then the integral for
  `x ↦ ψ(a x)` at the translate `m⁻¹ h` is `c · cμ` times the integral for `ψ` at `h`: write
  `u(x) m⁻¹ = m⁻¹ u(a x)`, move `w₀ m⁻¹ w₀⁻¹` to the left of `f₀`, and substitute `y = a x`.
- `borelWhittakerCoefficient_rankTwo_eq_blockWhittakerAverage`: in rank two the Whittaker
  coefficient along a lift family `U` is the twisted block average over the lift of the upper
  unipotent radical of block shape `(1, 1)`; the average over the shape `(2, 0)` is the function
  itself.
- `borelWhittakerCoefficient_rankTwo_congr_liftFamily`: when the kernel of `p` is central and
  killed by a positive integer, two lift families over `p` and `s` give the same rank-two
  Whittaker coefficient, since a continuous lift of the upper unipotent radical is unique
  (`IsUnipotentLift.unique`).
- `borelWhittakerCoefficient_rankTwo_scale`: let `p : E →* GL₂(𝔸_K)` have central kernel killed by
  a positive integer, let `U` be a lift family over `p` and the lift `s` of `GL₂(K)`, let `φ` be
  left invariant under `s`, and let `ψ` be trivial on `K`. For `a ∈ Kˣ`,

  `W^{ψ(a ·)}(φ)(e) = W^ψ(φ)(s(diag(a, 1)) e)`.

## Proof

Write `t = diag(a, 1)` and `u` for the lift of the upper unipotent radical. The lift of a
unipotent element is determined by its projection, so conjugation by `s(t)⁻¹` carries `u(x)` to
`u(a⁻¹ x)` (`conj_unipotentLift_of_diagonal`); with the left invariance of `φ` under `s`,

`φ(u(x̃) s(t) e) = φ(s(t) u(a⁻¹ x̃) e) = φ(u(a⁻¹ x̃) e)`.

In the integral over `𝔸_K / K` defining `W^ψ(φ)(s(t) e)`, substitute `x = a y`. The substitution
preserves the Haar probability measure (`map_matrixQuotientHaar_mulLeft`: the image of a finite
Haar measure under a continuous surjective homomorphism is a Haar measure, and two Haar
probability measures agree). The chosen lift of `a y` differs from `a` times the chosen lift of
`y` by an element of `K`, on which `ψ` is trivial, and the integrand does not depend on the chosen
lift (`constantTermIntegrand_mk`). The result is the integral defining `W^{ψ(a ·)}(φ)(e)`.

## Use

In the study of the rank-two Kazhdan–Patterson cover (*Metaplectic forms*, §II.3), the
Whittaker coefficients are taken for an additive character `ψ` of `𝔸_K` trivial on `K`, and every
such nontrivial character has the form `x ↦ ψ₀(a x)` with `a ∈ Kˣ` for a fixed nontrivial `ψ₀`
(`AdelicAdditiveDualityStatement`). The lemma transports statements about Whittaker coefficients
of automorphic functions between the two characters.
