# Normalized constant terms of spherical functions

Let `C` be a similitude model over a topological ring `S`, `P` a standard Levi shape with
standard Levi `M`, parabolic radical `N_P` and Levi Borel radical `N ∩ M`, and `θ` an
endomorphism of `C.G` preserving the hyperspecial subgroup `K`. For a Schwartz–Bruhat
function `f` on `C.G` invariant on both sides under `K`, this module computes the
normalized constant term `C.normalizedConstantTerm P θ f` of the module
`Langlands.BaseChange.Unitary.SimilitudeConstantTermDescent`, shows that it is a spherical
Schwartz–Bruhat function on the Levi, and that its Levi Satake transform equals the Satake
transform of `f`. This is the constant-term compatibility of Satake transforms (Haines,
Equation (3.3.2) and Corollary 3.3.2, pp. 16–17,
[Haines 2009, arXiv v3](https://arxiv.org/abs/0808.3426v3)), in the normalizations of the
Library.

## The constant term

- `isLocallyConstant_of_mul_right_invariant`: a function invariant under right translation
  by an open subgroup is locally constant.
- `setIntegral_K_conj_of_biInvariant`: the twisted average
  `∫_K f(k⁻¹ x θ(k)) dk` over `K`, which has volume one, equals `f(x)`.
- `normalizedConstantTerm_eq`: hence the normalized constant term at a Levi element `m` is
  `δ_P(m)^{1/2} ∫_{N_P} f(m u) du`, with `δ_P = C.parabolicModulus P` and the Haar measure
  `C.parabolicRadicalHaar P`. The twisting `θ` no longer appears.
- `integrable_mul_left`: translates of a Schwartz–Bruhat function restricted to a closed
  subgroup are integrable against any measure finite on compact sets.
- `hasCompactSupport_normalizedConstantTerm`: the support is contained in the image under
  the Levi projection `parabolicLevi` of the compact set `supp f ∩ P`, because the Levi
  projection of `m u` is `m` for `u ∈ N_P`.
- `normalizedConstantTerm_mul_right`, `normalizedConstantTerm_mul_left`: invariance under
  the integral points of the Levi on both sides. Left invariance follows from left
  invariance of `f`, since integral Levi elements have parabolic modulus one
  (`parabolicModulus_eq_one_of_mem_K`). For right invariance by an integral `k`, write
  `m k u = m (k u k⁻¹) k`; conjugation by `k` preserves the Haar measure of `N_P`
  (`map_parabolicConj_of_parabolicModulus_eq_one`) and `f` is right invariant under `k`.
- `normalizedConstantTerm_mem`: the normalized constant term is a Schwartz–Bruhat function
  on the standard Levi: it is locally constant by right invariance under the open
  subgroup `(C.leviLevel P).subgroup`, and compactly supported.
- `mem_biInvariant_of_eq_normalizedConstantTerm`: a Schwartz–Bruhat function equal to the
  normalized constant term is invariant on both sides under `(C.leviLevel P).subgroup`.

## The Satake transform

Assume that some unit `y` of `S` has powers with scalar images tending to zero (for a
local field, a uniformizer).

- `leviSatake_integrand_eq`: for a diagonal similitude `t`,
  `(∫_{N ∩ M} f_P(t u) du) δ_{B_M}(t)^{1/2} = (∫_N f(t n) dn) δ_B(t)^{1/2}`. On `N ∩ M` the
  parabolic modulus is one (`parabolicModulus_eq_one_of_mem_leviBorelRadical`), so
  `f_P(t u) = δ_P(t)^{1/2} ∫_{N_P} f(t u v) dv`. The integral over `N` splits as an iterated
  integral over `(N ∩ M) × N_P` by `map_radicalEquiv_prod` and Fubini's theorem, and
  `δ_B(t) = δ_{B_M}(t) δ_P(t)` by `borelModulus_eq_mul`.
- `leviSatakeTransform_eq_satakeTransform`: if `f_P` equals the normalized constant term,
  then `C.leviSatakeTransform P f_P χ = C.satakeTransform f χ` for every character `χ` of
  the diagonal torus, by integrating the previous identity against `χ` over the torus.
