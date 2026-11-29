# The imaginary modulus line and its ambient unitary character

The module has three results: an injectivity statement for a scalar along a line of imaginary parameters, the ambient split-centre covariance of a continued Eisenstein family along that line, and the automorphy of an ambient imaginary twist.

## The scalar along the line

Let `P` be an affine group scheme of finite type over a field, `base` a real character parameter of `P`, and `C` an element of the real character dual of `P`. The modulus line through `base` consists of the imaginary parameters `λ_t = i (base + t δ)`, where `δ` is the real parameter of the adjoint determinant character of `P` and `t` is real. `injective_monicScalar_modulusLine` proves that the scalar

`κ(t) = ⟨ρ_P + λ_t, C⟩`

is injective in `t` whenever `C` is nonzero on the adjoint determinant character. The scalar is affine in `t` with slope `i C(det Ad_P)`. Here `ρ_P` is the half-modulus parameter, so `κ(t)` is the evaluation of `ρ_P + λ_t` at the logarithmic direction `C`.

## Ambient covariance

`EisensteinModulusLineCovarianceStatement` has the following hypotheses. The group `G` is connected reductive over a number field, with a parabolic `P`, a Levi `M` and a split component carrying a compatible `ParabolicRootPresentation`, and `K` is an Iwasawa compact for `P`. The inducing function `φ` on the adelic points of `G` satisfies the normalized split-component law

`φ(a x) = a^{ρ_P} φ(x)`

for `a` in the positive split centre of `M`. The family `E(λ)` is indexed by the whole complex parameter space of `P`, and `D` is a set of complex parameters containing every imaginary parameter. The analytic hypothesis `IsMeromorphicInCoordinatesOn` is global: for each adelic point `g`, the scalar function `λ ↦ E(λ)(g)` is meromorphic in linear coordinates on the whole complex parameter space, with `D` as its set of holomorphy. In every linear coordinate system this means that `D` is open and dense, that the function is holomorphic on `D`, and that every point of the parameter space, in `D` or not, has a connected open neighbourhood `W` carrying a holomorphic scalar function, not identically zero on `W`, whose product with `λ ↦ E(λ)(g)` agrees on `D ∩ W` with a function holomorphic on `W`. The definition also includes finite-dimensionality of the parameter space. The same `D` serves every `g`. Finally there is a regularity bound `R` such that `E(λ)` equals `eisensteinSeries φ λ`, the totalized defining Eisenstein sum of `φ` at the compact `K`, at every parameter that is `R`-regular in the positive chamber of the root presentation; such parameters need not lie in `D`.

The conclusion is that for every real `base` there is one real character parameter `w` of `G`, independent of `t`, such that

`E(λ_t)(z x) = z^{i w} E(λ_t)(x)`

for every real `t`, every `z` in the canonical positive split-centre subgroup of `G`, and every adelic point `x`. `eisensteinModulusLineCovariance` proves this statement.

The normalized law on `φ` is a hypothesis of the statement, in addition to the global meromorphy with holomorphy set `D` and the agreement on the regular region; the proof uses it through the split-centre covariance of the defining sum. The global meromorphy is what relates the values at the imaginary parameters to the defining sum on the regular region, which is not assumed to meet `D`.

For the proof, the canonical ambient split centre factors through the Levi split component of the root presentation. Its composite into the parabolic is central because the parabolic inclusion is a monomorphism, so the adjoint determinant restricts trivially to it. The restriction of `λ_t` to the ambient split centre is therefore independent of `t`. Restriction of rational characters of `G` to the canonical split centre is injective with finite-index image, so its real scalar extension is an equivalence, and its inverse gives `w`. Pullback of parameters commutes with the imaginary inclusion. The split-centre covariance of the continued family, `eisensteinContinuation_splitCentre_mul`, holds on the holomorphy domain and gives the equation.

## The ambient twist

`ambientImaginaryTwistAutomorphic` proves that multiplying an automorphic function `ψ` on `G` by the ambient character `x ↦ x^{i w}` gives an automorphic function, for a maximal compact subgroup and a closed matrix realization. It is the full-group height twist for the identity parabolic and applies the automorphy theorem for full-group parameter twists. The theorem asserts automorphy only. The definition of an automorphic function used here includes no split-centre transformation law. If `ψ` transforms under the positive split centre by a character, the twist transforms by the product of that character and the twisting character `z ↦ z^{i w}`. Thus the twist has the character selected by the covariance result exactly when `ψ` is invariant under the positive split centre. This module does not state that consequence as a theorem. The character logarithm of `G` vanishes on norm-one points, so the twisting character is one there and the twist has the values of `ψ` on norm-one representatives.

## Source

Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023), 109107. The normalized law `φ(exp(X) g) = e^{ρ_P(X)} φ(g)` for `X` in `a_P` and the height twist `φ_λ(g) = e^{λ(H_P(g))} φ(g)` are in §3.1, p. 9. The Eisenstein series of square-integrable inducing data are in §4.1, p. 16, where (4.1) is the Levi-slice identity. The ambient covariance `F(exp(X) g, λ) = e^{λ(X)} F(g, λ)` for `X` in `a_G` is the second condition of (4.5), §4.2, p. 17. The proof of (4.6), pp. 17–18, fixes a central slice of the pairing with a square-integrable test `ψ` and takes `z` in the centre of the enveloping algebra of the derived algebra `[g_∞, g_∞]`, with `z*` annihilating `ψ`; for an eigenfunction `φ` of the ambient enveloping centre it uses the polynomial `p_z` on the imaginary parameters with `R_z E_P(·, φ, λ) = p_z(λ) E_P(·, φ, λ)`, the infinitesimal-character polynomial of `z`, and a choice of `z` with `p_z` not identically zero.

The results of this module are derived and do not compute `p_z`. The covariance statement is the specialization of the second condition of (4.5) to the modulus line, with `w` independent of the line coordinate. The scalar `κ(t) = ⟨ρ_P + λ_t, C⟩` is not Delorme's `p_z(λ_t)`: it is the evaluation of the exponent `ρ_P + λ_t` of the twisted inducing function at one logarithmic direction `C` of `P`, and `injective_monicScalar_modulusLine` proves only its injectivity in `t`. It is the varying scalar for a derived comparison in a central direction of the Levi, separate from Delorme's use of `p_z`; this module carries out no such comparison and states no identity between `κ` and `p_z`.
