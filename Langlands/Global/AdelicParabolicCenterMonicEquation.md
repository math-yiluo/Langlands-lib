# A monic central equation for the inducing twist

The setting is a connected reductive group `G` over a number field with a parabolic subgroup `P`, its geometric unipotent radical `U` and a rational Levi subgroup `M`, connected reductive, such that multiplication `M × U → P` is an isomorphism. Smoothness witnesses for `G` and `M` and the commutator witnesses for their archimedean enveloping actions are fixed.

`parabolicCenterMonicEquation` uses one finite parabolic centre map for all infinite slices. Pick a smooth one-parameter subgroup `c` of the infinite points of `M` whose values are central. Its tangent at zero gives an element of the Levi enveloping centre. A monic equation for this element over the image of the ambient centre fixes a degree `n` and ambient central coefficients `z_0, …, z_{n-1}`. These are chosen before the function and the scalar. The conclusion holds for every complex number `κ` and every plot-smooth function `f` on the infinite points of `G` that is left invariant under the infinite points of `U` and satisfies `f(c(t) a) = exp(κ t) f(a)` for all real `t`. For such `f`,

`κ^n f(a) + Σ_i κ^i (z_i f)(a) = 0`

at every infinite point `a`.

For the proof, translate `f` from the right and restrict to the Levi at the identity. Left invariance under the unipotent radical persists under this translation. The exponential covariance along the chosen central curve gives the scalar eigenvalue `κ` on the Levi restriction by differentiation. The one monic algebraic equation becomes a linear equation among the ambient central derivatives after applying the finite parabolic restriction identity. Ambient central derivatives commute with the right translation, so evaluation at the Levi identity gives the same equation at each infinite point.

`parameterTwistCenterMonicEquation` applies this to the height twist `φ_λ(g) = exp(λ(H_P(g))) φ(g)` at an Iwasawa compact `K` of `P`. Its hypotheses are as follows.

- The curve `c` is a smooth central one-parameter subgroup of the infinite points of `M` lying in the canonical positive split-centre subgroup of `M`, and the character logarithm in `P` of `c(t)` is `t • C` for a fixed element `C` of the real character dual of `P`.
- The inducing function `φ` on the adelic points of `G` has plot-smooth infinite slices at every finite adelic point, is left invariant under the adelic points of the unipotent radical, and is split-component equivariant: `φ(a x) = a^{ρ_P} φ(x)` for `a` in the positive split centre of `M`.
- The Iwasawa compact has smooth height pairings: for every complex parameter and every finite adelic point, the pairing of the parameter with the Iwasawa height is smooth in the archimedean variable. This is what makes the infinite slices of `φ_λ` plot-smooth, so that the ambient central operators act on them. The theorem `IsIwasawaCompact.hasSmoothHeightPairings_of_maximalCompact` in `Langlands.Global.AdelicSmoothIwasawaHeight` supplies this condition for a maximal compact subgroup.

The degree and the coefficients depend only on the curve. They are chosen before `φ`, the parameter `λ` and the finite point `b`. The equation then holds on the infinite slice of `φ_λ` at `b`, at every infinite point, with the scalar `κ = ⟨ρ_P + λ, C⟩`. The split-component covariance of the inducing function contributes `ρ_P` and the height twist contributes `λ`; left invariance of the twist under the unipotent radical uses the invariance of both factors.

The logarithmic coordinate `H_P` and the half modulus `ρ_P` follow Delorme (2023), §2, pp. 5–6. The normalized covariance `φ(exp(X) g) = e^{ρ_P(X)} φ(g)` and the twist `φ_λ` are those of §3.1, pp. 9–10. The monic equation with coefficients in the full ambient centre is a derived input, a parabolic centre formulation of the varying infinitesimal action used in §4.2, proof of (4.6), p. 18.
