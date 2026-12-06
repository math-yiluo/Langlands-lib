# Smooth conjugation averages on the Harris norm-one section

The setting is a rational algebra `A` with involution `σ` that is finite-dimensional over `ℚ`. `G₁` is the norm-one section `normOne σ` of the real similitude group. A function on `G₁` is smooth (`IsSmoothOnNormOne`) when, in every finite real linear coordinate system `c` of `ℝ ⊗_ℚ A`, it agrees near each point with a function that is smooth on an open coordinate set.

`NormOneSmoothCompactExtensionStatement σ` says the following. Let `f` be a smooth compactly supported function on `G₁` and let `c` be any such coordinate system. Then a single smooth, compactly supported function `φ` on the coordinate space satisfies `φ (c g) = f g` for every `g ∈ G₁`. `normOneSmoothCompactExtension` proves it by applying `Langlands.Analysis.smoothCompactExtension` to the continuous coordinate map of `G₁`, using the local extensions provided by smoothness.

`ConjugationAverageSmoothStatement σ` says the following. Let `μ` be a measure on `G₁` that is finite on compact sets, and let `b` be a continuous compactly supported real weight. If `f` is smooth and compactly supported on `G₁`, then the average

`y ↦ ∫ b(g) f(g⁻¹ y g) dμ(g)`

is smooth on `G₁`. Averages of this form are the tests used in semisimple descent of orbital integrals, where a compactly supported weight replaces integration over a quotient by the centralizer.

`conjugationAverageSmooth` proves this. Fix coordinates `c`. First choose the global smooth compactly supported extension `φ` of `f`. In these coordinates, conjugation by `g` is the linear map `v ↦ c(g⁻¹ · c⁻¹(v) · g)` on the real algebra. It varies continuously with `g` because multiplication in `ℝ ⊗_ℚ A` is continuous in its module topology. Since the integrand vanishes outside the closed support of `b`, the average equals the integral over that compact set of `b(g) φ(L_g v)`, evaluated at `v = c(y)`. The compact linear-parameter integral `Langlands.Analysis.compactLinearParameterIntegral` shows that this integral is a smooth function of `v` on the whole coordinate space.
