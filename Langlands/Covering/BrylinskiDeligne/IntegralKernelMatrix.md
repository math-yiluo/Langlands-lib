# The full Steinberg group in the matrix representation of the Chevalley model

The module `Langlands.Covering.BrylinskiDeligne.IntegralKernelMatrix` (namespace
`LocalSplitCover.IntegralKernel`) replaces the projection `π : St → C(k)` of the full Steinberg
group by a matrix projection `mat : St → GL_r(k)` with the same kernel, so that conjugation
formulas and triangularity can be read on matrices. The field `k` is arbitrary and `r = CD.toChevalleyData.n`
is the dimension of the Chevalley representation.

## Definitions

* `modelProj q M : St →* M.H(k)` evaluates the root generators at the signed root points
  `M.steinbergX` of the Chevalley model `M` (`FullSteinbergGroup.evaluate`).
* `chevMatrix q M : M.H(k) →* GL_r(k)` is the matrix representation of the Chevalley data
  (`GeneralLinear.pointsEquiv` after the closed immersion `M.i`).
* `mat q M = chevMatrix q M ∘ modelProj q M`.
* `simpleWeyl q i` is the simple Weyl word `w_{α_i}(1)`.

## Results

* `proj_eq_map`: `π` is `modelProj` followed by the isomorphism `q.pinning.chevalleyIso M` of
  the model with `C`; this isomorphism is injective on points (`map_chevalleyIso_injective`), and
  so is `chevMatrix` (`chevMatrix_injective`).
* `proj_eq_one_iff`, `proj_eq_of_mat_eq`: `π w = 1` exactly when `mat w = 1`, and equal
  matrices give equal projections.
* `chevMatrix_rootPt`, `chevMatrix_steinbergX`, `chevMatrix_corootPt`, `mat_rootGenerator`,
  `mat_torusWord`: `x_α(t)` has matrix `x_α(ε_α t)`, the exponential of `t` times the root
  operator with the integral sign `ε_α = ±1` (`steinbergSign`); the torus word `h_α(c)` has the
  diagonal matrix of the coroot character `μ ↦ c^⟨μ, α^∨⟩`.
* `mat_simpleWeyl`: `w_{α_i}(1)` goes to the Chevalley Weyl element `φ_i(w)`.
* `exists_mat_simpleWeyl_conj`: conjugation by `w_{α_i}(1)` carries the matrix of `x_β(t)` to
  the matrix of `x_{s_i β}(c t)` with a sign `c = ±1` independent of `t`: the Chevalley sign of
  `ChevalleyData.exists_weyl_conj_x` corrected by the integral signs of `β` and `s_i β`.
* `mat_torusWord_conj`: `h_a(c) x_β(t) h_a(c)⁻¹` has the matrix of `x_β(c^⟨β, a^∨⟩ t)`
  (`ChevalleyData.torusHom_conj_x`).

## Sources

* R. Steinberg, *Lectures on Chevalley groups*, AMS University Lecture Series 66 (2016),
  Chapter 3, Lemma 20 and relations (R1)–(R8), printed p. 23 (PDF p. 36): the Weyl and torus
  elements act on the root elements by `ω_α x_β(t) ω_α⁻¹ = x_{w_α β}(c t)` and
  `h_α(t) x_β(u) h_α(t)⁻¹ = x_β(t^⟨β, α⟩ u)`.
