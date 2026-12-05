# The common determinant window for cyclic automorphic induction

The determinant of the embedded matrix over the base field equals the field
norm of its determinant over the extension by `determinant_restrictionEmbedding` (module `CyclicInductionCentralizer`).
This identifies the determinant windows on the two groups under restriction
of scalars.

The weighted orbital integral uses the convention of Henniart–Herb,
*Automorphic induction for GL(n) (over local nonarchimedean fields)*, §§3.4–3.6,
printed pp. 140–141. The Weil formula replaces the ambient integral with an
integral of centralizer averages. Since the character is trivial on the
centralizer, only the determinant window varies in the inner integration.
The determinant order of the supplied centralizer element is the length of
the window, so the existing window-volume lemma makes this inner volume
independent of the coset representative.

## Linearity of orbital integrals

Orbital integrals in the Library are defined by an integral over the quotient by the
centralizer, without an integrability hypothesis, so their additivity needs one.

- `hasCompactSupport_finset_sum`: a finite sum of functions with compact support has
  compact support.
- `weightedOrbitalIntegral_finset_sum_of_window`: let `ω` be a continuous character trivial
  on the centralizer `T` of `γ`, and let `f_i` (`i ∈ s`) be continuous functions whose
  windowed orbits `x ↦ w(x) f_i(x⁻¹ γ x)` have compact support, where `w` is the determinant
  window of length `k` over `F`, and `k` is the norm determinant order of some element `z`
  of `T`. If the
  window has nonzero integral on `T`, then the weighted orbital integral of `∑ f_i` is the sum
  of those of the `f_i`. By `integral_determinantWindow_weightedOrbit_eq`, each weighted
  orbital integral times the window volume of `T` is the group integral of the windowed
  weighted orbit, and the group integral is additive on compactly supported continuous
  functions.
- `orbitalIntegral_finset_sum_of_window`: the same for ordinary orbital integrals
  (the case `ω = 1`, through `kappaOrbitalIntegral_one`).
- `kappaOrbitalIntegral_const_mul`: the `κ`-orbital integral of `a f` is `a` times that of `f`.
- `kappaOrbitalIntegral_congr_conj_mul` and `orbitalIntegral_congr_conj_mul`: if
  `f'(x⁻¹ γ x) = a f(x⁻¹ γ x)` for all `x`, the (`κ`-)orbital integral of `f'` at `γ` is `a`
  times that of `f`; only the values on the conjugacy class enter.
- `kappaOrbitalIntegral_one`: with the trivial character the `κ`-orbital integral is the
  ordinary orbital integral.
