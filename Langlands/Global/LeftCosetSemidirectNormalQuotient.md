# Integrals over the quotient by the normal part of a split lattice

## Normalization

All measures here are `latticeNormalizedHaar Γ hΓ` from `LeftCosetSemidirectNormalizedIntegral`:
the Haar measure `Measure.haar` multiplied by the inverse of the Haar mass of the chosen
fundamental domain `fundamentalDomain Γ hΓ` of the discrete subgroup `Γ`. When that mass is
positive and finite, as it is for the lattices of finite covolume below, the chosen domain has
mass one.

## Statements

The setting is the split topological semidirect product of `LeftCosetSemidirectFiniteVolume`:
`i : N →* H` is an embedding onto the kernel of `p : H →* M`, `j : M →* H` is continuous with
`p ∘ j = id`, and `prodHomeomorph` is the homeomorphism `(n, m) ↦ i n * j m` from `N × M` to
`H`.

- `Semidirect.isFundamentalDomain_normalProduct`: let `ΓN` be a discrete subgroup of `N` and
  let `Λ` be a subgroup of `H` whose elements are exactly the images `i n` with `n ∈ ΓN`. Then
  the image under `prodHomeomorph` of `fundamentalDomain ΓN hΓN ×ˢ univ` is a fundamental
  domain of `Λ` acting on the left of `H`, for every measure on `H`.

- `Semidirect.NormalQuotientIntegralStatement i j Γ hΓ ΓM hΓM Λ hΛ` is the proposition that every
  measurable `f : H → ℂ` with `f (i n * h) = f h` for all `n` and `h` satisfies

  `∫ q, f (Quotient.out q) ∂discreteQuotientMeasure Λ hΛ (latticeNormalizedHaar Γ hΓ)
     = ∫ m, f (j m) ∂latticeNormalizedHaar ΓM hΓM`.

- `Semidirect.integral_discreteQuotientMeasure_out_eq_integral_complement`: let `Γ` be a
  discrete subgroup of `H` and `ΓM` a discrete subgroup of `M` with `j ΓM ⊆ Γ` and
  `p Γ ⊆ ΓM`. Suppose the normal lattice `Γ.comap i` is discrete and that both quotients
  `Γ.comap i \ N` and `ΓM \ M` have finite Haar quotient measure (`haarQuotientMeasure`). Let
  `Λ` be a discrete subgroup of `H` with `h ∈ Λ ↔ h ∈ Γ ∧ p h = 1`, the normal part of `Γ`.
  Then every measurable `f : H → ℂ` with `f (i n * h) = f h` for all `n` and `h` satisfies
  this identity. `Semidirect.normalQuotientIntegral` states the conclusion as
  `NormalQuotientIntegralStatement`. In words: the quotient `Λ \ H` is fibred over `M` with
  fibre `Λ \ i(N)`, of mass one for the measure induced by the `Γ`-normalized Haar measure, and
  an `N`-invariant integrand only sees the base.

## Proof

The fundamental-domain statement follows from the uniqueness of the representative in
`fundamentalDomain ΓN hΓN` and the identity `i n' * (i n * j m) = i (n' * n) * j m`.

For the integral, `integral_discreteQuotientMeasure_out` (from
`EisensteinConstantTerm.UnfoldingAdelic`) turns the quotient integral into an integral over
`fundamentalDomain Λ hΛ`, which `IsFundamentalDomain.setIntegral_eq` replaces by the product
domain above. The Haar measure of `H` is `c` times the image of the product of the Haar
measures of `N` and `M` under `prodHomeomorph` (`exists_haar_eq_smul_map_prod`, whose
unimodularity hypothesis comes from `mulEquivHaarChar_conj_eq_one_of_finiteCovolume`). On the
product the integrand is `f (j m)`, so Fubini's theorem gives `c` times the Haar mass of the
normal domain times `∫ f ∘ j`. The same comparison applied to the product fundamental domain of
`Γ` (`isFundamentalDomain_product` in `LeftCosetSemidirectPeriod`) shows that the Haar mass of
`fundamentalDomain Γ hΓ` is `c` times the product of the masses of the two smaller domains. The
factors `c` and the normal mass cancel, and what remains is the normalization of `M`. All masses
are positive and finite by `haar_fundamentalDomain_ne_zero` and
`haar_fundamentalDomain_ne_top`.

## Origin

This is a derived measure-theoretic lemma, with no counterpart stated in the literature. It
serves the global intertwining integral of an adjacent block swap of `GL_N`. There the integral
runs over `V(F) ∩ wU(𝔸)w⁻¹ \ V(𝔸)`, which is the quotient of the unipotent radical by the rational
points of its normal part. The integrand is invariant under that normal part, so the lemma reduces
the integral to the Levi complement, where the swap only involves two blocks. Mœglin and
Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), introduction, printed
p. 606 (PDF p. 3), need the poles of the intertwining operators of `GL(N)` along certain paths.
When such a path is a chain of adjacent block swaps, the reduction lets each step be computed in
a two-block Levi subgroup. Source `moeglin-waldspurger-1989-residual-spectrum`, PDF SHA-256
`a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94` (printed page − 603 = PDF
page).
