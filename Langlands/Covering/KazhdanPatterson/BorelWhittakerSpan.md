# Linearity of the Whittaker coefficient on continuous automorphic functions

Let `E` be a topological group with continuous multiplication, `p : E →* AdelicGL K r` a cover
of `GL_r(𝔸_K)` over a number field `K` with `𝔸_K / K` compact, and `s` a lift of the rational
points `GL_r(K)`. Let `U : UnipotentLiftFamily p s` be lifts of the block unipotent radicals. The
Whittaker coefficient `borelWhittakerCoefficient U ψ φ` (module `KPThetaWhittakerStatement`) is
an iterated average of `φ`, defined for every function `φ : E → ℂ`. This module shows that it is
linear on the continuous functions left invariant under `s`. Hence it vanishes on the span of any
set of such functions on which it vanishes.

The results are standard properties of the integral `∫_{N(K)\N(𝔸_K)} φ(n g) ψ̄(n) dn`. The Lean
statements and proofs are this module's own; all results are proved. Kazhdan and Patterson define
the span of the residues `θ f` and its Whittaker functional in *Metaplectic forms* (Publ. Math.
IHÉS 59, 1984, §II.2, p. 118). Their proof of Theorem II.2.5(a) uses the corresponding semilocal
Fourier coefficient and deduces global nonvanishing on pp. 125–126. Linearity then gives a nonzero
coefficient on some generator `θ f` of the residue span.

## Definitions

- `continuousRationalInvariantFunctions s`: the submodule of `E → ℂ` of the continuous `φ` with
  `φ (s γ * e) = φ e` for all `γ ∈ GL_r(K)` and `e ∈ E`.
  `mem_continuousRationalInvariantFunctions` unfolds membership.

## Results

Fix a continuous homomorphism `l : N(𝔸_K) → E` that is a compatible Borel lift of `U`
(`IsCompatibleBorelLift U l`) and agrees with `s` on `N(K)`. Fix a continuous additive character
`ψ` of `𝔸_K` trivial on `K`.

- `integrableOn_borelWhittakerDomainIntegrand`: for continuous `Φ`, the integrand
  `x ↦ Φ(l(x) g) ψ(-∑ᵢ x_{i,i+1})` of `borelWhittakerDomainIntegral` is integrable on the
  fundamental domain `patternAdeleDomain K fullUpperPattern fullUpperTransitive`. Here the entry
  measure comes from a covolume-one Haar measure `μ`. The domain lies in a compact set
  (`patternAdeleDomain_subset_compact`), where the continuous integrand is bounded. The domain has
  measure one (`patternAdeleMeasure_domain`).
- `borelWhittakerDomainIntegral_add`: the domain integral is additive on continuous functions,
  by the previous item and additivity of the Bochner integral.
- `borelWhittakerCoefficient_eq_borelWhittakerDomainIntegral`: on
  `continuousRationalInvariantFunctions s` the Whittaker coefficient equals the domain integral.
  This is the Library theorem `borelWhittakerCoefficient_eq_patternIntegral`; its invariance
  hypothesis under `l(N(K)) = s(N(K))` follows from invariance under `s`.
- `borelWhittakerCoefficient_add` and `borelWhittakerCoefficient_smul`: on
  `continuousRationalInvariantFunctions s`, `borelWhittakerCoefficient U ψ` is additive and
  commutes with scalar multiplication. Choose a covolume-one Haar measure
  (`exists_isCovolumeOneAdeleHaar`), pass to the domain integral, and use
  `borelWhittakerDomainIntegral_add` and `borelWhittakerDomainIntegral_const_mul`.
- `borelWhittakerCoefficient_eq_zero_of_mem_span`: let `S ⊆ continuousRationalInvariantFunctions s`
  with `borelWhittakerCoefficient U ψ φ = 0` for every `φ ∈ S`. Then the coefficient vanishes on
  `Submodule.span ℂ S`. The proof is by induction on the span. The span lies in the submodule, so
  additivity and homogeneity apply at each step, and the coefficient of `0` is `0 • (coefficient
  of 0) = 0`.
