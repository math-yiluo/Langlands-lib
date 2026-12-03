# Regular expansions of the main part and remainder of Eisenstein constant terms

`Langlands.Global.eisensteinPartsRegularExpansion` proves
`Langlands.Global.EisensteinPartsRegularExpansionStatement`. For standard parabolics
`R ⊆ Q`, the constant terms along `R` of the main part and the remainder admit
finite polynomial-orbit expansions with a common regularity threshold and degree
bound. Each expansion uses a list of affine labels fixed before the parameter `λ`
is chosen. A label has the form `[s(μ + λ)]_R + ρ_R`, where `μ` has a nonzero
component in an exponent decomposition of the constant term of an inducing form
along the source `P_s` of the cell `s`. The main part uses cells for which the
conjugate by `s` of the inducing Levi lies in the standard Levi of `Q`. The
remainder uses the complementary cells.
[Statement](AdelicEisensteinConstantTermPartsPremises.md)

The Lean proof applies `eisensteinPartsRegularExpansionReduction` to two theorems.

- `bruhatSummandConstantTermFibre` at universe `0` supplies integrability of the
  constant-term integrand along `R` and expresses the `R`-constant term of each
  `Q`-summand as the sum of the `R`-summands over its fibre under `ι_{Q,R}`.
  [Fibre formula](AdelicBruhatSummandConstantTermFibreProof.md)
- `eisensteinPartsBruhatIdentification` identifies `M_Q` with the sum of the full-source
  `Q`-summands and `ℰ_Q` with the sum of the proper-source `Q`-summands at sufficiently
  regular parameters. [Identification of the parts](AdelicEisensteinPartsBruhatIdentification.md)

The reduction uses linearity of the constant term and regroups the finite sums by
`ι_{Q,R}`. The full-source criterion for `ι_{Q,R}(s)` gives the cell condition on `s`.
The reduction then expands each `R`-summand using a finite decomposition into nonzero
source exponent components and takes a common bound for the polynomial degrees. The
labels are indexed by the cell, the inducing form, and its source exponent.
[Reduction](AdelicEisensteinPartsRegularExpansionReduction.md)

The source is E. Lapid, *On Arthur's asymptotic inner product formula of truncated
Eisenstein series*, Clay Math. Proc. 13 (2011), §6, Proposition 4 and (12)–(13),
printed pp. 321–322. The theorem concerns the regular region of the convergent
constant-term formulas.
