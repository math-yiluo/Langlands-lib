# Purity and Frobenius specialization for the Harris coefficients

The module gives three propositions in
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`. Fix the Harris
coefficient representation `ρ` over `K` at the small level `U`. For a rational
coefficient prime `ℓ`, write `R = HarrisCoefficientIntegers K ℓ`. A model
`M : CMHarrisCoefficientModel` extends the entire torsion diagram over `R`
from the generic fibre to a smooth proper scheme over the trait at `v`.
Write `X₀` for the closed fibre over `k(v)`, `X̄` for the geometric special
fibre, and `S₀` for the restricted diagram on `X₀`. For `λ` above `ℓ`, write
`𝒪_λ = CoefficientIntegers lam.1` and `K_λ = FiniteCompletion K lam.1`.

## Pointwise purity

`CMHarrisCoefficientPointwisePurityStatement` uses the hypothesis `_hw` of
`CMHarrisKottwitzTraceComparisonStatement`. A scalar `t ∈ Kˣ` acts on the
ordinary representation `ρ` by `t^w`. The proposition says that for every
`v`, `ℓ`, model `M` and `λ` above `ℓ`, the system `S₀` is pointwise pure of
weight `w` through `R → K_λ`, given by `harrisCoefficientComponentAlgebra`.
For every positive `j` and geometric point fixed by the lift of the `j`-th
power of Frobenius over the residue closure, `IsPointwisePure` tests the
Frobenius eigenvalues on the inverse limit of stalks extended first to
`K_λ` and then to `ℂ` along any embedding `ι : K_λ → ℂ`. The eigenvalues are
algebraic, and every complex conjugate has absolute value
`(|k(v)|^j)^(w/2)`.

On Kottwitz's PEL model a point over the degree-`j` residue extension gives an
abelian variety with PEL structure. The coefficient action at the point comes
from the Frobenius on its prime-to-residue-characteristic Tate module. Kottwitz
describes the stalk action using the Frobenius class `γ₀` and computes its
weight using the scalar character. In the Library's trace comparison the
ordinary and right-frame scalar actions are `t^w` and `t^(−w)` respectively.
Weil's theorem gives the square-root absolute values for the Frobenius of the
abelian variety, the input expressed by `AbelianVarietyFrobeniusWeilStatement`.
The Harris proposition uses this stalk calculation for the extensions of the
generic coefficient diagram. See Kottwitz, JAMS, §16, printed pp. 429–434
(the stalk calculation on pp. 433–434), and the proof of Lemma 18.1, pp. 437–438.
Kottwitz, Inventiones, §5, p. 661, gives the pointwise weight calculation.
Mumford, §21, pp. 203–206, gives the abelian-variety Frobenius weight.

## Projection to one coefficient place

`CMHarrisCoefficientLambdaReductionStatement` gives a diagram `Llam` on `X₀`
that satisfies `IsLisseReductionSystem` over `𝒪_λ`. The coefficient ring `R`
is the product of the `𝒪_μ` for `μ` above `ℓ`. The reduction-system predicate
uses the maximal ideal of a local ring, so it is applied to the single complete
discrete valuation ring `𝒪_λ`. The construction uses the `λ`-summand and
changes from powers of `ℓ` to powers of the maximal ideal `𝔪_λ`. If
`ℓ^r ∈ 𝔪_λ^(n+1)`, reducing the `λ`-component of stage `r` modulo
`𝔪_λ^(n+1)` gives the intended stage `n`. The two systems of ideals are cofinal
since `(ℓ)𝒪_λ = 𝔪_λ^e` for the ramification index `e` at `λ`.

The proposition transfers pointwise purity of any weight from `S₀`, as read
through `R → K_λ`, to `Llam`. It also compares the operators on
`K_λ ⊗_{𝒪_λ} limₙ H^i(X̄, Llamₙ)` and
`K_λ ⊗_R limᵣ H^i(X̄, S₀ᵣ)` for every lift of a Frobenius power which
commutes with the projection to the residue closure. These are the cohomology
operators `frobeniusOperator` with the natural coefficient map
`frobeniusCoefficient`. The comparison is an equivalence of
`Module.End.HasEigenvalue` for every complex number through each `ι`.
This projection is the formulation of the single-place coefficient
extension in Kottwitz, Inventiones, §5, printed p. 661, for the Library's
integral product ring.

## Specialization of level Frobenius

`CMHarrisLevelFrobeniusSpecializationStatement` assumes that every nonzero
element of `A` is a unit. For every model `M` at `v`, `λ`, degree `i` and
embedding `ι`, it compares the chosen geometric Frobenius on `N^i_λ` with
the first Frobenius power on `K_λ ⊗_R limᵣ H^i(X̄, S₀ᵣ)`. Here `N^i_λ`
consists of the vectors of the scalar-extended tower fixed by the ordinary
level `K_U`. The comparison again uses an equivalence of the two complex
eigenvalue predicates. The fixed-vector comparison
`cmHarrisLambdaTowerAdmissibleContinuous` supplies the isomorphism through the
Galois-equivariant `cmHarrisLambdaTowerFixedLeg`.
`cmHarrisLambdaSpecializationIso_geometricFrobenius` intertwines the chosen
Frobenius operators in the specialization isomorphism, and
`placeGeometricSpecialToClosedFibre_fst` identifies the composite pullback to
`X̄` with restriction through `X₀`. This is the smooth proper specialization
used in Kottwitz, Inventiones, §5, printed p. 661, expressed on the fixed
level and on the inverse limit of the original torsion cohomology.

## From stalk purity to level purity

`exists_cmHarrisCoefficientModel` supplies a finite set of rational primes
outside which a model exists at every `v` above `p` for every `ℓ ≠ p`.
In particular it gives a model at `v = vθ` in
`CMHarrisLambdaLevelFrobeniusPurityStatement`. The first two propositions
give a pointwise pure lisse reduction system over `𝒪_λ` of weight `w` on its
smooth proper closed fibre. Since `ℓ ≠ p`, the residue characteristics of
`𝒪_λ` and `k(v)` differ. Apply `SmoothProperLisseSystemPurityStatement` at
the first power of Frobenius, using
`placeGeometricSpecialFrobenius_closed` and
`placeGeometricSpecialFrobenius_residue` for the two projection identities.
This yields weight `i + w` on the localized cohomology. The second proposition
transfers that weight to the `R`-system read through `R → K_λ`. The third
transfers it to the geometric Frobenius on `N^i_λ`, with
`placeResidueField_card` identifying `|k(v)|` with the absolute norm of `v`.
The weight shift is the proper case of Deligne, Weil II, Corollary 3.3.6,
printed p. 206.

## Sources

- R. E. Kottwitz, *Points on some Shimura varieties over finite fields*,
  J. Amer. Math. Soc. **5** (1992), §16, printed pp. 429–434, and Lemma 18.1,
  printed pp. 437–438. Source `kottwitz-1992-points-shimura-finite-fields`,
  SHA-256 `c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.
- R. E. Kottwitz, *On the λ-adic representations associated to some simple
  Shimura varieties*, Invent. Math. **108** (1992), §5, printed p. 661.
  Source `kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
  `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
- D. Mumford, *Abelian Varieties*, 2nd ed. (1974), §21, Application II and
  Theorem 4, printed pp. 203–206. Source `mumford-1974-abelian-varieties-2nd-ed`,
  SHA-256 `5ed7f41883ecdf8304c5e9f6543bf22614150502575ebbe1d413c9fd2ceddeb6`.
- P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS **52** (1980),
  Corollary 3.3.6, printed p. 206. Source `deligne-1980-weil-ii`, SHA-256
  `99d3c62a83fd9fb41af17d165e4a63d7120a7edf3c5c4a409fa50f2e64b1cd20`.
