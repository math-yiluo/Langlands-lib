# Reduction of the weak Bruhat constant-term formula

The module `Langlands.Global.AdelicEisensteinWeakBruhatReduction` reduces
`EisensteinWeakBruhatConstantTermStatement` (Delorme, *On the spectral theorem of Langlands*,
(4.3)) to three analytic statements about the Bruhat expansion of the constant term of an
Eisenstein series and to the finite exponent decomposition of automorphic functions. It states
the three statements, states the reduction, and proves the reduction. It does not prove the
three statements or `AutomorphicExponentDecompositionStatement`.

## Setting

Every statement below is quantified over the data of
`EisensteinWeakBruhatConstantTermStatement`: a number field `F`, a group scheme `G` over `F`, a
standard parabolic family, a source index `I` and a target index `J`, Bruhat data `b` for
`(P_I, P_J)` (the minimal Weyl elements `w`, with source intersection `P_w ⊆ P_I` and target
intersection `Q_w ⊆ P_J`), a maximal compact subgroup `K` with the Iwasawa property for `P_I` and
for the minimal standard parabolic, maximal compact intersections with all standard Levi
subgroups, a closed matrix representation `rho`, smoothness of `G`, a square-integrable induced
form `φ` on `U_I(𝔸) M_I(F) \ G(𝔸)` (`IsSquareIntegrableInducedForm`), the closed-immersion
property of `P_I → G`, and a root presentation of `P_I` with split tori. In a convergence chamber
the Library theorem `StandardParabolicFamily.standardBruhatConstantTerm` writes the constant term
along `P_J` of the Eisenstein series `E(φ, λ)` as the sum over `w` of the summands
`b.summand hKmin w φ λ`, the relative Eisenstein series `E^{P_J}_{Q_w}(M(w, λ) φ_{P_w}, wλ)` of
Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
Proposition 4. The full-source indices `b.FullSourceIndex` are those with `P_w = P_I`.

## The three statements

`EisensteinFullSourceBruhatContinuationStatement`. There are functions `term w` for the
full-source indices `w` and a set `D` of complex parameters with:

* `D` contains the imaginary axis `range (imaginaryParameter F (P_I))`;
* for every `w` and `g`, `λ ↦ term w λ g` is meromorphic in coordinates with domain of
  holomorphy `D` (`IsMeromorphicInCoordinatesOn`);
* for some radius `R`, `term w λ = b.summand hKmin w φ λ` for all `R`-regular `λ`;
* at every imaginary parameter, each `term w λ` is automorphic on `U_J(𝔸) M_J(F) \ G(𝔸)` for
  `K_∞ = K ∩ G(𝔸_∞)` and `rho` (`IsAutomorphicOn`).

This is the continuation of the relative Eisenstein series `E^{P_J}_{Q_w}(M(w, λ) φ, wλ)`
appearing in Lapid (12). The intertwining operators and Eisenstein series built from
square-integrable data are meromorphic with singularities on a locally finite set of root
hyperplanes and are holomorphic on the imaginary axis (Mœglin–Waldspurger IV.1.11 for cuspidal
data; Lapid, Proposition 6, and Bernstein–Lapid, Theorem 2.3, in general).

`EisensteinProperSourceBruhatExponentStatement`. For some radius `R`, the sum of the summands
`b.summand hKmin w φ λ` over the indices `w` with `P_w ≠ P_I` satisfies
`HasNonunitaryAffineExponentExpansion J` on the `R`-regular parameters: there are finitely many
linear maps `L_i` from the parameters of `P_I` to those of `P_J`, each sending imaginary
parameters to parameters with zero real part, offsets `c_i` with nonzero real part, and degree
bounds `k_i`, such that at every `R`-regular `λ` the sum is a sum of functions `e_i` with
polynomial orbit of degree at most `k_i` and label `L_i λ + c_i + ρ_J` along the positive split
component of `P_J`. In Lapid (13) the labels are `[w(λ + μ)]_J`, with `μ` running over the
exponents of the constant term `φ_{P_w}`; Lapid, Lemma 6, shows that the offsets `[wμ]_J` have
nonzero real part, using the square-integrability criterion of Mœglin–Waldspurger I.4.11.

`EisensteinImaginaryConstantTermStatement`. This statement has the data of the target without the
Bruhat data `b` and the Iwasawa property for the minimal standard parabolic, together with a
function `E` and a set `DE ⊇ i𝔞^*_{P_I}` such that `λ ↦ E λ g`
is meromorphic in coordinates with domain `DE` for every `g`, and `E λ` is the Eisenstein series
`hKI.eisensteinSeries φ λ` for all `R`-regular `λ` and some `R`. It asserts a set
`D ⊇ i𝔞^*_{P_I}` such that `λ ↦ (E λ)_{P_J}(g)` (`fam.constantTerm J`) is meromorphic in
coordinates with domain `D` for every `g`, and at every imaginary parameter the constant term
`(E λ)_{P_J}` is automorphic on `U_J(𝔸) M_J(F) \ G(𝔸)` for `K_∞` and `rho`. Since `E` agrees
with the meromorphic continuation of the Eisenstein series wherever both are holomorphic, this is
the holomorphy of the continuation on the imaginary axis (Lapid, Proposition 6; Bernstein–Lapid,
Theorem 2.3) together with the automorphy of constant terms of automorphic forms
(Mœglin–Waldspurger I.2.6 and I.2.17).

## The reduction

`EisensteinWeakBruhatReductionStatement` is the implication

    EisensteinFullSourceBruhatContinuationStatement →
      EisensteinProperSourceBruhatExponentStatement →
      EisensteinImaginaryConstantTermStatement →
      AutomorphicExponentDecompositionStatement.{0} →
      EisensteinWeakBruhatConstantTermStatement

where `AutomorphicExponentDecompositionStatement` (Mœglin–Waldspurger I.3.1–I.3.2) is taken at
universe `0`, the universe of the fields in the target.

## Proof of `eisensteinWeakBruhatReduction`

Fix the data of the target together with `E`, `DE` and `R_E`.

1. The first statement gives `term`, a domain `D₁` and a radius `R₁`; the second gives a radius
   `R₂` and the affine expansion of the proper-source sum; the third gives a domain `D₂` for the
   constant term of `E` and its automorphy on the imaginary axis;
   `StandardParabolicFamily.standardBruhatConstantTerm` gives a radius `R₄` on which the constant
   term along `P_J` of the Eisenstein series is the full Bruhat sum. When there is no full-source index,
   `D₁` is replaced by the whole space; otherwise `D₁` is open and dense in coordinates, being a
   domain of holomorphy of one term.
2. Put `D = D₁ ∩ D₂` and `R = max (max R₁ R₂) (max R_E R₄)`. The terms are meromorphic in
   coordinates with domain `D` (`IsMeromorphicInCoordinatesOn.congr_mono`) and agree with the
   full-source summands at `R`-regular parameters, because regularity for a radius implies
   regularity for every smaller radius.
3. The remainder `rem λ = (E λ)_{P_J} − ∑_w term w λ` is meromorphic in coordinates with
   domain `D`, by the private lemmas for finite sums and differences of functions meromorphic in
   coordinates with one domain (from `isMeromorphicOn_sum`, `IsMeromorphicOn.add_sameDomain` and
   `IsMeromorphicOn.neg`).
4. At `R`-regular `λ`, `E λ` is the Eisenstein series, its constant term is the Bruhat sum, the
   sum splits into the full-source and proper-source parts, and the full-source part is
   `∑_w term w λ`. Hence `rem λ` is the proper-source sum, and the affine expansion of the second
   statement restricts to `rem` on the `R`-regular parameters.
5. At an imaginary parameter, the constant term `(E λ)_{P_J}` is automorphic, so
   `AutomorphicExponentDecompositionStatement` writes it as a finite sum of automorphic functions
   with unnormalized exponents; shifting the labels by `−ρ_J` gives an automorphic exponent
   decomposition (`IsAutomorphicExponentDecomposition`). The Library theorem
   `StandardBruhatConstantTermData.exists_unitaryExponentDecomposition_fullSource_of_continuation`
   gives one for `∑_w term w λ`. The difference of the two, indexed by the union of the label sets, is an
   automorphic exponent decomposition of `rem λ`, since automorphic functions form a submodule
   and functions with a given unnormalized exponent are closed under subtraction.
6. The conclusion takes `term`, `D` and `R`. At every imaginary parameter, each term is
   automorphic by the first statement and transforms under the positive split component of
   `P_J` by the normalized Weyl character, by
   `StandardBruhatConstantTermData.fullSourceBruhatCovariance_of_continuation`. The Library
   theorem `StandardParabolicFamily.weakBruhatUnitaryAssembly`, applied to steps 2–5, shows that
   `∑_w term w λ` is the weak constant term of `E λ` along `P_J`. Steps 5 and 6 use the
   continuity, the left invariance under `U_I(𝔸) M_I(F)` and the split-component equivariance of
   `φ`, all parts of `IsSquareIntegrableInducedForm`.

## Sources

* P. Delorme, *On the spectral theorem of Langlands*, arXiv:2006.12893, pp. 15–17, (4.1)–(4.4).
* E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in:
  On Certain L-Functions, Clay Math. Proc. 13 (2011), §6, pp. 321–323, Proposition 4, (12),
  (13), Lemma 6, and pp. 329–330, Proposition 6.
* J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*,
  J. Amer. Math. Soc. 37 (2024), Theorem 2.3, p. 191.
* C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*, Cambridge
  University Press, 1995, I.2.6, I.2.17, I.4.11 and IV.1.11.
