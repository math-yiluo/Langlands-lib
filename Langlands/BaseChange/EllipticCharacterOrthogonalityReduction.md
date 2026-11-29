# Elliptic character orthogonality from three analytic statements

Lean module: `Langlands.BaseChange.EllipticCharacterOrthogonalityReduction`.

## Contents

- `isRegularElliptic_mul_conj_inv_iff`: `a b a⁻¹` is regular elliptic exactly when `b` is, because
  conjugate matrices have the same characteristic polynomial (`Matrix.charpoly_units_conj`).
- `EllipticCharacterOrthogonalityReductionStatement.{u, uV}`: the implication

  `EllipticOrbitalCoefficientStatement.{u, uV} → EllipticWeylIntegrationStatement.{u} →
   EllipticCoefficientTraceStatement.{u, uV} → EllipticCharacterOrthogonalityStatement.{u, uV}`.

- `EllipticWeylIntegrationFor μ ν` specifies an identity for two measures on the measurable
  central quotient `Q = G ⧸ Z`. Let `E` be the image of the regular elliptic set in `Q`.
  For every `Φ : Q → ℂ` integrable on `E` for `μ`, the conjugation slice
  `g ↦ Φ(g x g⁻¹)` is `μ`-integrable for `ν`-almost every `x`. The function
  `x ↦ ∫ Φ(g x g⁻¹) dμ(g)` is `ν`-integrable and its integral equals `∫_E Φ dμ`.
- `ellipticCharacterProduct_orthogonality_of_weyl` proves orthogonality of the character product
  for the supplied elliptic measure `ν` using the two coefficient formulas and this Weyl identity.
  It takes a characteristic-zero nonarchimedean local field `F`, positive `n`, a Haar measure `μ`
  on the Borel quotient of `G = GL_n(F)` by its center, and two irreducible square-integrable
  representations with the same unitary central character and local character values on the
  regular elliptic set. `ellipticCharacterOrthogonalityReduction` applies it to the witness of
  the Weyl statement.

The three premises are the elliptic orbital integral formula for square-integrable coefficients
(Clozel 1991, Proposition 5 (ii)), the Weyl integration formula on the regular elliptic set
modulo the center, and the elliptic part of the trace of a square-integrable coefficient
(Clozel 1991, (3.1) with Proposition 5 (i)). The conclusion is Clozel's Theorem 3 for `GL_n` in
the common-measure form of `EllipticCharacterOrthogonalityStatement`. In Clozel's proof of
Theorem 3 (printed pp. 110–111, PDF pp. 121–122), Schur orthogonality and the character
formula compute the trace of the same coefficient. Weyl integration and Proposition 5
rewrite the character formula as an elliptic pairing.

Henniart–Lemaire's ordinary Weyl formula sums orbital integrals of compactly supported locally
constant tests on `G(F)` against conjugation-invariant locally integrable factors. For the
regular elliptic part, the centralizer of a regular element in an elliptic torus `T` is `T`.
Clozel gives the compact torus quotient `T ⧸ Z` Haar mass one. Weil integration then
expresses the orbital integral over `T \ G` as the conjugation integral on `G ⧸ Z`.
The reciprocal rational Weyl orders and discriminant weights multiply the images of the
torus probability measures in the sum defining the elliptic measure. The module
`Langlands.BaseChange.EllipticWeylIntegration` implements the measure identity using a
determinant window and obtains the assertions for integrable tests by Fubini.
`EllipticWeylIntegrationFor` takes the resulting assertions for a specified pair of measures
as a hypothesis.

## The proof

Fix `F`, `n`, `G`, `Z`, `μ`, `ν` and `E` as above. The reduction chooses `ν` from
`EllipticWeylIntegrationStatement` before the representations and takes `μ = Measure.haar`.
Let `ρ` and `π` have unitary central characters `cρ` and `cπ` with the same character map and
regular elliptic character values `Θρ` and `Θπ`.

1. **Data.** Let `d` be the formal degree of
   `π` for `μ` (`exists_isCentralFormalDegree`). Since `π` is irreducible its space is
   nontrivial; take `v ≠ 0` and a smooth functional `ℓ` with `ℓ(v) = 1`
   (`HarishChandraSchwartz.exists_smoothDual_eq_one` with `LevelZero.compactOpen_cofinal`).
   `EllipticCoefficientTraceStatement` gives `Φ` on `G ⧸ Z` with
   `Φ(gZ) = Θρ(g) conj ℓ(π(g) v)` on regular elliptic `g`, `0` elsewhere, `μ`-integrable, with
   `∫ Φ dμ = d⁻¹` if `ρ ≅ π` and `0` otherwise.
2. **The product.** The function `p = ellipticCharacterProduct cρ cπ hc Θρ Θπ hΘρ hΘπ` (module
   `Langlands.BaseChange.EllipticCharacterCentralProduct`) is the zero-extended product
   `Θρ conj Θπ` on `G ⧸ Z`, and it is Borel (`measurable_ellipticCharacterProduct`).
3. **Orbits of `Φ`.** For regular elliptic `b`, `EllipticOrbitalCoefficientStatement` applied
   to `π`, `γ = b` and `c = Θπ(b)` gives an integrable `o` with `o(gZ) = ℓ(π(g b g⁻¹) v)` and
   `∫ o dμ = d⁻¹ Θπ(b)`. Conjugation invariance of character values
   (`HasCharacterValue.conjugate` and uniqueness of local values) and of regular ellipticity
   give `Φ(g · bZ · g⁻¹) = Θρ(b) conj o(g)` for all `g`.
4. **Pointwise identity.** For every `x ∈ G ⧸ Z`,
   `p(x) = d ∫ Φ(g x g⁻¹) dμ(g)`. At `x = bZ` with `b` regular elliptic this is step 3 and
   `∫ conj o = conj ∫ o` (`integral_conj`); otherwise both sides vanish, since then every
   `g b g⁻¹` is not regular elliptic.
5. **Integrability.** `EllipticWeylIntegrationFor μ ν` applied to `Ψ = ‖Φ‖` (integrable on
   `E`) shows that `B(x) = ∫ ‖Φ(g x g⁻¹)‖ dμ(g)` is `ν`-integrable. By step 3,
   `B(bZ) = ‖Θρ(b)‖ ∫ ‖o‖` and `‖p(bZ)‖ = ‖Θρ(b)‖ ‖d ∫ o‖ ≤ d B(bZ)`; off the elliptic set
   `p = 0`. Since `p` is measurable, it is `ν`-integrable (`Integrable.mono'`).
6. **Value.** `Φ` vanishes off `E`, so `∫_E Φ dμ = ∫ Φ dμ`. By step 4 and
   `EllipticWeylIntegrationFor μ ν` for `Φ`,
   `∫ p dν = d ∫ (∫ Φ(g x g⁻¹) dμ(g)) dν(x) = d ∫_E Φ dμ = d ∫ Φ dμ`, which is `d · d⁻¹ = 1` if
   `ρ ≅ π` and `0` otherwise.

The proof uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Sources

Laurent Clozel, *Invariant harmonic analysis on the Schwartz space of a reductive p-adic
group*, in Barker and Sally (eds.), *Harmonic Analysis on Reductive Groups*, Progr. Math. 101,
Birkhäuser (1991), §3, the opening character conventions and Proposition 4 (printed p. 107,
PDF p. 118), Corollary 4 and Proposition 5 (printed p. 108, PDF p. 119), and Theorem 3 with its
remark and proof (printed pp. 110–111, PDF pp. 121–122). The tempered character estimate in
Proposition 4 yields the Schwartz character integral of Corollary 4, which is used in (3.1)
to compute the trace. Literature ID
`provided-698170812a35ff43dbc4156af9f67a8384f95d97d5836529575e646643af617b`, SHA-256
`c5cb36139e9cf3ed29fe1338a45488236cc69abdc4806d5ba2180456faba08ba`.

Guy Henniart and Bertrand Lemaire, *Changement de base et induction automorphe pour GL_n en
caractéristique non nulle*, Mém. SMF 124 (2011), II.2.10, ordinary Weyl integration formula
(2) and the note following it attributing the formula to Harish-Chandra, printed p. 72
(PDF p. 80). Literature ID
`provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`, SHA-256
`7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`.
