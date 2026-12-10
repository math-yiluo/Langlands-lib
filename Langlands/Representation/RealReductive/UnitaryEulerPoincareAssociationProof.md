# Proof of the association of Euler–Poincaré functions of `U(p, q)` and twisted Lefschetz functions of `GL_n(ℂ)`

The module `Langlands.Representation.RealReductive.UnitaryEulerPoincareAssociationProof` proves

`theorem Langlands.RealReductive.unitaryEulerPoincareAssociation (n : ℕ) :
  UnitaryEulerPoincareAssociationStatement.{w} n`

for every `n` and every universe `w` of the representation space of `F`. The statement is in
`Langlands.Representation.RealReductive.UnitaryEulerPoincareAssociationStatement`; see its Markdown
page for the precise hypotheses and the notation `U = U(p, q)`, `θ(g) = σ(g)⁻¹`,
`N δ = δ θ(δ)`.

## Proof

After introducing the hypotheses of the statement:

1. **Clause (0), the sign.** `UnitaryEulerPoincare.sign_exists` (module
   `UnitaryEulerPoincare.Sign`) gives `ε ∈ {1, -1}` with `tr(F(δ) θ_F) = ε tr ξK(γ)` whenever `N δ` is
   conjugate to `γ ∈ U`. For `n ≥ 1` (module `SignComplex`), `F` is identified with the tensor model
   `M(g) ⊗ M(ψ(g))` of the holomorphic model `M` of highest weight `κ`, `ψ(g) = v θ(g) v⁻¹`
   (modules `SignModel`, `SignTensor`, `SignTensorGroup`). On this model the operator
   `S = (M(v⁻¹) ⊗ M(v)) P`, `P` the flip, satisfies `S T(g) = T(θ g) S` and `S² = 1`, and the matrix
   of `θ_F` times `S` commutes with the model; by Burnside's theorem for the irreducible differential
   it is a scalar `ε`, `ε² = 1`. Then `tr(F(δ) θ_F) = ε tr M(N δ) = ε tr M(γ) = ε tr ξK(γ)`, the last
   step because `ξK` and `M` restricted to the connected group `U(p, q)` have the same differential
   (modules `SignGroup`, `SignUnitary`). For `n = 0` all spaces are lines.
2. **Clauses (1)–(3).** For the Haar measures, the functions `φ^EP`, `f^EP` and their orbital
   integral hypotheses, `UnitaryEulerPoincare.assembly` (module `UnitaryEulerPoincare.Assembly`) is
   applied with `trG δ = tr(F(δ) θ_F)`, `trU γ = tr ξK(γ)`, the sign of step 1, and:
   - `isRegular_iff_and_isElliptic_iff_of_isConj`, `exists_isConj_unitary`,
     `exists_isConj_twistedNorm` (module `EllipticPoints`);
   - `unitary_centralizer_mass` (module `CentralizerMass`) and `twisted_centralizer_mass` (module
     `TwistedCentralizerMass`), applied to the centralizer measure of each `OrbitMeasures`
     structure, a Haar measure with the given trace density;
   - `unitary_class_count` (module `UnitaryClassCount`) and `twisted_class_count` (module
     `TwistedClassCount`);
   - `integrable_unitaryOrbitFunction` and `integrable_twistedOrbitFunction` (module
     `Integrability`), applied to the quotient measure of each `OrbitMeasures` structure, which is
     regular by `IsCompatible.regular` and therefore finite on compact sets.

The proof uses no hypothesis beyond those of the statement, and only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## Modules

All helper modules are in the namespace `Langlands.RealReductive.UnitaryEulerPoincare` under
`Langlands/Representation/RealReductive/UnitaryEulerPoincare/`: `EllipticPoints`, `Integrability`,
`CentralizerMass`, `TwistedCentralizerMass`, `UnitaryClassCount`, `TwistedClassCount`,
`SignDominance`, `SignModel`, `SignGroup`, `SignUnitary`, `SignTensor`, `SignTensorGroup`,
`SignComplex`, `Sign` and `Assembly`. Each has a Markdown page describing its results and proofs.

## Sources

- Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de
  GL(n)*, Publ. Math. IHÉS 73 (1991): §3.4, (3.19), printed p. 118; Lemma 4.5 and its proof, printed
  pp. 124–125 (twisted centralizers, elliptic tori, the count `2^n`, and the character of the
  descended representation up to sign); (4.15), printed p. 125.
- Clozel–Labesse, *Changement de base pour les représentations cohomologiques de certains groupes
  unitaires*, Appendice A of Labesse, Astérisque 257 (1999): Théorème A.1.1, printed p. 121;
  Corollaire A.1.2, printed p. 123 (association up to an unspecified positive constant); the
  remark following it on the same page (the class count `d(I_p(ℝ)) = binom(n, p)`).
- Clozel–Labesse, *Orbital integrals and distributions*, in *On Certain L-Functions*, Clay Math.
  Proc. 13 (2011), §5, printed pp. 113–114 (the trace of the flip extension).

The Lean proof follows the derivation in the Markdown page of the statement rather than Clozel's
route through transfer and Shelstad's theory.
