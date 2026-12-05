# Comparison of the products of local gamma factors on Ω

`divisionOutsideComponentsGammaComparison` proves
`DivisionOutsideComponentsGammaComparisonStatement`. Let `A` be a central
division algebra of dimension `(r + 1)²` over a number field `E`, `G' = Aˣ`
its unit group scheme, and `T`, `T₁` irreducible summands of `L²([G'])` with
the same components outside a finite set `Ω` of finite places
(`IsOutsideComponentsMember`: spherical Hecke character `χ_p` at every finite
`p ∉ Ω` and an isometric copy of a fixed irreducible representation `σ` of
`G'(E_∞)`). Fix nontrivial unitary additive characters `ψ_w` of `E_w`. If
`γ_w ≠ 0` and `γ₁_w ≠ 0` are local gamma factors of `T` and `T₁` at the places
`w ∈ Ω` (`IsMemberGammaFactor`), then there is a constant `c ≠ 0` with

`∏_{w ∈ Ω} γ_w(q_w^(-t)) = c ∏_{w ∈ Ω} γ₁_w(q_w^(-t))`

for all sufficiently large real `t`. For the unit group of a division algebra,
this is the gamma-product comparison obtained by dividing the global functional
equations in the proof of Deligne–Kazhdan–Vignéras, B.1.e (printed p. 81).

## Lean proof

1. `divisionOutsideComponentsZetaComparison`, in
   `Langlands.Automorphic.DivisionOutsideComponentsZetaComparisonProof`,
   proves `DivisionOutsideComponentsZetaComparisonStatement`. For any
   additive Haar measures on `E_w ⊗_E A` at the places `w ∈ Ω`, there are
   continued local zeta integrals `R w ≠ 0`, `R' w` of `T` and
   `R₁ w ≠ 0`, `R₁' w` of `T₁` (`IsMemberZetaPair`) and a constant
   `c ≠ 0` such that the products over `Ω` of the quotients
   `R' w (q_w^(-(1 - t))) / R w (q_w^(-t))` for `T` and for `T₁` agree up to
   the factor `c` for all large real `t`. Its proof factors the global zeta
   integrals and divides the equations for `T` and `T₁` given by
   `DivisionZeta.divisionGlobalZetaFunctionalEquation`. This theorem
   establishes the meromorphic reflection for all summands, including
   automorphic character lines, by weighted Poisson summation with the
   zero terms retained in the Mellin continuation. The equal spherical
   quotients at the additional finite places cancel.

2. `divisionOutsideComponentsGammaComparisonReduction`, in
   `Langlands.Automorphic.DivisionOutsideComponentsGammaComparisonReduction`,
   proves `DivisionOutsideComponentsGammaComparisonReductionStatement`, the
   implication from `DivisionOutsideComponentsZetaComparisonStatement` to
   `DivisionOutsideComponentsGammaComparisonStatement`. For each `w ∈ Ω`,
   `IsMemberGammaFactor` supplies an additive Haar measure for which `γ_w`
   satisfies the local functional equation
   `R'(q_w^(-(1 - s))) = γ_w(q_w^(-s)) R(q_w^(-s))` for every pair `(R, R')`
   of continued zeta integrals of `T` (`IsMemberZetaPair`), and likewise for
   `γ₁_w` and `T₁`. For all but finitely many real `t` (a nonzero polynomial
   vanishes at `q_w^(-t)` for finitely many `t`), each quotient
   `R' w (q_w^(-(1 - t))) / R w (q_w^(-t))` therefore equals
   `γ_w(q_w^(-t))`. The zeta comparison, applied to these measures, then
   gives the proportionality of the products of gamma factors.

The term `divisionOutsideComponentsGammaComparisonReduction
divisionOutsideComponentsZetaComparison` is the proof.

## Sources

* P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres
  centrales simples p-adiques*, in *Représentations des groupes réductifs
  sur un corps local*, Hermann, 1984, B.1.e. The lemma states separate
  equalities of the partial `L`- and `ε`-factor products (printed p. 80).
* R. Godement, H. Jacquet, *Zeta Functions of Simple Algebras*, LNM 260,
  1972. Theorem 3.3 (2) and (4) gives the rational continuation and local
  functional equation (printed pp. 30–31). Theorem 13.8 gives the global
  reflection for admissible cuspidal coefficients, and Corollary 13.8
  expresses the functional equation in terms of `L`- and `ε`-factors
  (printed p. 179).
* A. Weil, *Basic Number Theory*, 2nd ed., Springer, 1973, Chapter XI,
  §2, Proposition 2 and its proof (printed pp. 204–206). The
  division-algebra calculation of the contributions from `Φ(0)` and
  `Φ̂(0)` is the basis for the zero-term calculation in
  `DivisionZeta.divisionGlobalZetaFunctionalEquation`.
