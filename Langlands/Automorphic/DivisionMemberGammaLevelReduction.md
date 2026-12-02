# Reduction of the conductor bounds at one place to the split places

Module `Langlands.Automorphic.DivisionMemberGammaLevelReduction`, namespace
`Langlands.Automorphic.DivisionHeckeClass`.

## Content

* `DivisionMemberGammaLevelReductionStatement` is the proposition
  `DivisionMemberGammaSplitLevelStatement → DivisionMemberGammaLevelStatement`: the conductor
  bounds and fixed vectors for the irreducible summands of `L²([G'])` at the finite places where
  `E_w ⊗[E] A` is isomorphic to `M_{r+1}(E_w)` (module
  `Langlands.Automorphic.DivisionMemberGammaSplitLevelStatement`) imply them at all places where
  `E_w ⊗[E] A` is a division algebra or a matrix algebra (module
  `Langlands.Automorphic.DivisionMemberGammaLevelStatement`).
* `divisionMemberGammaLevelReduction : DivisionMemberGammaLevelReductionStatement` proves it.

## Proof

The hypothesis of `DivisionMemberGammaLevelStatement` on the place `w` is a disjunction. If every
nonzero element of `E_w ⊗[E] A` is a unit, the conclusion is `divisionMemberGammaLevel_of_division`
(module `Langlands.Automorphic.DivisionMemberGammaDivisionLevel`), proved there from the local
estimates for division algebras of `Langlands.Automorphic.DivisionMemberGammaOrder`. If
`E_w ⊗[E] A ≃ M_{r+1}(E_w)`, the conclusion is the hypothesis
`DivisionMemberGammaSplitLevelStatement` applied to the same data.

The theorem is checked with a raised, finite heartbeat limit: matching the conclusion of
`divisionMemberGammaLevel_of_division` with that of `DivisionMemberGammaLevelStatement` identifies
two elaborations of the group scheme `FiniteAlgebraUnits.groupScheme (Module.finBasis E A)` with
different instance proofs.

## Sources

* P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, in *Représentations des groupes réductifs sur un corps local*, Hermann, 1984, B.1.d,
  printed pp. 79–80 (retained source `bdkv-1984-representations-local-field`): the conductor
  criterion for the subgroups `K_m` of `D^×`. The division case proves the weaker form needed
  here: bounds on the order of the gamma factor rather than the exponent of the epsilon factor,
  with fixed vectors under the congruence subgroups `unitLattice F B ℓ` of units `u` with
  `u - 1 ∈ lattice F B (ℓ + 1)` (module `Langlands.Algebra.LocalDivisionLattices`).
* R. Godement, H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics 260,
  1972, §3, printed pp. 29–31 (retained source `godement-jacquet-1972-zeta-simple-algebras`): the
  Fourier transform (3.1), the zeta integrals `Z(Φ, s, f)` (3.2) and the functional equation of
  Theorem 3.3(4). `IsMemberGammaFactor hG' w ψ n T gam` (module
  `Langlands.Automorphic.DivisionMemberGammaFactor`) asks for some additive Haar measure `μ` on
  `B = E_w ⊗[E] A` such that, for every Schwartz–Bruhat `Φ` and every coefficient `f` of a pair of
  vectors of `T` smooth at `w`, whenever the shifted integrals `Z(Φ, s + (n - 1)/2, f)` and
  `Z(Φ̂, s + (n - 1)/2, f̌)` (with respect to `μ`, `Φ̂ = simpleFourier ψ n μ Φ`) converge absolutely
  on right half-planes and have rational continuations `R` and `R'` in `q_w^(-s)`, the equation
  `R'(q_w^(-(1 - s))) = gam(q_w^(-s)) R(q_w^(-s))` holds wherever the three rational functions are
  defined. For the self-dual `μ` this is the functional equation of Theorem 3.3(4) for the
  unnormalized zeta integrals. The division case uses only this equation, for one test function
  `Φ` and one coefficient whose two shifted zeta integrals the proof shows to converge and computes
  as Laurent polynomials (module `Langlands.Automorphic.DivisionMemberGammaOrder`); it does not use
  the existence part of Theorem 3.3.

The split case is stated, with its sources, on the page of `DivisionMemberGammaSplitLevelStatement`.
The case distinction itself is internal.
