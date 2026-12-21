# Products of the same-Levi integrals for the p-adic classical groups

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), 235–333, §IV.1, p. 283, (12): for a
representation `π` of finite length of a Levi subgroup `M` and `P, P', P''` in `P(M)` with
`d(P', P) = d(P', P'') + d(P'', P)`, one has `J_{P'|P}(π) = J_{P'|P''}(π) J_{P''|P}(π)`. The
proof is the iterated integral on p. 279, inside the proof of Théorème IV.1.1.

J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, AMS Colloquium Publications 61 (2013), §2.3, pp. 82–83: the operators
`J_{P'|P}(π_λ)` for `λ ∈ a*_{M,ℂ}`, with the Haar measures fixed on p. 82. The
multiplicativity (2.3.9) of the normalized operators in Proposition 2.3.1 rests on this
product formula. For unitary groups, C. P. Mok, *Endoscopic classification of
representations of quasi-split unitary groups*, Mem. AMS 235 (2015), §3.3, follows the same
conventions.

## Statement

`ClassicalUnramifiedProductStatement.{u, v, w} : Prop` is the conjunction of three clauses,
one for each family of matrix models over a p-adic field `F : PadicField p`. Each clause
takes a standard index, a complex vector space `V` and a representation `π` of the standard
Levi subgroup on `V` with `Langlands.IsAdmissible π` and `π.IsIrreducible`. It asserts
`HasUnramifiedProducts std i π H q` (module
`Langlands.Endoscopy.GenericIntertwining.UnramifiedProducts`) for:

1. `SplitBC.points b n F` (`Sp_{2n}` and `SO_{2n+1}`), `std c = SplitBC.standardParabolic F c`
   for cuts `c : EvenOrthogonal.Cuts n`, `H = splitBCBlockValuation F b c`, and `q` the
   residue cardinality of `F`;
2. `EvenOrthogonal.MatrixModel.points m d` (quasi-split `SO_{2m+2}` of discriminant `d`),
   `std s = EvenOrthogonal.MatrixModel.standardParabolic F s` for standard flags `s`,
   `H = evenOrthogonalBlockValuation F s`, and `q` the residue cardinality of `F`. The clause
   carries the hypothesis `s.wing = none → s.cuts.last = m → ¬ IsSquare (d : F.Carrier)`;
3. `QuasiSplitUnitary.points F E b n` for a quadratic extension `E/F`,
   `std c = QuasiSplitUnitary.standardParabolic F E b c`, `H = unitaryBlockValuation F E b c`,
   and `q` the residue cardinality of `E`.

The block valuations are defined in `Langlands.Endoscopy.GenericIntertwining.BlockValuation`.

Unfolded, each clause says the following. Let `K` be a compact open subgroup with
`G = Q.P K` for every `Q` in `P(M)`. Let `μ Q Q'` be nonzero, locally finite,
right-`N_{Q'}`-invariant Borel measures on the quotients `(N_Q ∩ N_{Q'}) \ N_{Q'}`, compatible
with the chamber distance (`LeviParabolic.MeasuresCompatibleOn`). Let `J_s` be same-Levi
families for the twists `π_s = π ⊗ q^{-⟨s, H(·)⟩}`, `s : κ → ℂ`, that are meromorphic on
`P(M)` in the compact picture of `K` and given by the integrals for `μ` on an open set of
parameters. Then on a dense open set of `s`, `J_{Q''|Q} = J_{Q''|Q'} J_{Q'|Q}` whenever the
chamber distance from `Q` to `Q''` is the sum of the distances through `Q'`, and
`J_{Q|Q} = 1`.

## Notes

- Why the statement follows from Waldspurger's work. An irreducible admissible
  representation has finite length. As in `ClassicalContinuationStatement`, the cones of
  convergence of Théorème IV.1.1 pull back to nonempty open sets of parameters `s`. The
  same-Levi integral of `J_{Q'|Q}` is holomorphic in the compact picture on its whole cone.
  It agrees with `J` on the open set given by `SameLeviFamily.RealizesOn`, so by
  meromorphy it agrees with `J` on the part of the cone where the denominator does not
  vanish. On the cone of `J_{Q''|Q}`, which lies in the other two cones, the compatibility
  of the measures gives the product formula by Fubini. Meromorphy extends it to a dense
  open set. The Markdown page of `UnramifiedProducts` gives the details.
- The excluded flags are those of `ClassicalContinuationStatement`, where the twists
  `π_s` do not reach a cone of convergence for some pair. There no family satisfies
  `SameLeviFamily.RealizesOn`, so the clause would hold vacuously. The hypothesis keeps
  this statement on the flags of `ClassicalContinuationStatement` and spares a proof of
  divergence.
- The existence of families `J` with the two hypotheses, for every admissible choice of
  `K` and `μ`, is `ClassicalContinuationStatement`.
