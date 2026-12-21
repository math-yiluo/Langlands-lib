# Meromorphic continuation of the same-Levi integrals for the p-adic classical groups

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), 235–333, Théorème IV.1.1, p. 278: for a
representation `π` of finite length of a Levi subgroup `M`, and `P, P'` in `P(M)`, the
operator `J_{P'|P}(π ⊗ χ)` is defined by convergent integrals for `⟨Re χ, α̌⟩ > R`
(`α ∈ Σ(P) ∩ Σ(P̄')`) and is rational in the unramified character `χ`.

J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, AMS Colloquium Publications 61 (2013), §2.3, p. 82: the operators
`J_{P'|P}(π_λ)` for `λ ∈ a*_{M,ℂ}`, defined by the integrals (2.3.7) for `Re λ` in a
translate of the chamber of `P`, and by analytic continuation otherwise. For unitary groups,
C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*,
Mem. AMS 235 (2015), §3.3, follows the same conventions.

## Statement

`ClassicalContinuationStatement.{u, v, w} : Prop` is the conjunction of three clauses, one for
each family of matrix models over a p-adic field `F : PadicField p`. Each clause takes a
standard index, a complex vector space `V` and a representation `π` of the standard Levi
subgroup on `V` with `Langlands.IsAdmissible π` (smooth, with finite-dimensional invariants
under every open subgroup) and `π.IsIrreducible`. It asserts
`HasUnramifiedContinuation std i π H q` (module
`Langlands.Endoscopy.GenericIntertwining.UnramifiedContinuation`) for:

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
`G = Q.P K` for every `Q` in `P(M)`, and let `μ Q Q'` be nonzero, locally finite,
right-`N_{Q'}`-invariant Borel measures on the quotients `(N_Q ∩ N_{Q'}) \ N_{Q'}`. Then there
are same-Levi families `J_s` for the twists `π_s = π ⊗ q^{-⟨s, H(·)⟩}`, `s : κ → ℂ`, that are
meromorphic on `P(M)` in the compact picture of `K` and given by the integrals (2.3.7) for
`μ` on an open set of parameters.

## Notes

- Why the statement follows from Waldspurger's theorem. An irreducible admissible
  representation has finite length. Outside the excluded even orthogonal flags, every
  unramified character of `M` is `m ↦ q^{-⟨s, H(m)⟩}` for some `s`. This is because the block
  determinants generate the rational characters of `M` up to finite index (see the Markdown
  page of `BlockValuation`). So the cone of convergence pulls back to a nonempty open set of
  parameters `s`. Waldspurger's denominator `b`, a nonzero polynomial on `X(M)`, pulls back
  to an entire function of `s` that is not identically zero. His numerators pull back to
  entire functions. His compact picture uses a special maximal compact subgroup; the
  Markdown page of `UnramifiedContinuation` explains the passage to any `K` with
  `G = Q.P K`. Invariant measures on `(N_Q ∩ N_{Q'}) \ N_{Q'}` are proportional to
  Waldspurger's `du'`.
- The excluded flags. In the even orthogonal model with `d` a square, take a flag without
  wing whose cuts end at `m`. The middle factor of its Levi subgroup is the split torus
  `SO_2`. The block valuation is trivial on it, because its elements have determinant one. So
  the twists `π_s` move only in the directions of the other blocks. For a parabolic in
  `P(M)` whose chamber makes the `SO_2` coordinate the largest, both roots
  `e_{SO_2} ± e_j` separate it from its opposite. The integral for that pair then requires
  the real part of the `SO_2` exponent of `π` to be large, and this exponent is fixed along
  the family. So for unitary `π` the integral converges for no `s`, and the conclusion fails.
  The same parabolic subgroup and Levi subgroup are those of either wing completion of the
  flag, where the `SO_2` factor is a `GL_1` block of the label shape, so the hypothesis loses
  no Levi subgroup.
- Related Library material. `Langlands.Plancherel.ConditionalParabolicIntertwiningStatement`
  states Waldspurger IV.1.1 for connected reductive group schemes, on the Library's
  scheme-theoretic point groups and their parabolic induction. This statement is about the
  matrix models and the induction of `Langlands.Endoscopy.GenericIntertwining.SameLevi`, and
  does not use it.
