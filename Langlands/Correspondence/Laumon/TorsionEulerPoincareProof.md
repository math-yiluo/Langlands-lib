# The Grothendieck–Ogg–Shafarevich formula with finite coefficients

`Langlands.Henniart.Laumon.torsionEulerPoincare` proves `TorsionEulerPoincareStatement` from
[`EulerPoincare`](EulerPoincare.md).

## The statement

Let `k` be a finite field, `X` a proper smooth integral curve over `k`, `U ⊆ X` a nonempty open,
`Λ` a finite field with `ringChar Λ ≠ ringChar k`, and `F` a finite locally constant étale sheaf
of `Λ`-modules on `U`. Then:

1. the groups `H^i_c(U_k̄, F) = torsionCompactCohomology Λ (openOver X U).hom F i` are
   finite-dimensional over `Λ`;
2. only finitely many of them are nonzero;
3. at every closed point `z ∉ U` there is a completion choice (`PointCompletionChoice`), and the
   Swan conductor `torsionPointSwan Λ U F z` equals the one computed with any such choice;
4. `χ_c(U_k̄, F) = rank(F) · χ_c(U_k̄, Λ) - Σ_{z ∉ U} deg(z) · sw_z(F)`.

Source: Raynaud 1965, §3, Théorème 1 and its form (2 ter), p. 133, proved in §4, pp. 133–137.

## Proof

`torsionEulerPoincare : TorsionEulerPoincareStatement.{u}` follows Raynaud's proof through
results of the Library, all in universe `u`.

- `torsionEulerPoincareReduction` (in
  [`TorsionEulerPoincareReduction`](TorsionEulerPoincareReduction.md)) proves

  `TorsionFinitePushforwardStatement → TorsionPrimeToCharGaloisCoverStatement → TorsionEulerPoincareStatement`.

  It supplies the finiteness clauses 1 and 2, the independence of the Swan conductor (clause 3)
  and the reduction of the formula (clause 4) to the two steps by the induction step, the
  additivity of the Swan conductor and Artin's induction theorem for modular representations.
- The finite direct image step `TorsionFinitePushforwardStatement` (Raynaud, §4, Lemme 1,
  pp. 133–134) is `torsionFinitePushforward` (in
  [`TorsionFinitePushforwardProof`](TorsionFinitePushforwardProof.md)).
- The prime-to-`ℓ` Galois cover step `TorsionPrimeToCharGaloisCoverStatement` (Raynaud, §4,
  Lemme 2, pp. 134–136, and the end of the proof of Théorème 1, p. 137) is
  `torsionPrimeToCharGaloisCoverReduction` (in
  [`TorsionPrimeToCharGaloisCoverReduction`](TorsionPrimeToCharGaloisCoverReduction.md)) applied
  to
  - `torsionFinitePushforward`;
  - the induction step `galoisCoverInduction` (in
    [`GaloisCoverInductionProof`](GaloisCoverInductionProof.md));
  - the twist invariance of `χ_c` for cyclic covers of order prime to `ℓ`,
    `cyclicGaloisCoverCompactEulerTwist` (in
    [`CyclicGaloisCoverCompactEulerTwistProof`](CyclicGaloisCoverCompactEulerTwistProof.md));
  - the local Galois modules of the sheaf attached to a representation of the group of a Galois
    cover, `galoisCoverBoundaryModule` (in
    [`GaloisCoverBoundaryModuleProof`](GaloisCoverBoundaryModuleProof.md)).

## Sources

- M. Raynaud, *Caractéristique d'Euler-Poincaré d'un faisceau et cohomologie des variétés
  abéliennes*, Séminaire Bourbaki, exposé 286, 1965, §3, Théorème 1, p. 133, and §4,
  pp. 133–137.
