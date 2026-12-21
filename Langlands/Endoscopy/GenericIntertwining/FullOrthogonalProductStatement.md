# Products of the same-Levi integrals for the full even orthogonal group

## Source

- J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
  Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333, §IV.1, p. 283, (12): for a
  representation `π` of finite length of a Levi subgroup `M` and `P, P', P''` in `P(M)` with
  `d(P', P) = d(P', P'') + d(P'', P)`, one has `J_{P'|P}(π) = J_{P'|P''}(π) J_{P''|P}(π)`.
  The proof is the iterated integral on p. 279, inside the proof of Théorème IV.1.1.
- J. Arthur, *The endoscopic classification of representations: orthogonal and
  symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3, pp. 82–83 (PDF
  pp. 98–99): the operators `J_{P'|P}(π_λ)` with the Haar measures fixed on p. 82, and
  the multiplicativity (2.3.9) of Proposition 2.3.1, which rests on this product formula.
- Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
  co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.2, pp. 16–17: the
  parabolic and Levi subgroups of `O_{2n}`.

## Statement

`FullOrthogonalProductStatement.{u, v} : Prop` asserts: for every proof `hf` of
`ClassicalTits.Even.FullParabolicStatement`, every prime `p`, p-adic field `F`, `m : ℕ`,
`d ∈ Fˣ`, standard flag `s`, complex vector space `V` and irreducible admissible
representation `π` of `(fullParabolic hf F s).M` on `V`,

`HasUnramifiedProducts (fun s => fullParabolic hf F s) s π (fullOrthogonalBlockValuation hf F s) q`,

with `q` the residue cardinality of `F`. The group is `ClassicalTits.Even.fullPoints m d`,
the full isometry group `O_{2m+2}(F)`, with the topology of the scope
`Langlands.Endoscopy.ClassicalTits.Even.PadicFull` (module
`Langlands.Endoscopy.Classical.TitsEvenFullTopology`).

`HasUnramifiedProducts` (module `Langlands.Endoscopy.GenericIntertwining.UnramifiedProducts`)
says the following. Let `K` be a compact open subgroup with `G = Q.P K` for every `Q` in
`P(M)`. Let `μ Q Q'` be nonzero, locally finite, right-`N_{Q'}`-invariant Borel measures on
the quotients `(N_Q ∩ N_{Q'}) \ N_{Q'}`, compatible with the chamber distance
(`LeviParabolic.MeasuresCompatibleOn`). Let `J_s` be same-Levi families for the twists
`π_s = π ⊗ q^{-⟨s, H(·)⟩}` that are meromorphic on `P(M)` in the compact picture of `K` and
given by the integrals for `μ` on an open set of parameters. Then on a dense open set of
`s`, `J_{Q''|Q} = J_{Q''|Q'} J_{Q'|Q}` whenever the chamber distance from `Q` to `Q''` is
the sum of the distances through `Q'`, and `J_{Q|Q} = 1`.

## Notes

- `ClassicalUnramifiedProductStatement` is the corresponding statement for the connected
  matrix models. Its even orthogonal clause excludes the flags without wing whose cuts end
  at `m` when `d` is a square. No flag is excluded here, as in
  `FullOrthogonalContinuationStatement`: for such a flag the full Levi subgroup is
  `GL_{n_1} × ⋯ × GL_{n_k} × O_2` with a split middle `O_2`, whose split centre has only the
  `k` general linear coordinates seen by the block valuation.
- Why the statement is expected. Every `fullN s` lies in `SO_{2m+2}`, so the integrals
  defining `J_{Q'|Q}` on `O_{2m+2}` are integrals over the same unipotent quotients as on
  `SO_{2m+2}`. On the cone of `J_{Q''|Q}`, which lies in the cones of `J_{Q'|Q}` and
  `J_{Q''|Q'}` when the distance is additive, the compatibility of the measures splits the
  integral over `(N_Q ∩ N_{Q''}) \ N_{Q''}` into the iterated integral, and Fubini gives the
  product formula. `μ Q Q univ = 1` gives `J_{Q|Q} = 1`. Meromorphy extends both identities
  from the open set where the families are given by the integrals to a dense open set. The
  convergence cones are those of `FullOrthogonalContinuationStatement`; its Notes explain
  them in the split-middle case.
- The existence of families `J` with the two hypotheses, for every admissible choice of `K`
  and `μ`, is `FullOrthogonalContinuationStatement`.
- The chamber distance is `chamberDistance` of `parabolicsWithLevi`, for the full group; its
  geometry is `FullOrthogonalChamberStatement`.
