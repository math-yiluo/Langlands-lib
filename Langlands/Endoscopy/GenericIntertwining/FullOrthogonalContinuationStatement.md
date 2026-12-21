# Meromorphic continuation of the same-Levi integrals for the full even orthogonal group

## Source

- J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
  Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), Chapter IV.1, pp. 277–278 (PDF
  pp. 43–44). Théorème IV.1.1: for a connected reductive group, parabolic subgroups
  `P, P'` with Levi `M` and an admissible representation `σ` of `M` of finite length,
  the integrals `J_{P'|P}(σ_λ)` converge for `Re λ` in a translate of a cone and extend
  to rational functions of `q^{-λ}` in the compact picture.
- J. Arthur, *The endoscopic classification of representations: orthogonal and
  symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3, p. 82 (PDF p. 98):
  the twists `π_λ` and the operators `J_{P'|P}(π_λ)` used in (2.3.8).
- Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
  co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.2, pp. 16–17: the
  parabolic and Levi subgroups of `O_{2n}`.

## Statement

`FullOrthogonalContinuationStatement.{u, v} : Prop` asserts: for every proof `hf` of
`ClassicalTits.Even.FullParabolicStatement`, every prime `p`, p-adic field `F`, `m : ℕ`,
`d ∈ Fˣ`, standard flag `s`, complex vector space `V` and irreducible admissible
representation `π` of `(fullParabolic hf F s).M` on `V`,

`HasUnramifiedContinuation (fun s => fullParabolic hf F s) s π (fullOrthogonalBlockValuation hf F s) q`,

with `q` the residue cardinality of `F`. The group is
`ClassicalTits.Even.fullPoints m d`, the full isometry group `O_{2m+2}(F)`, with the
topology of the scope `Langlands.Endoscopy.ClassicalTits.Even.PadicFull` (module
`Langlands.Endoscopy.Classical.TitsEvenFullTopology`). `HasUnramifiedContinuation`
(module `Langlands.Endoscopy.GenericIntertwining.UnramifiedContinuation`) says: for every
compact open subgroup `K` with `G = Q.P K` for `Q` in `P(M)`, and all nonzero measures on
the quotients `(N_Q ∩ N_{Q'}) \ N_{Q'}` that are finite on compact sets and invariant under
right translation by `N_{Q'}`, some same-Levi family for the twists
`unramifiedTwist π H q s = π ⊗ q^{-⟨s, H(·)⟩}` is meromorphic on `P(M)` in the compact
picture of `K` and realizes the same-Levi integrals on an open set of parameters.

## Notes

- `ClassicalContinuationStatement` is the corresponding statement for the connected
  matrix models. Its even orthogonal clause excludes the flags without wing whose cuts
  end at `m`, when `d` is a square. No flag is excluded here. For such a flag the full
  Levi subgroup is `M = GL_{n_1} × ⋯ × GL_{n_k} × O_2`, with a split middle `O_2` in
  which `ε` inverts `SO_2 ≅ GL_1`. Its split centre has only the `k` general linear
  coordinates, and the block valuation sees all of them.
- Why the statement is expected. The intertwining integrals on `O_{2m+2}` are integrals
  over the same unipotent groups as on `SO_{2m+2}`, since every `fullN s` lies in
  `SO_{2m+2}`. If `M` contains an element of determinant `-1`, then
  `O_{2m+2} = SO_{2m+2} Q.P` and restriction to `SO_{2m+2}` identifies `I_Q(π)` with the
  induction from `Q.P ∩ SO_{2m+2}` of the restriction of `π` to `M ∩ SO_{2m+2}`. That
  restriction is admissible of finite length, so Waldspurger's theorem applies on the
  connected group. In the split-middle case the parameters fill only the subspace
  `a_M` of `a_{M°}`. Since `Q` and `Q'` are stable under `ε`, the roots of `A_{M°}`
  controlling convergence come in pairs `e_i ± e_{k+1}`, so a cone of `a_M` still lies
  in the convergence region. If `M ≤ SO_{2m+2}`, then `I_Q(π)` is the induction to
  `O_{2m+2}` of an induced representation of `SO_{2m+2}`. The integrals act on the
  restrictions to `SO_{2m+2}` and to its other coset, which are the connected
  inductions of `π` and of its conjugate by an element of determinant `-1`.
