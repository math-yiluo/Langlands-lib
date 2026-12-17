# Proof of MW Proposition I.10 for Speh blocks over `ℝ` and `ℂ`

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.SpehBlockHolomorphyProof`.
The theorem `spehBlockHolomorphy` proves `SpehBlockHolomorphyStatement` (module
`Archimedean.SpehBlockHolomorphy`). Let `F = ℝ` or `F = ℂ`, `a ∈ Fˣ`, and let every block
`J_k` be a Speh representation `J(δ_k, -c_k/2, c_k/2)` of a discrete series `δ_k`. If
`Re(t_k - t_l) > -1` for all `k < l`, then for every permutation `σ` the normalized operator
`N(σ, J, ·)` for `ψ_a` is holomorphic at `t`, and its values there are nonzero. This is
Proposition I.10 of Mœglin–Waldspurger in the case `e(J_k) = 1`.

The proof applies `spehBlockHolomorphyReductionStatement`, which proves
`SpehBlockHolomorphyReductionStatement`, to two theorems:

- `discreteSeriesSegmentDiagram`, which proves `DiscreteSeriesSegmentDiagramStatement`: the
  segment diagram of MW Lemma I.8 (i)–(ii) for discrete series blocks over `ℝ` and `ℂ`. Under
  its conditions (a)–(c) it gives the holomorphy of the restricted operator `N_σ` on the
  induced segment quotients and that its values are nonzero.
- `segmentQuotientIntertwiningAtPoint`, which proves
  `SegmentQuotientIntertwiningAtPointStatement`: for a permutation `τ` of the blocks and the
  permutation `σ` of the discrete series factors that moves whole segments by `τ`, at a point
  where the diagram is holomorphic, the normalized operator `N(τ, J, ·)` of the segment
  quotients is holomorphic, and each of its values agrees with a value of `N_σ` up to a
  bijective endomorphism of the source and an injection of the target. This is the
  identification `N(σ', J, ·) = N_σ` of MW, printed p. 639.

The reduction combines the two as in MW §I.10. For the permutation `τ` of the statement it
takes `σ` as above and the permutation `w'` sorting the real parts in decreasing order, so that
the conditions of the diagram hold when `Re(t_k - t_l) > -1` for `k < l`; the identification
then transfers holomorphy and the nonvanishing of the values from `N_σ` to `N(τ, J, ·)`. The
Markdown page of `SpehBlockHolomorphyReductionProof` describes that argument.

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989),
  §I.8 and §I.10, printed pp. 633–640 (`moeglin-waldspurger-1989-residual-spectrum`).
