# The inner-form relative factor on the Weil domain

Module `Langlands.Endoscopy.TransferFactor.WeilInnerFormStatements` states the inner-form
versions of Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
Theorem 3.7.A and Lemmas 4.1.A and 4.1.C, and the specialization of §3.7 to the identity twist.
The factor is the relation `IsInnerFormRelativeFactorValue` of [InnerForm](InnerForm.md), with
its §3.4 torus `U` and pairing. The specialization uses the quotient relation
`IsRelativeFactorValue` of [Relative](Relative.md).

The four closed propositions use [the Weil fixed-data predicate](WeilRelativeStatements.md),
`Weil.IsQuasiSplitTransferData`, instead of the fixed data of `RelativeStatements`. In
particular they use a continuous, dense `q : W → Gal(K/F)`, actual pinned dual realizations,
and the correspondence only on tori. Here `F` is nonarchimedean local and `K` is a separable
closure. For an inner form `G'`, `IsBaseChangePointIso F K ψ` says that the map
`ψ : G'(K) ≃* G(K)` comes from an isomorphism over `K`, not just an isomorphism of abstract
groups. The hypotheses that the cochain realizes the inner twist and that the two pairs have
admissible choices are in `IsInnerFormRelativeFactorValue`.

- `Weil.InnerFormRelativeFactorIndependenceStatement` compares two values at the same pairs
  with strongly regular `G'`-points. Both the witnesses for the value relations and the
  cochains realizing `ψ` can differ.
- `Weil.InnerFormRelativeFactorTransitivityStatement` compares the values for `(1, 2)`,
  `(2, 3)` and `(1, 3)` with three strongly regular `G'`-points, using one cochain. It says
  `r₁₂ * r₂₃ = r₁₃`.
- `Weil.InnerFormRelativeFactorConjugacyStatement` takes ordinary local endoscopic data
  (`D : StandardEndoscopicDatum L`). It compares values after replacing the first
  `H(F)`-point by an `H(K)`-conjugate and the first `G'(F)`-point by a `G'(F)`-conjugate. The
  reference pair and the cochain are fixed.
- `Weil.InnerFormQuasiSplitCompatibilityStatement` compares the two value relations for
  `G' = G`, `ψ = id` and the trivial cochain. The §3.4 class on `U` then has the cochain
  formula `left(v)⁻¹ right(v̄)` from the two quasi-split invariants. Evaluating against `s_U`
  accounts for `Δ_III₁(1) / Δ_III₁(2)` in the quasi-split quotient, since each quasi-split
  term uses the inverse pairing with `s_T`.

## The local condition in Lemma 4.1.C

In §1.2(iii)–(iv)(a), p. 5, $s$ belongs to $\widehat G$ and the local central cocycle
is trivial in cohomology. `StandardEndoscopicDatum` uses `L.untwisted` and supplies
`D.cohomologous : Cohomologous L 1 D.cocycle`. Thus if the cocycle is
$w\mapsto z\,w(z)^{-1}$, replacing $s$ by $z^{-1}s$ removes it. This gives a fixed
lift in $\widehat T$ without changing the restriction to $\widehat{T_{\mathrm{sc}}}$.
In the argument on pp. 29–30, lifting a rational conjugation can introduce a cocycle
in the kernel of $G_{\mathrm{sc}}\to G$. Its class in $H^1(F,T_{\mathrm{sc}})$
maps to zero in $H^1(F,T)$, so functoriality makes its pairing with the restriction
of the fixed lift trivial. This explains the full $G'(F)$ conjugation in the statement.

Independence, transitivity and compatibility retain the more general matrix data of
`Weil.IsQuasiSplitTransferData`. Their formulations extend the indicated LS comparisons
by leaving the ambient twist and central class as parameters. All four statements
compare existing values. This module supplies no proofs, existence of admissible
choices, construction of the torus correspondence or treatment of z-extensions.
