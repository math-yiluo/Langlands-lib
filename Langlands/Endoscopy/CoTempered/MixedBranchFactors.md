# The factor inputs of the marked comparison from the mixed comparison

Module `Langlands.Endoscopy.CoTempered.MixedBranchFactors`.

Source: Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §7.6, the final inductive
step (case (c)) of the proof of (⋆). There Lemma 4.4.4 is applied, through
Corollary 4.5.3, to the pair `(y, x)` of the marked comparison, with `x` the Aubert dual
of `y`.

`MixedBranchStatement` (module `MixedBranch`) takes a comparison
`T : MixedPairing.Comparison J y x` together with `MixedBranch.Factors E T`. These are the
field normalizations, the scalars of the negative factors at `0` and at the flip
`T.move.symm (p.component p.flipAll)`, and the positive factor inputs
(`MixedSplitInput.FactorInput`) at `0` and at the flip. This module states how such a `T`
is obtained from `MixedComparisonAssemblyStatement` (module `MixedComparisonAssembly`).

## Statement

`MixedBranchFactorsStatement` is an implication whose first premise is
`MixedComparisonAssemblyStatement`. Here `J` is the family of transfers and `Jd` the
duality. The data and hypotheses are:

- the context of `MixedBranch.Factors`: the case `c`, the chain `C`, the block duality
  `dual` with `hρ` and `hg`, the presentation `p` of `x`, and the expansion `E`;
- the data of the comparison: the group equality `hG`, the identification
  `move : A (B.P y).I ≃+ A (B.P x).I`, the duality
  `irr : B.S.Irr (B.P y).group ≃ B.S.Irr (B.P x).group`, the determinant compatibility
  of `move`, and `Jd.sign ^ 2 = 1` on the group of `y`;
- every hypothesis of `MixedComparisonAssemblyStatement` for the pair `(y, x)`, `move` and
  `irr`. These include the positive dualities `pdual`, the scalars `β`, the twisted
  families `Tw` and the co-tempered negative data `Nn : ∀ s, J.Negative R₀ Jd y x s (move s)`;
- the hypotheses of `PacketTable.Transfers.Negative.neg_singleton` at the flip. The
  negative multiset of `x` at `p.component p.flipAll` is a single block `b`. An
  identification `e` of the infinitesimal classes of `R₀` with the irreducible basis of the
  Weil group of `c.X.D.factors.E` intertwines the duality of `R₀` with the (conjugate)
  dual. Under `e` the classes of `b` are those of `c.X.D.factors.gl`;
- the field normalizations of `MixedBranch.Factors`: a common parity `ε` of the old blocks
  and of `c.X.D.factors.gl`, an involution `σ` of `E` over `F` that is continuous and
  trivial exactly when there is no quadratic lift, a `σ`-invariant additive character
  `ψW`, and a full correspondence `cor`;
- positive factor inputs at `0` and at the flip `s₁ = move.symm (p.component p.flipAll)`.
  Let `F₀` be any factor comparison from the positive packet of `y` at `s` to that of `x`
  at `move s` (for `s = 0` and `s = s₁`) whose duality is `pdual s`, whose sign is
  `Jd.sign` and whose scalar is `β s`. Then every hatted family `Y` gives a
  `MixedSplitInput.FactorInput` for `F₀`: for the family `Y.X` at `0`, and for the family
  `Y.X` without its last member at `s₁`. Of `F₀`, a factor input uses only its type and,
  in the signed identity `MixedFactorSign.SignedIdentity`, its duality and its sign.

The conclusion is: there is `T : MixedPairing.Comparison J y x` with `T.move = move`,
`T.dual = irr`, `T.neg s` heterogeneously equal to `(Nn s).factor` for every `s`, and
`Nonempty (MixedBranch.Factors E T)`.

## Use

`MixedBranch.Table A I T j` uses `T` only through `T.dual` and `T.move`. A consumer
therefore states the table hypotheses for `move` and `irr` and rewrites with the two
equalities of the conclusion.

This file states the theorem and does not prove it. The intended proof applies
`MixedComparisonAssemblyStatement` to obtain the positive factors and the commutation
clause. `T` is `MixedComparison.comparison` with these positive factors and the negative
factors `(Nn s).factor`, so `T.move`, `T.dual` and `T.neg` are `move`, `irr` and
`(Nn s).factor` by definition. The field normalizations are those given, the scalar at `0`
is `PacketTable.Transfers.Negative.neg_zero`, the scalar at the flip is
`PacketTable.Transfers.Negative.neg_singleton`, and the positive factor inputs are the
given ones applied to the positive factors of the assembly.
