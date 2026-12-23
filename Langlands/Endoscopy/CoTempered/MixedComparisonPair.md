# The inducing and the ambient comparison with a common Aubert duality

Module `Langlands.Endoscopy.CoTempered.MixedComparisonPair`.

Source: Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §7.6, the final inductive
step (case (c)) of the proof of (⋆). There Lemma 4.4.4 is applied twice: once to the pair
of inducing parameters and once to the pair of ambient parameters, in both cases with the
Aubert duality on the irreducible representations of the common group. This module states
the two applications in the form `MixedPairing.Comparison` with a prescribed Aubert duality
`J : B.Duality`, so that a consumer can choose `J` (for instance the dual of a swap) and
compare the resulting dualities by `HEq`.

## The duality as an equivalence

`MixedComparisonKeys.irrEquiv J onto h : B.S.Irr G ≃ B.S.Irr G'`, for `h : G = G'` and a
proof `onto` that every `J.dual H` is surjective, is the bijection `J.dual G` (injective
by `J.injective`) followed by the cast along `h`. `irrEquiv_heq` proves
`HEq (irrEquiv J onto h π) (J.dual G π)`.

## The change of positive key

Lemma 4.4.4 (1) compares the twisted characters at the two positive keys
`(D.choice y s).pos.key` and `(D.choice x (move s)).pos.key`. The structure
`MixedComparisonKeys.KeyChange D H a b β` holds the data for this change from the key `a`
to the key `b`:

- a GL transport `Y : GLTransport D a b H` and an equality `hg` of the groups of `a` and `b`;
- principal rational orbital rows `rows` at `a` and `rows'` at `b` presenting the principal
  matching relations, with every row at `b` the change of a row at `a` along
  `Y.changeGL.symm` and the identity components identified by `hg`
  (`changeGL_symm_twist` proves that `Y.changeGL.symm` intertwines the twists);
- `Y.SameHaar`: the coordinate change carries the Haar measure at `b` to that at `a`;
- `terminal`: the cut distribution of `Y` is `β` times the twisted character at `b`.

These are the hypotheses of `TransportMatchingStatement` (module `TransportMatching`) for
`Y`, together with the sign identity of the cuts. `KeyChange.twisted` is the twisted
distribution at `a` given by `f ↦ Y.cuts (f ∘ Y.changeGL)`. `KeyChange.key`, assuming
`TransportMatchingStatement`, proves that a principal matching pair `(f, t)` at `a` gives
the matching pair `(f ∘ Y.changeGL, t')` at `b` for every `t'` with `HEq t t'`, and that
`X.twisted f = β * (D.L b).extendedTheta (f ∘ Y.changeGL)`. `atKey_heq` proves that a
connected test read at a key presenting the chosen factor is `HEq` to the test itself.

## Statements

`MixedInducingComparisonStatement` is an implication whose premises are
`MixedComparisonAssemblyStatement` (module `MixedComparisonAssembly`) and
`TransportMatchingStatement`. For a pair of keys `(y, x)` it takes:

- the duality `J`, surjective on every group, the group equality `hg`, the identification
  `move : A (B.P y).I ≃+ A (B.P x).I` with its determinant compatibility, and
  `J.sign ^ 2 = 1` on the group of `y`;
- the twist hypothesis of `MixedComparisonAssemblyStatement` with the duality
  `irrEquiv J onto hg.symm`;
- for every `s` a key change `Kc s : KeyChange D H (D.choice y s).pos.key
  (D.choice x (move s)).pos.key (β s)`; the positive twisted distribution at `s` is
  `(Kc s).twisted`, and `J.PrincipalAubert` is assumed for it;
- the remaining hypotheses of `MixedComparisonAssemblyStatement`, with the positive
  dualities `irrEquiv J onto (hp s).symm` and without its hypothesis on the change of the
  positive key, which `KeyChange.key` supplies.

It concludes that there is `P : MixedPairing.Comparison D y x` with `P.move = move`,
`HEq (P.dual π) (J.dual _ π)` for every `π`, `P.sign = J.sign _`, and
`HEq (P.neg s) (N s).factor` for every `s`.

`MixedAmbientComparisonStatement` is an implication whose premises are
`MixedComparisonAssemblyStatement`, `MixedBranchFactorsStatement` (module
`MixedBranchFactors`) and `TransportMatchingStatement`. Its hypotheses are those of
`MixedBranchFactorsStatement` with the duality `irr := irrEquiv Jd onto hG.symm`, the
positive dualities `irrEquiv Jd onto (hp s).symm` and the twisted families
`(Kc s).twisted` of key changes `Kc s`, again without the hypothesis on the change of the
positive key. It concludes that there is `T : MixedPairing.Comparison J y x` with
`T.move = move`, `HEq (T.dual π) (Jd.dual _ π)` for every `π`,
`HEq (T.neg s) (Nn s).factor` for every `s`, and `MixedBranch.Factors E T`.

`MixedComparisonPairStatement` is the conjunction of the two statements.

This file states the three statements and does not prove them; it proves the auxiliary
lemmas `irrEquiv_heq`, `atKey_heq`, `changeGL_symm_twist`, `KeyChange.twisted_apply` and
`KeyChange.key`.
