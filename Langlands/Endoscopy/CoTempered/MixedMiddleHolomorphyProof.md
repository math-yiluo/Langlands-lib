# Holomorphy at the origin for the twisted middle operator

`mixedMiddleHolomorphy` proves
[`MixedMiddleHolomorphyStatement`](MixedPairInputs.md). Write \(P\) for the
complementary row `hat`, \(T\) for `tgt₀` and \(R\) for `base`. The operator
acts on the induction of \(P\) and
\[
  Q=R|\det|^{-1/2}\times R|\det|^{1/2}.
\]
The normalizing factors use the reference pair \((P,T)\). The conclusion is
a linear equivalence \(U\) satisfying `MixedOperators.IsPairTwistedValue` at
\((0,0)\) for every prescribed twisted automorphism \(\beta\) of \(Q\).

The proof applies
[`mixedMiddleHolomorphyReduction`](MixedMiddleHolomorphyReductionProof.md)
to two results.

1. [`coTemperedHalfShift`](CoTemperedHalfShiftProof.md) gives regularity of
   the exchanges of \(R\) and \(P\) at both half shifts in both orders.
   Indeed, the centered Speh products give the bound
   \(\operatorname{Re}(a-b)>-1\), satisfied by either sign of \(1/2\).
   After pinned pullback and induction in stages the ordered blocks are
   \((R,R,P)\) with exponents \((-1/2,1/2,0)\). Moving \(P\) to the front
   crosses each copy of \(R\) once. Regularity for the reverse exchanges
   lets the normalized cocycle give a bijective value.
2. [`mixedMiddleFactors`](MixedMiddleFactorsProof.md) compares the refined
   normalizer on the affine slice with the normalizer for the pulled-back
   reference blocks. Their ratio is represented by \(a/b\), with \(a,b\)
   regular and nonzero at the origin. The
   [descent argument](MixedReferenceDescent.md) uses the cleared identity
   on a nonempty open set and multiplies the transported value by
   \(a(0)/b(0)\). Thus it preserves bijectivity even if the separate
   normalizing factors cannot be evaluated directly at zero.

The reduction composes the pinned pullback, the resulting reference value
and the shape and block equivalences. The given \(\beta\) supplies the
middle block equivalence and does not enter the scalar comparison.

This is the holomorphy step in the proof of Proposition 4.5.2 of Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, [arXiv 2410.13504v3](https://arxiv.org/pdf/2410.13504v3),
p. 96. See [the reduction](MixedMiddleHolomorphyReduction.md) for the
relation to Lemma 1.7.3 on p. 26 and Mœglin–Waldspurger, *Le spectre
résiduel de GL(n)*, I.6.3(ii). The Lean proof of the exchanges uses the
unitary holomorphy bound from I.10 as explained in the half-shift proof.
