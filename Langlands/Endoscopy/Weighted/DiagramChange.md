# Splitting changes and the type 3 correction

This module applies the signed orbit calculations to the diagram in
the setting of Kottwitz–Shelstad, *On splitting invariants and sign
conventions in endoscopic transfer*, Lemma 3.4.1 and Proposition 3.5.2,
pp. 8–9. The diagram is indexed by indivisible restricted roots. The
type 3 root is the double of a multipliable representative.

`Ratios` records one nonzero scalar per representative. It must be fixed
by sign reversal on a symmetric orbit. `CorootSystem` takes the signed
coroot maps on the root fields, with a choice of positive signs. At each
symmetric representative the maps satisfy Tate adjointness and the dual
coordinate of the parameter at the distinguished embedding is the
[dual norm](DiagramRootOrbit.md). These are hypotheses on the maps.

`CorootSystem.change` multiplies the inversion products for these
scalars over all representatives. Given a dual cycle, `pair` computes
its pairing with this change. An [asymmetric pair](SplittingChanges.md)
contributes $1$ and its chosen root character is trivial. The [symmetric
calculation](RootOrbitSign.md) gives $1$ for dual norm $1$ and otherwise
the value of the norm character on the scalar. The chosen [extension](DiagramChi.md)
has that restriction. `pair_sq` shows directly that the product has
square $1$, since a fixed scalar squared is a relative norm.

`typeThreeRatios` puts $2$ at every multipliable representative and $1$
elsewhere, as when restoring the original type 3 data after halving.
On a symmetric multipliable row the nontrivial dual sign is $-1$, so
precisely this sign gives the doubled case. The asymmetric rows give
$1$ even in that case. Thus `pair_two` gives each individual correction,
and `pair_typeThree` identifies the product with the full
[`typeThreeCorrection`](RootFactor.md). This calculation concerns the
change of the splitting data. Comparing the pinned representatives of
two splitting invariants also requires a comparison of their Weyl lifts.
