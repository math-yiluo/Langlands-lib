# Picard ranks on a geometric twisted cameral fibre

`CameralPicardRankStatement` combines the dimension comparison of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §§4.9.1–4.9.4, with the
change under rigidification in §4.5.6. This is a conditional formulation.
It separates the calculation of ranks from the existence and geometry of
the comparison groups and maps.

Use the hypotheses of `CameralPicardDefectStatement` on the curve, root
datum in good characteristic, toral twist, finite étale outer frame, line
bundle, parameter and Weyl action. At a geometric point \(b\) of the
generically regular base let \(Y\) be the test curve and let \(J\) be
`testCentralizer` for a given commutative group \(J_0\) on the twisted
base. Write \(d=\mathrm{cameralDelta}(\Omega,b)\) with the action on
characters `deckCharacterAction act`. For the application one takes the
full twisted regular centralizer as \(J_0\).

## Hypotheses on the comparison

* For \(j:J\to K\), `CameralPicardDiscs` and `HasPicardDiscProduct` give
  the compatible local comparisons and a product description of the
  group of reductions, as in `CameralPicardDefect`.
* \(L,Q\) are smooth group models for the fppf sheaves of unframed
  Picard classes of \(J,K\). `ProperNeutralPicard Q` requires a proper
  neutral component of \(Q\).
* `FiniteEtalePicardReduction j L Q` concerns the ordinary scheme kernel
  of extension \(e:L\to Q\). Given any representing group of reductions
  and a map from it to this kernel, if both maps agree with the torsor
  operations on every test, forgetting the trivialization is finite,
  étale and surjective. The condition is a hypothesis on these maps.

The conclusion gives `Nonempty (PicardDefectComparison Y J d)`,
`HasPicardAffineRank Y J d` and a number \(a_0\) for which the specified
\(L\) has Chevalley ranks \((a_0,d)\).

## Regular mark

For a mark in the regular open and a rigidified model \(E'\), assume
`HasFramingProjection`. This asks for an affine homomorphism \(E'\to L\)
smooth of some relative dimension, with an étale homomorphism from the
marked group to its kernel. On each test family the image of a framed
torsor must be the class of a torsor identified with its underlying
torsor via `onFramedTest`. That functor reassociates pullbacks of the curve
and uses the comparison of the pulled back groups. The conclusion gives
a relative dimension \(r\) of the marked group and Chevalley ranks
\((a_0,r+d)\) for \(E'\). No value of \(r\) is assumed.
