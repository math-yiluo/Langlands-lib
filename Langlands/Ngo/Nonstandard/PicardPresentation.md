# Comparing stable masses for two Picard quotients

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 8.2.5,
expresses a local mass as a product of a volume and an orbital integral.
The comparison in Theorem 1.12.7 uses Haar measures matched by an isogeny.
The two chosen integral models can have different volumes for those
measures. This module gives the precise equality of counts equivalent to
the stable orbital identity when the hypotheses of the local mass formula
are available on both sides.

## The two quantities for one model

`PicardPresentation 𝓙 dt` packages the inputs of
[`stableMass_picard`](PicardMass.md) for a commutative affine group `J`
locally of finite type over a nonarchimedean local field, an integral model
`𝓙`, and a measure `dt` on `J(k)`. In particular it includes

* the valued extension with its coefficient automorphism, an action on `M`
  of the [Picard point quotient](../Counting/PicardPoints.md), a compatible
  twist and finiteness of the skeleton,
* the rational and extended actions, the stable orbit, the integral tests,
  the comparison on fixed points and orbits, and the identification of `M`
  with the integral coset locus,
* the compatible stabilizer coordinates, the two integral Lang equations
  and the conjugation law for transporters, and
* finitely many rational classes, the locally constant Galois orbit maps,
  the two Haar measures and a normalized orbital family. The compact open
  subgroup `K` of the acting group has mass one.

For a presentation `P`, `P.orbital` is the stable orbital integral of
`unitTest P.U`. Applying `stableMass_picard` proves that the twisted
groupoid has finite cardinality in the sense of `GroupoidCardinality.IsFinite`
and computes the stable count. `P.count` uses that finiteness proof to take
`stableCard`, the groupoid cardinality with constant weight one. Hence
`P.count_eq` gives

\[
 P.\mathrm{count} = \operatorname{vol}_{dt}(\mathcal J(\mathcal O_k))
                     P.\mathrm{orbital}.
\]

## The comparison

Take a second model `𝓚` of `K` with measure `du` and presentation `Q`.
For a morphism \(p:J\to K\) write \(f\) for its map on rational points,
\(U,V\) for the two integral subgroups, \(I=f(U)\), and \(C=I\cap V\).
`BalancedPicardCount 𝓙 𝓚 p m n` is the relation

\[
 [V:C]\,m=|U\cap\ker f|\,[I:C]\,n.
\]

It is defined using `Subgroup.relIndex` and `Nat.card`. When \(I=V\),
`balancedPicardCount_of_image` reduces this equation to
\(m=|U\cap\ker f|\,n\) by the two self-index identities.

If `MatchesHaar f dt du` holds, `balancedPicardCount_iff` proves that
this relation on `P.count` and `Q.count` is equivalent to
`P.orbital = Q.orbital`. It applies [`haarCount`](HaarCountProof.md)
with `integralOpen` on both models, using `integralOpen_compact` and
the two mass formulas. The comparison of measures gives the same
nonzero factor on the two orbital integrals. Finally,
`balancedPicardCount_of_paired` extracts a morphism representing a
prime-to-residue-characteristic multiple of the rational character
pullback from `PairedHaar` and applies the equivalence to that morphism.
The equality of the resulting counts still requires a geometric argument.
