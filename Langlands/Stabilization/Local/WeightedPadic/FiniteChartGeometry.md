# Moving a measured chart to a fixed maximal split torus

`Chart.Positioned i C` means that the fixed torus inclusion $i:T\to G$
factors through the composite Levi inclusion `C.incl` over the field.
`Chart.position` constructs such a chart $D$ and a `ChartMove C D` for
any chart $C$ when the field has characteristic zero and $i$ is a maximal
split torus.

## Conjugating the scheme data

`ParabolicLeviTorus.exists_maximalSplitTorus_factor` gives a maximal split
torus of the ambient group that factors through the Levi of $C$.
Rational conjugacy of maximal split tori supplies $g\in G(F)$ and an
isomorphism of the two tori. Conjugate the parabolic inclusion by $g^{-1}$,
retaining the abstract Levi, radical and their maps to the parabolic.
Replace the origin by $g^{-1}z_C\alpha(g)$. The conjugation identity for
`adjointAt` gives the two required squares, for the Levi and the radical.
On rational points this construction takes both subgroup images to their
conjugates by $g^{-1}$. The torus isomorphism followed by the original
factorization now factors $i$ through the new Levi.

## Choosing measures

Take the compact subgroup and factorization from `semistandardCompact` and
form Levi coordinates with `SchemeParabolic.toCoordinates`. To obtain
compatible measures, `normalize` combines the factorization with the closed
product lemma of `SourceChartNormalization` and applies
`IwasawaChart.exists_productHaar` with the given ambient Haar measure and
`Measure.haar` on the Levi. The new radical Haar measure gives the same
modulus by `ParabolicChart.change_haar`. The construction `measured` in
`EllipticLeviProof` supplies a convergent Levi source and `SourceRestriction`
from the resulting Iwasawa formula.

Conjugation preserves the restriction of the ambient character, so the original
admissibility proof applies. Retain the lattice and its coordinates. The
move back to $C$ has identity Levi isomorphism, conjugating element $g$ and
origin coordinate $1$.

## Composition and dimension

For consecutive moves with data $(e,g,b)$ and $(e',g',b')$, `ChartMove.after`
uses $(e\circ e',gg',e(b')b)$. The origin formula follows from left covariance
of $j_C$, and naturality of inner automorphisms gives the twist identity.
`ChartMove.dimension` applies the Lie tangent maps of $e$ and its inverse.
Functoriality makes these linear maps inverse to each other, giving equality
of the two Levi Lie dimensions.
