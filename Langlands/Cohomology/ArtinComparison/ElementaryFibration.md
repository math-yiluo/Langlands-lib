# Curve compactifications for the elementary fibration argument

SGA 4, Exposé XI, Définition 3.1 (`sga4-1973-tome3-deligne-xvii-original-scan`,
printed pp. 68–69, PDF pp. 71–72) calls \(f : X \to S\) an elementary
fibration when it embeds as \(X = \bar X \setminus Y\) through an open
immersion \(j : X \to \bar X\) dense in every fibre, over a smooth projective
\(\bar f : \bar X \to S\) whose fibres are geometrically irreducible curves,
with \(Y \to \bar X\) a closed immersion and \(\bar f|_Y : Y \to S\) a finite
étale covering with nonempty fibres.

`HasRelativeCurveCompactification f` records these data for a morphism of
schemes \(f : X \to S\): schemes \(P\) and \(D\) with an open immersion
\(j : X \to P\), a closed immersion \(i : D \to P\) and \(p : P \to S\) with
\(p \circ j = f\), the image of \(j\) equal to the complement of the image of
\(i\), \(p\) smooth of relative dimension \(1\), proper and geometrically
irreducible, and \(p \circ i\) finite, étale and surjective. It asks for
properness instead of projectivity; properness is what the topological
argument uses. Density of \(j\) in each fibre is not required separately:
each fibre of \(p\) is an irreducible curve and the fibre of \(D\) is finite,
so the fibre of \(X\) is a nonempty open subset of an irreducible space.

`HasRelativeCurveCompactification.baseChange` proves that these data pull
back along any morphism \(S' \to S\): the compactification, the open and
closed immersions and the boundary are base changed, the images of the two
immersions pull back as subsets, and each listed property of morphisms is
stable under base change.

`ArtinElementaryFibrationNeighborhoodStatement` is the inductive step of
Proposition 3.3 (statement on printed p. 69, PDF p. 72, proof through
printed p. 72, PDF p. 75). Proposition 3.3 gives, for a smooth scheme over
an algebraically closed field and a rational point \(x\), an open
neighbourhood of \(x\) that is a good neighbourhood (Définition 3.2, a tower
of elementary fibrations). Its proof reduces to finding a neighbourhood
\(U\) of \(x\) and an elementary fibration \(U \to V\) with \(V\) smooth of
dimension one less, which is the form stated here. For every \(n\), every affine complex scheme \(X\) smooth of
relative dimension \(n+1\) over \(\mathbf C\), and every complex point \(x\), it
asserts an open \(U \subseteq X\) containing \(x\), an affine complex scheme
\(S\) smooth of relative dimension \(n\) over \(\mathbf C\), and a morphism
\(f : U \to S\) over \(\mathbf C\) with `HasRelativeCurveCompactification f`.
In SGA the base of the elementary fibration need not be affine; an affine
open neighbourhood of the image of \(x\) in the base can be chosen, and the
fibration and its compactification restricted over it. This statement is
not proved here.
