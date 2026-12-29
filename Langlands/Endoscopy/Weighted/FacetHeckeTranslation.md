# Translation of parabolic heights

`HeckeTranslationHeightStatement` isolates the effect of the translation
extracted in the calculation of Waldspurger, *Endoscopie et changement de
caractéristique, intégrales orbitales pondérées* (2009), Proposition 4.5,
pp. 1780–1782. This is an internal formulation for an arbitrary translation
of the positions of the common apartment.

Fix an inherited chart, a parabolic \(J\) with Levi roots \(T\), an
invariant Euclidean realization \(e\), and a base position \(v_0\).
Let \(n\) belong to the Iwahori–Weyl group at \(v_0\). Suppose that
\(n(v)=v+l\) for every position \(v\) and that a rational point \(d\)
carries \(v\) to \(n(v)\) for every such \(v\), in the sense of
`Chart.Carries`. For every rational point \(x\) the statement asserts
\[
 H_J(dx) = \operatorname{pr}_{T}(e^{-1}l_{\mathbb R}) + H_J(x).
\]
Here \(H_J\) is `J.heightVector` and the orthogonal projection is
`t.flatHeight e T l`. In particular, the displacement contributes with
a plus sign to the height. The statement requires no separate hypothesis
that \(d\) normalizes a split torus. This module states the identity.
