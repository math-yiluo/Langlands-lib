# Transfer of stalk generators along a closed analytic immersion

Let \(i:X\to Y\) be a closed immersion of schemes over \(\mathbb C\), with
pullback \(i^*\) and direct image \(i_*\) of holomorphic modules on complex
points. The essential image of \(i_*\) consists of the modules annihilated by
holomorphic functions restricting to zero. This applies the ringed-space
closed quotient characterization to the complex points of \(i\). The image of
the adjunction unit \(M\to i_*i^*M\) is such a module, since the functions in
question annihilate its containing module. By full faithfulness of direct
image, its inclusion comes from a morphism to \(i^*M\). The adjunction turns
the map from \(M\) to the image into a section of that morphism, so the inclusion
is a split epimorphism. Thus the original unit is itself an epimorphism.

`ComplexAnalyticClosedGenerationStatement` starts with \(r\) global sections
of a holomorphic module \(G\) on \(X(\mathbb C)\) generating the stalk at
\(x\). There are \(r\) global sections of \(i_*G\) generating its stalk at
\(i(x)\). For the proof, pullback identifies the free module of rank \(r\) on
\(Y(\mathbb C)\) with the free module of rank \(r\) on \(X(\mathbb C)\).
Transpose the generating morphism under the adjunction. The resulting map on
stalks factors through the quotient unit followed by the direct image of the
original stalkwise surjection. The inducing-map stalk comparison makes the
second map surjective at \(i(x)\).
