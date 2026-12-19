# Maps from the module induced from the compact Levi

Let \(E\) be a module for the compact Levi pair and \(C\) an intermediate pair module. `LeviInduced.arrowEquiv` gives the linear equivalence
\[
 \operatorname{Hom}_{(\mathfrak g_{\mathbb C},B)}
   (U(\mathfrak g_{\mathbb C})\otimes_{U(\mathfrak b)}E,C)
 \simeq \operatorname{Hom}_B(E,C),\qquad B=K\cap L.
\]
This is the compact Levi version of the universal property in `CompactEnvelopingInductionUniversalProof`. It supplies the projectivity and the description of arrow spaces needed when resolving a restricted compact test.

Restriction evaluates a pair map on \(1\otimes x\). The enveloping algebra action then determines its value on every \(a\otimes x\), giving injectivity. For surjectivity, a compact intertwiner \(t\) respects the action of \(\mathfrak b\) by differentiation along the geometric Levi inclusion. The formula \(a\otimes x\mapsto a\,t(x)\) therefore annihilates the balancing relations. Covariance of the enveloping action and left multiplication give the two intertwining identities on pure tensors, which determine the identities on the quotient.

`LeviInduced.projective` lifts maps whose values lie in the image of a pair morphism. Semisimplicity of the source of that morphism under the compact Levi group gives an equivariant lift on the generators. Extend it by the adjunction. Its composite agrees with the given map by injectivity of restriction. This allows coefficient modules in a different universe from the induced module.
