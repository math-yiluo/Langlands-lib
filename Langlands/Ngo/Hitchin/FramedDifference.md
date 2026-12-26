# Detecting uniqueness of framed isomorphisms by evaluation

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§4.5.6–4.5.7,
pp. 62–63, frames a torsor at a point to rigidify the Picard stack.
`FramedTorsor.thin_iff` isolates the exact condition for the resulting
arrows to be unique when they exist.

Let $H$ be a commutative group scheme over $Y$, flat and locally of finite
presentation, and let $Z\to Y$ be any framing scheme. For any two framed
fppf $H$-torsors, the set of frame-preserving isomorphisms has at most one
element if and only if the evaluation homomorphism $H(Y)\to H(Z)$ is
injective, where the uniqueness assertion is quantified over all pairs.

For two unframed isomorphisms $f,g:P\to Q$, their pointwise difference
is an $H$-valued point over $P$. Commutativity and equivariance imply that
it is unchanged when a point of $P$ is translated. Since $P\to Y$ is an
fppf cover this descends to the section `homDifference f g`. Its evaluation
at any test point of $P$ is the difference of the two images. It is the
identity section exactly when $f=g$. Two framed maps agree at the frame,
so injectivity detects equality. This direction only uses commutativity
and the torsor hypotheses. Conversely, two sections with equal evaluations
give two maps from the trivial torsor framed by the unit to the same
trivial torsor framed by their common evaluation. Equality of those maps
recovers equality of the sections via `trivializationEquiv`.
