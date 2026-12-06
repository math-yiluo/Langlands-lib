# Counting the unipotent cosets of exponent zero

Given Iwasawa exponents in a positive-size chart, `IwasawaExponents.upperUnipotentQuotient` assigns to an upper unipotent point \(u\in U\) the right-level coset \(uJ\) in the exponent-zero fibre. The unipotent representatives from the Iwasawa decomposition make this map surjective. Its fibre over \(uJ\) is the left translate \(u(U\cap J)\).

For the Haar comparison, \(A\) is finite-dimensional over \(\mathbb Q\) and \(S\) is a characteristic zero nonarchimedean local field. The geometric chart is over \(\overline{\mathbb Q}_p\). The compatible maps \(e\colon S\to\overline{\mathbb Q}_p\) and \(f\colon\mathrm{BaseField}(p)\to S\) are \(\mathbb Q\)-algebra maps with \(e\circ f=\mathrm{baseEmbedding}(p)\). The topology on \(S\otimes_{\mathbb Q}A\) is the \(S\)-module topology, \(U\) carries its induced Borel measurable structure, and every subset of the exponent-zero fibre is measurable.

The graded Cayley homeomorphism gives second countability of \(U\). If \(J\) is open, its nonempty coset fibres are pairwise disjoint and open, so there are countably many of them. Left invariance gives each fibre the Haar measure of \(U\cap J\). Equality on singletons then shows that the pushforward of `upperUnipotentHaar` is counting measure scaled by this common measure. If \(J\) is also compact, the intersection is compact because \(U\) is closed. It is open and contains the identity, so its Haar measure is positive and finite.

The pushforward is the discrete comparison for this chart. In *Representations of \(p\)-adic groups: a survey*, §4.1, Lemma 4.1 and §4.2 (B), formula (21), Cartier relates the unipotent constant term to a Haar orbital integral on \(G/A\), with \(A\) there denoting the split torus.
