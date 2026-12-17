# Generic stabilizers on lines in the Lie algebra of a Borel

`Langlands.Ngo.BorelLineStatement` gives a sufficient condition for the
density argument in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Lemma 2.4.3, p. 34. It formulates the generic containment needed for
specialization along a single affine linear family through a given point.

Let \(k\) be algebraically closed and \(G\) an affine group with split
pinning \(p\) satisfying `GoodCharacteristic k p.base`. For any Borel
subgroup \(j:B\to G\) and \(X\) in the Lie algebra of its image, there
is a vector \(Y\) in the same Lie algebra such that for all but finitely
many \(c\in k\),
\[
  \{g\in G(k)\mid \operatorname{Ad}(g)(X+cY)=X+cY\}
  \subseteq j(B(k)).
\]
The direction \(Y\) may be zero. The containment concerns rational
points, and the exceptional parameters may include \(0\).
