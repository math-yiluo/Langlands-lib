# Canonical embeddings and χ-data in arbitrary characteristic

T. Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. 148 (2026), `kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`,
§2 p. 1235 and §4.1 pp. 1252–1253, uses a local field of arbitrary
characteristic. The exponential expression mentioned on p. 1252 is
unnecessary for the definition by simple representatives and reduced words.
`SignedEmbeddingInputsStatement` states three laws in the matrix model,
removing only the `CharZero F` hypothesis of the corresponding statements.

Let $T\to G$ be a maximal torus in a connected reductive group, affine and
locally of finite type over $F$. Use a finite Galois splitting field $K$
for $T$ and a reduced split root pairing of the inclusion with a chosen
base. The signed set consists of the actual absolute roots, with cover datum
`CoverDatum.ofRoots`. Fix a topological group $W$ and a continuous surjection
$q:W\to\operatorname{Gal}(K/F)$. The dual group, its torus identification
$j$, root maps and section with matrix component $s(w)$ are supplied by
`IsPinnedRealization`. This includes the simple lift and braid laws and
stability of the torus identification up to Weyl action. The first two
assertions make sense over arbitrary fields with these inputs.

* `PinnedTitsProductAnyCharStatement` gives the
  [pinned product law](../PinnedTitsProduct.md). The Tits representatives and
  relative lifts $a(w)$ are unique, $a$ is locally constant with values in
  the dual group, and the factor of $a(w)s(w)$ is $j(t_p(q(u),q(v)))$
  at $(u,v)$ for the base gauge $p$. Here $t_p$ is Definition 3.3.2,
  p. 1242. This is the product used just before (4.1.1).
* `CanonicalEmbeddingAnyCharStatement` gives the
  [canonical embedding law](../CanonicalEmbedding.md) for every Tits
  system. There is a unique base gauge and a unique continuous injective
  homomorphism in the Weil pullback with the prescribed formula
  $(z,w)\mapsto(j(z)a(w)s(w),w)$. For each parameter of the cover the
  twist from the ordinary Weil form by its dual coordinate exists uniquely
  (compare Proposition 3.4.9, p. 1247). For pinnings explicitly related by
  `RelatedPinnings` the maps are conjugate after gauge transition. This
  formulation takes the relation between the pinnings as input and does
  not classify pinnings.
* `ChiDataComparisonAnyCharStatement` assumes a locally compact nontrivially
  normed base field, a normed splitting extension, torus structure on the
  source and `IsArtinFamily` on the root stabilizers. It asserts existence
  of a canonical embedding and [the comparison](../ChiDataComparison.md)
  for each such embedding. The twist by the cochain of Definition 3.4.5
  gives precisely the classical `IsChiEmbedding` matrices as choices vary,
  in both directions. The statement includes existence of representatives,
  uniqueness of the genuine character and the twist for fixed choices,
  identification of the parameter class for every normalized correspondence,
  and conjugacy when representatives change.

For a common choice the ratio $\zeta=\chi'/\chi$ multiplies the genuine
character by the ordinary character of ζ-data pulled back to the cover
(§3.2, pp. 1240–1241). It multiplies the ordinary embedding on the left by
$(j(z(w)),1)$ for the cocycle $z$ of Lemma 3.4.4. This comparison results
from composing Proposition 3.4.9 with (4.1.1) and using the product formulas
on pp. 1244–1246. Identification of the ordinary character with $z$ is
quantified over ordinary correspondences with the stated induction law.
The assertions here do not construct the local reciprocity or ordinary
correspondence inputs.
