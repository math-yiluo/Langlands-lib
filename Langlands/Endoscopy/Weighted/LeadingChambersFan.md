# The common arrangement from an embedding of apartments

This module builds a `LeadingFan` (the common Euclidean data of `Langlands.Endoscopy.Weighted.Facet.LeadingChambersStatement`) from an isometric embedding of the fixed apartment of the centralizer into the fixed apartment of the ambient group. The embedding must be the identity on the flat of `S`. It also proves the linear algebra behind the derived fields. The setting is Waldspurger, *Endoscopie et changement de caractéristique, intégrales orbitales pondérées*, §6.8: $H$ is the leading centralizer, $M' = M \cap H$, and $b = \mathfrak a_M$ lies in $a = \mathfrak a_{M'}$, both inside the ambient apartment. The construction is derived from the definition of `LeadingFan` and adds no hypotheses beyond the arguments listed below.

## Root sets and Levi spaces under isometries

All results in this section are in `Langlands.GMFamily`, for a linear isometry $f : E \to E'$ into a finite-dimensional space.

- `IsRootSet.map_isometry`: the image of a root set is a root set. This holds because $f$ preserves inner products and is injective.
- `leviSpaceOf_map_isometry`: the Levi space of the image root set at $f(h_0)$ is $f(\mathrm{leviSpaceOf}\,R\,h_0) \oplus (\operatorname{range} f)^\perp$. Every vector of $E'$ is $f(y) + z$ with $z \perp \operatorname{range} f$. Each image root kills $z$, and it pairs with $f(y)$ as the original root pairs with $y$. Uniqueness of the decomposition gives the reverse inclusion.
- `IsLeviSpace.map_isometry`: so the image of a Levi space, padded by the orthogonal complement of the range, is a Levi space of the image root set. This is the shape of the field `aH` of `LeadingFan`.
- `centralSpace_leviRoots_le`: if $b$ is a Levi space of a root set $R$ and $q \in b$, the common kernel of the roots of $R$ vanishing at $q$ lies in $b$. The roots cutting out $b$ vanish on $b$, hence at $q$.
- `centralSpace_leviRoots_le_of_agree`: suppose every root of $R'$ either vanishes on $b$ or agrees on $b$ with some root of $R$. Then for $q \in b$ the common kernel of the roots of $R$ vanishing at $q$ lies in the common kernel of the roots of $R'$ vanishing at $q$. Take $x$ in the first kernel, so $x \in b$ by the previous item. A root $\beta$ of $R'$ vanishing at $q$ either vanishes on $b$, or agrees on $b$ with a root $\alpha$ of $R$. In the second case $\alpha$ vanishes at $q$, hence at $x$, and so does $\beta$.

## Embeddings fixing the flat of `S`

`FixesFlat t S u e emb` is the condition in the field `LeadingFan.fixes`: every vector of the flat of `S` in `t` is a vector of the flat of `S ∩ T` in `u`, and `emb` sends it to itself. Under this condition:

- `FixesFlat.inside_le`: `t.inside e S` lies in the image of `u.inside e (S ∩ T)`, that is $b \subseteq a$.
- `FixesFlat.inner_rootVector`: on `t.inside e S`, the image of the root vector `u.rootVector e j` and the root vector `t.rootVector e j` agree. Both pair with a vector of that flat by evaluating the absolute root `j` on it (`Transport.inner_rootVector`), and `emb` preserves inner products.
- `FixesFlat.centralSpace_le`: if `T ⊆ R`, then at each point $q$ of $b$ the centre of the face Levi of the root vectors of `t` lies in the centre of the face Levi of the embedded root vectors of `u`. This is `centralSpace_leviRoots_le_of_agree`, applied to the previous item. A root vector `t.rootVector e j` with `j ∈ T` either vanishes or belongs to `t.rootVectors e R`.

## The constructor

`LeadingFan.ofEmbedding` takes the embedding with `FixesFlat` and the inclusions `T ⊆ R` and `S ⊆ R`. It also takes the root-set property of `t.rootVectors e R` and of `u.rootVectors e T`, the labels `R₀ ⊆ t.rootVectors e R`, and a point `q Q` of $b$ with positive roots `Q` for each face `Q`. Finally it takes the refinement indices `Tl`, `ql` with the inclusions of `LeadingFan.sub`. It sets

- `r = t.rootVectors e R`, `b = t.inside e S`, `RH` the image of `u.rootVectors e T`, `a` the image of `u.inside e (S ∩ T)`, and `aH = a ⊔ (range emb)ᗮ`, so that the defining equations hold by definition;
- `Tg Q` and `pg Q` to the roots of `R` vanishing, respectively nonnegative, at `q Q`.

The remaining fields are proved:

- `hb` and `ha` come from `Transport.isLeviSpace_inside` and `IsLeviSpace.map_isometry`;
- `hR` comes from `IsRootSet.map_isometry`;
- `hba` comes from `FixesFlat.inside_le`;
- `hz` comes from `FixesFlat.centralSpace_le`;
- `ξ Q` is a transverse offset for the face Levi roots of `RH` at `q Q`, chosen by `WeightProjection.exists_transverseOffset`.
