# Compression bounds in split local coordinates

`HasRestrictedCompressions` joins two bounds on a unitary action restricted to a subgroup $N$ of $H$. It requires finite-dimensional compressed Hecke algebras at arbitrarily small subgroups. Under a specified condition on the place and given a nonzero vector fixed by the full level $L$, it also requires scalar compression at $N\cap L$.

`HasRestrictedCompressions.of_split` derives these bounds when $H$ is identified topologically with a locally split cover of a general linear group over a nonarchimedean local field. The ambient representation is nonzero, unitary, irreducible and continuous along $H$. The image of $H$ generates the ambient group with its centralizer. Likewise, the open subgroup $N$ generates $H$ with its centralizer, and the level has a commuting correction as in `HasLevelCorrection`.

The proof uses `exists_cover_occurrence` from `KPDiscreteFiniteComponentProof` to obtain an irreducible admissible smooth model with a nonzero intertwiner in split coordinates. Pulling it back to $H$ preserves admissibility, and the compact open levels given by `exists_isKPGoodLevel_subset` pull back to a neighborhood basis. Thus `HasModelMap.small_restrict` gives the first bound.

Irreducibility of the smooth model makes the intertwiner injective. The prescribed coefficient action on the ambient representation therefore holds on the model. Under the place condition the hypotheses give compactness and openness of $L$ and a bound of one on the dimension of the model's fixed vectors at the image of $L$. Transporting that space by `fixedVectors_comp_mulEquiv` gives the line bound for `HasModelMap.scalar_restrict`.
