# A direct image is lisse where its boundary stalk has full rank

Module `Langlands.Correspondence.Laumon.BoundaryLisseOpen`, namespace
`Langlands.Henniart.Laumon`. It combines the extension statement of
`Langlands.Correspondence.Laumon.BoundaryLisseExtension` with the restriction results of
`Langlands.Correspondence.Laumon.DirectImageOpenRestriction`.

- `exists_isLisse_upperStar_directImage_of_finrank_eq`: let `C` be a smooth, geometrically
  connected, integral curve over a finite field `K`, `ℓ` a prime invertible in `K`,
  `j : U ⟶ C` a nonempty quasi-compact open and `F` a lisse Weil sheaf on `U`. Let `x` be a
  closed point of `C` outside `U` and `y` a closed point of `U` with
  `dim (j_* F)_x = dim F_y`. Then there are a scheme `W` over `K` and an open immersion
  `ι : W ⟶ C` over `K` whose image contains `x` and consists of `x` and points of `U`, such that
  `ι^* j_* F` is lisse.

  Proof. By `finrank_stalk_directImage_le_of_isLisse` there are a lisse Weil sheaf `G` on the open
  `U ∪ {x}` (`boundaryOpen j x`) and an isomorphism `(toBoundaryOpen j x)^* G ≅ F`. The open
  immersion `j` factors as `toBoundaryOpen j x` followed by the inclusion of `U ∪ {x}` in `C`; the
  first factor is quasi-compact, since `U` is quasi-compact over `K`, and has dense image, since
  `U ∪ {x}` is irreducible as a nonempty open of the irreducible `C`; and `U ∪ {x}` is smooth of
  relative dimension one over `K`. So `exists_isLisse_upperStar_directImage_of_factorization`
  applies with `ι` the inclusion of `U ∪ {x}`, whose points lie in `U` or equal `x`
  (`mem_boundaryOpen_iff`).
