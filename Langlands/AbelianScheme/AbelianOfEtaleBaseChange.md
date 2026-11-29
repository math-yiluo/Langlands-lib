# Abelian schemes detected after a surjective étale base change

Let `p : U ⟶ B` be étale and surjective, `A` an abelian scheme over `U`, `G` a group scheme
over `B` and `e : p^*G ≅ A.toGrp` an isomorphism of group schemes over `U`. This module
shows that `G` is then an abelian scheme: commutativity, smoothness, properness and
geometric connectedness of the structure map all descend along `p`. It is internal
derived content, assembled from published descent results.

- `isCommMonObj_of_grpIso`: commutativity of a group scheme transfers along an
  isomorphism of group schemes. The multiplications are intertwined by the underlying
  isomorphism (it is a monoid homomorphism), which is natural for the braiding.
- `baseChange_hom_eq`: the structure map `pullback.snd G.X.hom p` of `p^*G` is the
  underlying isomorphism of `e` followed by the structure map of `A`.
- `isCommMonObj_of_etale_baseChange`: `G` is commutative, by the previous item and the
  published `GroupScheme.isCommMonObj_of_baseChange_of_etale`.
- `smooth_of_etale_baseChange`: `G.X.hom` is smooth, by the published
  `GroupScheme.smooth_of_baseChange_of_etale`.
- `isProper_of_etale_baseChange`: `G.X.hom` is proper. Properness satisfies fpqc descent
  and is Zariski local on the target, so it descends along surjective étale maps (the
  published `SchemeFlatPropertyDescent.descendsAlong_etale_surjective`).
- `geometricallyConnected_of_etale_baseChange`: `G.X.hom` is geometrically connected, by
  the published `geometricallyConnected_of_surjective_baseChange`; geometric
  connectedness of `pullback.snd G.X.hom p` follows from that of `A.X.hom`, since the two
  differ by an isomorphism.

`ofEtaleBaseChange p G e` is the abelian scheme over `B` with group scheme `G`
(`ofEtaleBaseChange_toGrp`), and `ofEtaleBaseChangeIso p G e` is the isomorphism of
abelian schemes `(baseChange p).obj (ofEtaleBaseChange p G e) ≅ A` given by `e`
(through `ofGrpIso`); `groupHom_ofEtaleBaseChangeIso_hom` records that its underlying
group homomorphism is `e.hom`.
