# The reflected Tate twist keeps the local invariants

The module `Langlands.Correspondence.Laumon.LocalFourierReflectionTateInvarianceProof` proves
`LocalFourierReflectionTateInvarianceStatement` of the module
[`LocalFourierReflectionTateInvariance`](LocalFourierReflectionTateInvariance.md) as the theorem
`localFourierReflectionTateInvariance`. For a finite field \(k\), a prime \(\ell\) different from
its characteristic and an end `e`, Laumon's correction \(W\mapsto a^*W(1)\)
(`localFourierReflectionTateFunctor ℓ e`) on lisse sheaves on the punctured end is full and
faithful. It keeps the rank of the monodromy. After restriction along `completionRestriction k`
to the absolute Galois group of `LaurentSeries k`, it keeps the dimension of every slope summand.

## Origin

Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil*, Publ. Math. IHÉS 65 (1987), defines the slope decomposition and the Swan conductor in
(2.1.2.4)–(2.1.2.5), p. 152. The correction \(a^*(-)(1)\) appears in the quasi-inverse of
(2.4.3)(i) c), p. 163, and in the composition isomorphism (2.5.6), p. 169. The invariance is
derived here from two standard facts. Transport of structure along the automorphism
\(t\mapsto -t\) preserves the valuation, hence the ramification filtration. A twist by a
character trivial on wild inertia keeps every slope summand. The proof below follows this route
for the Library's definitions. The stalk of \(a^*W(1)\) is identified with that of \(W\),
naturally in \(W\), and the identification turns the action of the Galois group into a twisted,
conjugated action.

## Declarations

All in the namespace `Langlands.Henniart.Laumon`.

General facts, for a field \(K\) with separable closure \(\Omega\):

- `fieldMonodromyRepresentation_representation_apply`: the monodromy representation
  `fieldMonodromyRepresentation ℓ K Ω G` acts by `fieldMonodromy ℓ K Ω G`.
- `tensorLineStalkEquiv ℓ G H b`: for a lisse sheaf \(H\) with a linear isomorphism
  \(b\) from its stalk to \(\overline{\mathbf Q}_\ell\), the identification of the stalk of
  \(G\otimes H\) (`fieldLisseTensor`) with the stalk of \(G\). It is the inverse of the
  comparison `fieldTensorStalkMap` (module `FieldMonodromyLadic`) followed by
  \(x\otimes v\mapsto b(v)\,x\). Its lemmas: `tensorLineStalkEquiv_fieldTensorStalkMap`,
  `tensorLineStalkEquiv_fieldMonodromy` (if \(H\) has scalar monodromy \(\chi\), then \(g\)
  acts on the stalk of \(G\otimes H\) as \(\chi(g)\) times its action on the stalk of \(G\)),
  `lisseStalkMap_tensorLeft_fieldTensorStalkMap` (for \(a\colon G\to G'\), the stalk map
  of \(a\otimes\mathrm{id}_H\colon G\otimes H\to G'\otimes H\) corresponds under
  `fieldTensorStalkMap` to the tensor product of the stalk map of \(a\) with the identity
  of the stalk of \(H\)) and `tensorLineStalkEquiv_naturality` (naturality in \(G\)).
- `restrictTwistEquivOfLinearEquiv`: a linear equivalence \(\Theta\colon A\simeq B\) of finite
  representations with \(\Theta(A(\varphi h)x)=\chi(h)\,B(\psi_1(\psi_2 h))(\Theta x)\) is an
  equivalence of the restriction of \(A\) along \(\varphi\) with the twist by \(\chi\) of the
  restriction of \(B\) along \(\psi_1\) and then \(\psi_2\).
- `conj_intertwining_of_smul`: if linear equivalences \(\Theta,\Theta'\) turn \(\rho,\rho'\)
  into \(c\,\psi,c\,\psi'\) for one nonzero scalar \(c\), then \(\Theta'\circ F\circ\Theta^{-1}\)
  turns \(\psi\) into \(\psi'\) for every \(F\) turning \(\rho\) into \(\rho'\).

On the punctured end, with end field \(K=\) `endField k`, its separable closure
`endGenericClosure k` and \(X=\) `LaurentSeries k`:

- `endReflectionConj k` is conjugation \(\sigma\mapsto\rho\sigma\rho^{-1}\) of
  \(\operatorname{Gal}(\text{endGenericClosure }k/K)\) by the reflection
  \(\rho=\) `endClosureReflection k` of the separable closure (module
  [`LaurentSeriesReflection`](LaurentSeriesReflection.md)). `laurentReflectionConj k` is
  conjugation by the reflection `laurentClosureReflection k` of the separable closure of \(X\).
- `endReflectionConj_symm_completionRestriction`: restriction `completionRestriction k`
  intertwines the inverses of the two conjugations.
- `endReflectionPullback k ℓ e W`: the comparison of the stalks of \(W\) and of \(a^*W\),
  where \(a=\) `puncturedEndReflection k e`. It is `fieldMonodromyPullback` (module
  [`FieldMonodromyPullback`](FieldMonodromyPullback.md)) for the reflection `endFieldReflection k`
  and its extension \(\rho\). `endReflectionPullback_monodromy`: it turns the action of
  \(\rho^{-1}g\rho\) on the stalk of \(W\) into the action of \(g\) on the stalk of \(a^*W\).
  `endReflectionPullback_naturality`: it is natural in \(W\).
- `endTateLineTrivialization`: a linear isomorphism of the stalk of the Tate line
  `localFourierEndTateLine ℓ e` with \(\overline{\mathbf Q}_\ell\). The stalk is a line by
  `localFourierEndTateLine_rank` (module [`EndTateLineMonodromy`](EndTateLineMonodromy.md)).
- `endTateStalkEquiv`: the identification of the stalk of \(a^*W(1)=a^*W\otimes
  \overline{\mathbf Q}_\ell(1)\) with that of \(a^*W\), with lemmas
  `endTateStalkEquiv_monodromy` and `endTateStalkEquiv_naturality`.
- `reflectionTateStalkEquiv k ℓ e W`: `endTateStalkEquiv` followed by the inverse of
  `endReflectionPullback`, a linear isomorphism of the stalk of \(a^*W(1)\) with the stalk of
  \(W\).
- `reflectionTateStalkEquiv_monodromy` (twisted equivariance): if \(\chi\) is the character of
  the Tate line, then \(g\) acts on the stalk of \(a^*W(1)\) as \(\chi(g)\) times the action of
  \(\rho^{-1}g\rho\) on the stalk of \(W\). `reflectionTateStalkEquiv_monodromy_conj` is the case
  \(g=\rho\sigma\rho^{-1}\). `reflectionTateStalkEquiv_naturality`: the identification is natural
  in \(W\).
- `localFourierReflectionTate_rank`: the monodromies of \(a^*W(1)\) and \(W\) have the same
  rank.
- `localFourierReflectionTateFunctor_faithful` and `localFourierReflectionTateFunctor_full`.
- `laurentReflectionConj_apply_closure`: \(\hat\rho\,\sigma=(\hat\rho\sigma\hat\rho^{-1})\,\hat\rho\)
  on the separable closure of \(X\), where \(\hat\rho\) is `laurentClosureReflection k`.
- `reflectionTateStalkEquiv_conj_intertwining`: for a morphism
  \(f\colon a^*W(1)\to a^*W'(1)\), the map \(\Theta_{W'}\circ f\circ\Theta_W^{-1}\) of stalks
  commutes with the monodromies of \(W\) and \(W'\).
- `reflectionTateStalkEquiv_completionRestriction` and `reflectionTateRestrictEquiv`: after
  restriction along `completionRestriction k`, the monodromy of \(a^*W(1)\) is equivalent to the
  twist by \(\chi\circ\) `completionRestriction k` of the restricted monodromy of \(W\), further
  restricted along the inverse of `laurentReflectionConj k`.
- `slopeSummand_restrict_laurentReflectionConj`: slope summands of a representation of the
  Galois group of \(X\) do not change under restriction along the inverse of
  `laurentReflectionConj k`.
- `finrank_slopeSummand_of_equiv_twist_reflection`: a representation equivalent to the twist,
  by a character trivial on wild inertia, of the restriction of \(B\) along that inverse has the
  slope summands of \(B\), up to dimension.
- `localFourierReflectionTate_finrank_slopeSummand`: the slopes part of the statement.
- `localFourierReflectionTateInvariance`: the statement.

## Proofs

`fieldMonodromyRepresentation_representation_apply` holds by unfolding the definition.

`tensorLineStalkEquiv_fieldMonodromy` and `tensorLineStalkEquiv_naturality` write an element of
the stalk of \(G\otimes H\) as the image of a tensor under the bijection `fieldTensorStalkMap`
(`fieldTensorStalkMap_bijective`). They use the compatibility of that map with monodromy
(`fieldTensorStalkMap_fieldMonodromy`) and its naturality (`fieldTensorStalkMap_naturality`,
with the identity on \(H\)), then induct on the tensor.
`restrictTwistEquivOfLinearEquiv` is the linear equivalence itself with the given
equivariance. `conj_intertwining_of_smul` writes \(y=\Theta x\) and uses
\(\psi(\Theta x)=c^{-1}\,\Theta(\rho x)\).

The twisted equivariance `reflectionTateStalkEquiv_monodromy` combines
`endTateStalkEquiv_monodromy`, which is `tensorLineStalkEquiv_fieldMonodromy` for the Tate line
with its character, and `endReflectionPullback_monodromy`. The latter is
`fieldMonodromyPullback_commutes`. Its hypothesis \(\rho\circ(\rho^{-1}g\rho)=g\circ\rho\) on
the separable closure is computed with `semilinearAutCongr_apply`. Naturality
`reflectionTateStalkEquiv_naturality` combines `endTateStalkEquiv_naturality` and
`endReflectionPullback_naturality` (`fieldMonodromyPullback_naturality`).

The rank of the monodromy representation is the dimension of the stalk, so
`localFourierReflectionTate_rank` is `LinearEquiv.finrank_eq` for `reflectionTateStalkEquiv`.

Faithfulness: if two morphisms \(g,h\colon W\to W'\) have the same image, their stalk maps agree
after conjugation by the identifications, by naturality, so the morphisms agree by
`fieldLisseHom_ext` (module `FieldLisseMorphisms`).

Fullness: for \(f\colon a^*W(1)\to a^*W'(1)\), the linear map
\(\Theta_{W'}\circ f\circ\Theta_W^{-1}\) commutes with the monodromies of \(W\) and \(W'\).
Its proof is `conj_intertwining_of_smul` with \(c=\chi(\rho\sigma\rho^{-1})\neq0\) applied to
`lisseStalkMap_fieldMonodromy` and `reflectionTateStalkEquiv_monodromy_conj`, the character
\(\chi\) coming from `exists_localFourierEndTateLine_character`. By `exists_fieldLisseHom`
(module `FieldLisseMorphisms`) this map is the stalk map of a morphism \(g\colon W\to W'\), and
`fieldLisseHom_ext` with naturality shows that \(g\) maps to \(f\).

Slopes: `reflectionTateStalkEquiv_completionRestriction` is the twisted equivariance at
`completionRestriction k σ`, rewritten by `endReflectionConj_symm_completionRestriction`; it
gives `reflectionTateRestrictEquiv` through `restrictTwistEquivOfLinearEquiv`. The dimension of
each slope summand is then compared in three steps.

1. `finrank_slopeSummand_of_equiv` (module `SlopeLineTwist`) passes along the equivalence.
2. `slopeSummand_twist` (module `SlopeInvariance`) removes the twist. The character
   \(\chi\circ\) `completionRestriction k` is trivial on wild inertia by
   `exists_localFourierEndTateLine_character`.
3. `slopeSummand_restrict_laurentReflectionConj` removes the restriction along the conjugation.
   It combines `slopeSummand_comp_semilinear` (module `SlopeInvariance`) for the
   valuation-preserving reflection `laurentReflection k` (`laurentReflection_vle_iff`) and its
   extension `laurentClosureReflection k` with `slopeSummand_comp_mulEquiv` (module
   `CompletionSwanTransport`) for the inverse conjugation.

The final theorem collects fullness, faithfulness, rank and slopes.
