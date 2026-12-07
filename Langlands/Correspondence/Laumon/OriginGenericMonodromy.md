# The geometric generic fibre of the origin trait and the monodromy of a lisse sheaf

Let \(k\) be a field and \(\ell\) a prime, and let \(\Lambda\) be the condensed coefficient ring
of \(\bar{\mathbb Q}_\ell\) (`Profinite.padicAlgClRingObj ℓ`). Let \(\eta=\operatorname{Spec}K\)
be the generic point of the origin trait (`puncturedEnd k FourierEnd.zero`, with \(K\) =
`endField k`), \(\Omega\) its separable closure `endGenericClosure k`, and \(\bar\eta\) the
geometric generic fibre of the identity chart (`traitNearbyGeneric`), with
\(p:\bar\eta\to\eta\) (`traitGeometricGenericPoint k`). The functor `traitGenericFibreFunctor`
takes a complex \(C\) on \(\eta\) to \(R\Gamma(\bar\eta,Lp^{*}C)\), and
`traitGenericFibreAction Λ C σ` is the action of \(\sigma\in\operatorname{Gal}(\Omega/K)\) on it.

Fix a complex \(C\) on \(\eta\), an object \(G\) of `LocalFourierEndLisse k ℓ .zero` (a lisse
sheaf on \(\eta\)), an integer \(n\) and an identification \(\varphi:H^{n}(C)\cong G\) of
condensed models. The module identifies the stalk of \(G\) at the geometric point, with its
monodromy representation `fieldMonodromyRepresentation ℓ K Ω G`, with degree \(n\) of
\(R\Gamma(\bar\eta,Lp^{*}C)\), compatibly with the Galois actions and naturally in \((C,G)\).

## Definitions

- `OriginGenericSections ℓ C n`: the morphisms \(L\pi^{*}(\Lambda[-n])\to Lp^{*}C\) on
  \(\bar\eta\), where \(\pi:\bar\eta\to\operatorname{Spec}\mathbb Z\).
- `originGenericSmul ℓ C n c`: precomposition with \(L\pi^{*}\) of the multiplication by
  \(c\in\bar{\mathbb Q}_\ell\) on \(\Lambda[-n]\).
- `originGenericAction ℓ C n σ`: transport (`schemeSectionsTransport`) along the automorphism
  \(\gamma_\sigma\) of \(\bar\eta\) induced by \(\sigma\) (`traitNearbyGenericGalois`).
- `originGenericCohomologyHom ℓ C n`: the inverse of `schemeSectionsHomEquiv`, from
  `OriginGenericSections` to degree \(n\) of \(R\Gamma(\bar\eta,Lp^{*}C)\).
- `originGenericMonodromyHom ℓ C G n φ`: transport to \(\operatorname{Spec}\Omega\) along the
  inverse of the isomorphism \(d_0:\bar\eta\cong\operatorname{Spec}\Omega\)
  (`finiteFourierTargetGenericFibreIso k`), followed by `fieldSectionsMonodromyHom`, from
  `OriginGenericSections` to the stalk of \(G\). The transport uses
  `finiteFourierTargetGenericFibreIso_inv_comp_geometricGenericPoint`:
  \(d_0^{-1}\circ p=q\) for \(q:\operatorname{Spec}\Omega\to\operatorname{Spec}K\)
  (`specFieldMap`), in diagrammatic order.
- `originGenericMonodromyEquiv ℓ C G n φ`: the \(\bar{\mathbb Q}_\ell\)-linear isomorphism from
  the stalk of \(G\) to degree \(n\) of \(R\Gamma(\bar\eta,Lp^{*}C)\) (viewed as a
  \(\bar{\mathbb Q}_\ell\)-vector space by `localFourierStalkScalars`), equal to
  `originGenericCohomologyHom` composed with the inverse of `originGenericMonodromyHom`. It is
  built by `linearEquivOfBijectivePair` of `InfiniteFourierTargetMonodromy`.

## Results

- `isLocalFourierStalkIdentification_originGenericMonodromyEquiv`: the isomorphism carries the
  monodromy action of \(\sigma\) on the stalk of \(G\) to the map that
  `traitGenericFibreAction Λ C σ` induces on degree \(n\)
  (`IsLocalFourierStalkIdentification`).
- `originGenericMonodromyEquiv_naturality c f n φ φ' hc v`: for morphisms \(c:C\to C'\) and
  \(f:G\to G'\) with \(\varphi\circ f=H^{n}(c)\circ\varphi'\) (`hc`), the isomorphism for
  \((C',G',\varphi')\) applied to the stalk map `lisseStalkMap ℓ K Ω f v` equals the map that
  `traitGenericFibreFunctor` induces from \(c\) on degree \(n\), applied to the image of \(v\)
  under the isomorphism for \((C,G,\varphi)\).
- Naturality uses the abstract lemma `linearEquivOfBijectivePair_natural` of the module
  `Langlands.Correspondence.Laumon.FiniteTargetOriginGenericSections`. Given two pairs of parametrizations
  \((\Psi,\Phi)\) and \((\Psi',\Phi')\) as in `linearEquivOfBijectivePair`, and maps
  \(A:H\to H'\), \(\rho:V\to V'\), \(\alpha:N\to N'\) with \(\Psi'\circ A=\rho\circ\Psi\) and
  \(\Phi'\circ A=\alpha\circ\Phi\) (as functions), the linear equivalences intertwine \(\rho\) and
  \(\alpha\).

Both parametrizations of `OriginGenericSections` are bijective, additive and carry
`originGenericSmul` to scalar multiplication (`bijective_originGenericCohomologyHom`,
`originGenericMonodromyHom_add`, `originGenericCohomologyHom_smul`, and the companion lemmas).
Both carry `originGenericAction` to the respective Galois actions
(`originGenericCohomologyHom_action`, `originGenericMonodromyHom_action`), and both carry
postcomposition with \(Lp^{*}(c)\) to the maps induced by \(c\) and \(f\)
(`originGenericCohomologyHom_comp_map`, `originGenericMonodromyHom_comp_map`).

## Proofs

The construction follows the one used for the target at infinity in
`InfiniteFourierTargetMonodromy`.

- Cohomology side: the scalar formula is `schemeSectionsHomEquiv_symm_precomp`; the action and
  map formulas are `schemeSectionsHomEquiv_traitGenericFibreAction` and
  `schemeSectionsHomEquiv_traitGenericFibreFunctor_map` of `TraitGenericFibreSections`,
  read through the inverse bijection.
- Monodromy side: bijectivity combines `bijective_schemeSectionsTransport_of_isIso` with
  `bijective_fieldSectionsMonodromyHom`; additivity and scalars combine
  `schemeSectionsTransport_add` and `schemeSectionsTransport_precomp` with
  `fieldSectionsMonodromyHom_add` and `fieldSectionsMonodromyHom_smul`. For the action,
  `finiteFourierTargetGenericFibreIso_inv_galois` (\(d_0^{-1}\circ\gamma_\sigma =
  \operatorname{Spec}(\sigma)\circ d_0^{-1}\)) and `schemeSectionsTransport_comm` move the
  transport along \(\gamma_\sigma\) to a transport along \(\operatorname{Spec}(\sigma)\), and
  `fieldSectionsMonodromyHom_fieldMonodromy` identifies the latter with the monodromy action.
  Naturality combines `schemeSectionsTransport_comp_map` with
  `fieldSectionsMonodromyHom_comp_map`, both of `FieldSectionsMonodromyNatural`.
- Equivariance is `linearEquivOfBijectivePair_intertwine`, and naturality is
  `linearEquivOfBijectivePair_natural`.

The module uses the local instance attributes of `TraitGenericFibreShift`, so that its terms carry
the same instance terms as the types of the pro-étale derived functors.
