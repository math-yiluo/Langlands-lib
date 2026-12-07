# Cohomology of the geometric generic fibre as morphisms

Let \(k\) be a field, let \(\Lambda\) be a commutative condensed coefficient ring, and let
\(\eta\) be the generic point of the origin trait (`puncturedEnd k FourierEnd.zero`), with
geometric generic fibre \(\bar\eta\) (`traitNearbyGeneric` of the identity chart), the morphism
\(p:\bar\eta\to\eta\) (`traitGeometricGenericPoint`) and the structure morphism
\(\pi:\bar\eta\to\operatorname{Spec}\mathbb Z\). For a scheme \(Y\) and a complex \(Q\) on \(Y\),
`schemeSectionsHomEquiv Λ n Q` of `SchemeSectionsHom` is the additive bijection between degree
\(n\) of the derived coefficient sections \(R\Gamma(Y,Q)\) and the morphisms
\(L\pi_Y^{*}(\Lambda[-n])\to Q\) (`schemeSectionsUnit Λ Y n ⟶ Q`). This module computes the
scalar action, the maps induced by morphisms of complexes and the Galois action of
`TraitGenericFibreNaturality` on degree \(n\) of \(R\Gamma(\bar\eta,Lp^{*}D)\) in terms of
these morphisms.

## Results

- `homEquiv_symm_homEquiv_comp_homEquiv`, `homEquiv_symm_homEquiv_comp_map`: two identities
  for an adjunction \(F\dashv G\). The second says that for \(v:F W\to Q\) and \(m:Q\to Q'\),
  the composite of the adjoint of \(v\) with \(G(m)\) is adjoint to \(v\circ m\) (composition
  written in diagrammatic order, as in Lean). The first is the analogous statement for the
  morphism adjoint to \(c\circ F_\tau(\varepsilon)\circ t\), where \(F_\tau\) is an endofunctor,
  \(c:F\to F\circ F_\tau\) a transformation and \(\varepsilon\) the counit: composing it with the
  adjoint of \(v\) gives the morphism adjoint to \(c\circ F_\tau(v)\circ t\).
- `schemeSectionsHomEquiv_smul`: under `schemeSectionsHomEquiv`, multiplication by
  \(a\in\Gamma(\Lambda)\) on degree \(n\) of \(R\Gamma(Y,Q)\) is precomposition with
  \(L\pi_Y^{*}\) of the multiplication by \(a\) on \(\Lambda[-n]\).
  `schemeSectionsHomEquiv_symm_precomp` is the same statement for the inverse bijection.
- `schemeSectionsHomEquiv_traitGenericFibreAction D n σ y`: for \(\sigma\) in the Galois group of
  the separable closure `endGenericClosure k` of `endField k`, the action
  `traitGenericFibreAction Λ D σ` on degree \(n\) corresponds to transport
  (`schemeSectionsTransport` of `SchemeSectionsTransport`) along the automorphism
  \(\gamma_\sigma\) of \(\bar\eta\) (`traitNearbyGenericGalois`), which satisfies
  \(p\circ\gamma_\sigma=p\).
- `schemeSectionsHomEquiv_traitGenericFibreFunctor_map e n y`: for a morphism \(e:D\to D'\)
  of complexes on \(\eta\), the map that `traitGenericFibreFunctor` induces on degree \(n\)
  corresponds to postcomposition with \(Lp^{*}(e)\).

## Proofs

By `schemeSectionsHomEquiv_specZSectionsAddEquiv`, `schemeSectionsHomEquiv` composed with the
bijection `specZSectionsAddEquiv` on \(\operatorname{Spec}\mathbb Z\) is given by the
adjunction of the shift equivalence and the adjunction \(L\pi_Y^{*}\dashv R\pi_{Y*}\). The scalar
formula follows from `rightDerivedCoyonedaSectionsAddEquiv_smul` on
\(\operatorname{Spec}\mathbb Z\) and the naturality of these two adjunctions in the source.

For the Galois action, the private lemma `traitGenericFibreAction_eq'` restates the definition of
`traitGenericFibreAction` as derived sections of the endomorphism of \(R\pi_*Lp^{*}D\) adjoint to
\[
  L\pi^{*}R\pi_{*}Lp^{*}D \cong L\gamma_\sigma^{*}L\pi^{*}R\pi_{*}Lp^{*}D
  \longrightarrow L\gamma_\sigma^{*}Lp^{*}D \cong Lp^{*}D .
\]
Together with `schemeSectionsHomEquiv_map` this reduces the claim to
`homEquiv_symm_homEquiv_comp_homEquiv` for \(L\pi^{*}\dashv R\pi_{*}\) and the endofunctor
\(L\gamma_\sigma^{*}\), applied with `apply_syntactic_congr` (module
`Langlands.Tactic.ApplySyntactic`) so that the kernel compares only the subterms in which the
lemma's conclusion and the goal differ. The restatement is closed with `apply_unchecked` (module
`Langlands.Tactic.ApplyUnchecked`), which builds the term without elaborator checks; the kernel
checks it. The map formula is `schemeSectionsHomEquiv_map` followed by
`homEquiv_symm_homEquiv_comp_map`.

The module chooses instances for sheafification, Grothendieck abelian structure, derived
categories, monoidal structures on sheaves and the ring structure of `condensedRingObj` by local
instance attributes, as `TraitGenericFibreShift` does, so that the terms elaborated in the file
carry the same instance terms as the types of the pro-étale derived functors.
