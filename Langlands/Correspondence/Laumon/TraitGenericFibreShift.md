# Naturality and shift of the geometric generic fibre action

Let \(k\) be a field, let \(\Lambda\) be a commutative condensed coefficient ring, and let
\(\eta\) be the generic point of the origin trait (`puncturedEnd k FourierEnd.zero`), with
geometric generic point \(p:\bar\eta\to\eta\) (`traitGeometricGenericPoint`). The functor
`traitGenericFibreFunctor` of `TraitGenericFibreNaturality` takes a complex \(D\) on \(\eta\) to
\(R\Gamma(\bar\eta,D)\): derived pullback along \(p\), derived pushforward to
\(\operatorname{Spec}\mathbb Z\), and derived coefficient sections. For \(\sigma\) in the Galois
group of the separable closure `endGenericClosure k` of the fraction field `endField k` of the
trait, `traitGenericFibreAction Λ D σ` is the action of \(\sigma\) on this complex. Let
\(\gamma_\sigma\) be the automorphism of the geometric generic fibre induced by \(\sigma\)
(`traitNearbyGenericGalois`) and \(\pi:\bar\eta\to\operatorname{Spec}\mathbb Z\) the structure
morphism, so that \(\pi\circ\gamma_\sigma=\pi\) and \(p\circ\gamma_\sigma=p\). The action is the
image under derived sections of the endomorphism of \(R\pi_*Lp^*D\) adjoint, for
\(L\pi^{*}\dashv R\pi_{*}\), to the composite
\[
  L\pi^{*}R\pi_{*}Lp^{*}D \cong L\gamma_\sigma^{*}L\pi^{*}R\pi_{*}Lp^{*}D
  \longrightarrow L\gamma_\sigma^{*}Lp^{*}D \cong Lp^{*}D
\]
of the identification from \(\pi\circ\gamma_\sigma=\pi\), the pullback of the counit, and the
identification from \(p\circ\gamma_\sigma=p\).

## Results

- `traitGenericFibreAction_naturality`: for a morphism \(e:D\to D'\), the action of \(\sigma\)
  commutes with \(R\Gamma(\bar\eta,e)\), that is
  \(\sigma_D\circ R\Gamma(\bar\eta,e)\) and \(R\Gamma(\bar\eta,e)\circ\sigma_{D'}\) agree
  (composition written in diagrammatic order, as in Lean).
- `traitGenericFibreShiftIso a`: the natural isomorphism
  \(R\Gamma(\bar\eta,D[a])\cong R\Gamma(\bar\eta,D)[a]\). It is the shift-commutation
  isomorphism `Functor.commShiftIso` of the composite of the three functors above, built from the
  shift compatibilities of derived pullback, derived pushforward and derived sections.
- `traitGenericFibreShiftIso_hom_comm`: this isomorphism intertwines the action of \(\sigma\) on
  \(R\Gamma(\bar\eta,D[a])\) with the shift by \(a\) of its action on \(R\Gamma(\bar\eta,D)\).
- `traitGenericFibreCohomologyShiftIso a n n' hn`: for \(a+n=n'\), the natural isomorphism
  \(H^{n}(\bar\eta,D[a])\cong H^{n'}(\bar\eta,D)\), composed of the cohomology of
  `traitGenericFibreShiftIso a` and the identification `Functor.shiftIso` of degree \(n\) of a
  shifted complex.
- `traitGenericFibreCohomologyShiftIso_hom_comm`: this identification is equivariant for the
  actions of \(\sigma\) on both sides.

These are the standard compatibilities of the Galois action on the cohomology of a geometric
generic fibre with morphisms and shifts. They allow the Galois action on a complex to be compared
with the action on a shift of it, as for the shifted specialization cone in Laumon (1987),
(2.3.2).

## Proofs

Both compatibilities are reduced to abstract statements about an adjunction
\(G\dashv R\) with an endofunctor \(E\) and a transformation \(c:G\to G\circ E\).

- Naturality follows from `adjointSemilinearEndo_naturality` of `PointStalkActionTransfer`,
  applied to \(L\pi^{*}\dashv R\pi_{*}\), the endofunctor \(L\gamma_\sigma^{*}\) and the
  identification of \(L\pi^{*}\) with \(L\gamma_\sigma^{*}L\pi^{*}\). Its hypothesis is the naturality
  of the identification \(L\gamma_\sigma^{*}Lp^{*}\cong Lp^{*}\) (`genericTransport_naturality`).
- For the shift, the private lemma `adjointSemilinearEndo_shift_comp` extends
  `adjointSemilinearEndo_shift_of_comp` of `PointStalkActionTransfer` by a functor \(Q\) before
  the adjunction and a functor \(\Gamma\) after it, using the formula
  `Functor.commShiftIso_comp_hom_app` for the shift isomorphism of a composite. Its hypothesis is
  the shift compatibility of the identification \(L\gamma_\sigma^{*}Lp^{*}\cong Lp^{*}\)
  (`genericTransport_shift`), which follows from
  `commShift_leftDerivedUpperStarCompOfEq_inv` of `ChartVanishingShiftProof`.
  The lemma is applied with `apply_syntactic_congr` (module `Langlands.Tactic.ApplySyntactic`),
  so that the kernel compares only the subterms where the lemma's conclusion and the goal differ.
- The statement on cohomology follows from the private lemma `cohomologyShiftIso_hom_comm`, a
  general fact about whiskered isomorphisms, and naturality of `Functor.shiftIso`.

The module chooses instances for sheafification, Grothendieck abelian structure, derived
categories, monoidal structures on sheaves and the ring structure of `condensedRingObj` by local
instance attributes. With these choices, the terms elaborated in the file carry the same instance
terms as the types of the pro-étale derived functors, which keeps the kernel's comparisons small.
