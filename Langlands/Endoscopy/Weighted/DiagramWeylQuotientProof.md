# Proof: changing the endoscopic projection in a diagram

The theorem `Langlands.Endoscopy.Weighted.diagramWeylQuotient` proves
[`DiagramWeylQuotientStatement`](DiagramWeylQuotient.md). The statement is the
change of projection in Waldspurger, *A propos du lemme fondamental pondéré
tordu*, §5.2, p. 149. A geometric Weyl move `A : DiagramWeylMove Q` of an
unramified diagram `Q` replaces the projection \(\xi\) by
\[
  \xi' = (w')^{-1}\circ\xi\circ w^{-1},
\]
where \(w\) and \(w'\) are automorphisms over the separable closure \(\Omega\)
of the reference tori \(T\) and \(U\). The theorem proves two things. First,
every field of `A.Compatible` holds. Second, for every `P : A.Compatible`, the
rational locus `P.central.RationalH` equals `Z.RationalH`.

The auxiliary results are in the namespace
`Langlands.Endoscopy.Weighted.DiagramWeylQuotient`. Below, \(T(\Omega)\) means
the geometric points `affinePoints D.T.toGrp (CommAlgCat.of F Ω)`.
`isoPoints c` is the group isomorphism on geometric points that an isomorphism
`c` of base-changed commutative group schemes induces. It is
`diagramExtensionPoints (CommGroupScheme.groupHom c.hom)`, with inverse given
by `c.inv`.

## Group-theoretic part

The section `Groups` works with abstract groups. The projection is replaced by
\(q' = W'^{-1}\circ q\circ W^{-1}\) for group automorphisms \(W\) of \(T\) and
\(W'\) of \(U\) (hypothesis `hq'`).

* `quotient_of`: if \(q\) is surjective with kernel \(\{y\,a(y)^{-1}\}\), then
  so is \(q'\), provided \(W\) commutes with \(a\).
* `inertia_of`: if \(q\), \(W\) and \(W'\) all commute with the action of an
  element \(\tau\), then so does \(q'\) (via `inv_apply_smul`).
* `cocycle_of`: let \(i : T\to G\) and \(j : U\to H\) be injective. Suppose
  \(W\) and \(W'\) are conjugation by \(g\in G\) and \(m\in H\) after \(i\)
  and \(j\). If \(i(z)\) and \(j(q z)\) are central, then \(W z = z\) and
  \(W'(q z) = q z\), so \(q' z = q z\).
* `weyl_of`: the Weyl comparison `DiagramWeylComparison` passes from \(q\) to
  \(q'\). This needs \(W\) to lie in `diagramFixedWeyl`, i.e. to be induced by
  an element normalizing the subgroup \(R\). It also needs \(W'\) to be
  conjugation by some \(m\) after \(j\).
  * The lemmas `map_conj_eq_iff`, `normalizes_mul`, `normalizes_inv`,
    `normalizes_smul`, `fixedWeyl_mul`, `fixedWeyl_inv` and `fixedWeyl_smul`
    show that these normalizing elements and Weyl actions are closed under
    products, inverses and Galois conjugation.
  * With \(w_D\) the Frobenius correction for \(q\), the correction for \(q'\)
    is \(W\,w_3\,w_D\,(\sigma W^{-1}\sigma^{-1})\). Here \(w_3\) lifts the
    normalizer action of \(m\,\sigma(m)^{-1}\).
  * The lift of the action of an endoscopic normalizer \(y\) becomes
    \(W w_2 W^{-1}\), where \(w_2\) lifts the action of \(m y m^{-1}\).

## The Weyl action commutes with the twist

`A.fixed` provides a point \(x_0\) of the pinned fixed group `D.C`. Its image
in `D.G` normalizes \(R\), and conjugation by it realizes `A.w` on
\(T\).

* `theta_fixes`, `sectionOver_theta`: the image of \(x_0\) in `D.G` is fixed
  by \(\theta\). This uses
  `FixedLeviCentralizerProof.comp_hom_eq_of_isConnectedFixed` for `D.neutral`.
* `inner_theta_comm`: so the inner automorphism by that image commutes with
  \(\theta\).
* `cancel_baseChange_t`: the base change of the closed subgroup
  \(t : T\to G\) is a monomorphism.
* `comm_of_mono`: an abstract categorical lemma.

`D.restrict` says that \(\alpha\) is the restriction of \(\theta\) to \(T\).
The lemmas above together give `w_comm_alpha`, i.e. \(w\circ\alpha =
\alpha\circ w\) as morphisms of group schemes over \(\Omega\).
`w_comm_alpha_points` is its points form. `intertwine` combines it with
`Q.intertwine` (via `intertwine_comp`) to prove that the new source
identification \(w\circ c\) intertwines \(\beta\) and \(\alpha\).

## Inertia commutes with the Weyl actions

Write \(I\) for the inertia subgroup `separableInertia F`.

* `inertia_fixes_cocharacter`: let \(S\) be a torus split over the maximal
  unramified extension. Then \(I\) acts trivially on the geometric
  cocharacters of \(S\). The proof uses
  `cocharacterLattice.towerExtension_bijective` and
  `cocharacterLattice.towerExtension_galois`.
* `inertia_comm_endo`: every endomorphism over \(\Omega\) of such an \(S\)
  commutes with \(I\) on geometric points. Here \(S\) is split over
  \(\Omega\), and `coefficientPointEquiv` identifies \(S(\Omega)\) with
  \(\Omega^\times\otimes X_*(S)\). On a pure tensor:
  * \(\tau\) acts through the unit only (`inertia_smul_evaluation`, from
    `coefficientEvaluation_galois_tmul`);
  * an endomorphism acts through the cocharacter only (`ext_evaluation`).

  Induction on the tensor (`TensorProduct.inductionOn`) concludes.
* `inertia_fixes_unramified`: \(I\) fixes the points of `unramifiedUnit M` of
  a connected reductive group. Such points are defined over the maximal
  unramified extension (`UnramifiedUnitLangProof.mem_unramifiedUnit_iff`),
  where \(\tau\) agrees with the identity
  (`UnramifiedUnitLangProof.smul_eq_smul_of_definedOver`).
* `isoPoints_galois`: if `c : S ≅ T` is realized by conjugation by a geometric
  point \(g\) (`GeometricLie.ConjugatesTori`), and \(t\) is a closed subgroup,
  then `isoPoints c` commutes with every \(\tau\) fixing \(g\). The proof
  compares both sides after the injective map \(t\), using
  `conjugatesTori_apply`.
* `isoPoints_conj`: on points,
  \(w = c\circ(c^{-1} w c)\circ c^{-1}\).
* `inertia_comm_of_conj`: these combine to show that every automorphism of
  \(T\) over \(\Omega\) commutes with \(I\). This holds whenever \(T\) is
  conjugate, by an \(I\)-fixed point, to a torus split over the maximal
  unramified extension.

`inertia_w` applies this to `A.w` with the torus `Q.pair.S`. It uses the
conjugation `Q.pair.conjG` by the image of `Q.pair.g₀`, which lies in
`unramifiedUnit D.M` (`Q.pair.unitG`). `inertia_w'` applies it to `A.w'` with
the torus `Q.pair.B`. It uses the conjugation `Q.pair.conjH` by the image of
`Q.pair.h`, which lies in `unramifiedUnit D.N` by `Q.pair.unitH` and
`Q.pair.unramifiedH`.

## Assembly

`compatible_of` proves the six fields of `A.Compatible`:

* `projection_apply` shows that on points, `A.projection` is
  \((w')^{-1}\circ\xi\circ w^{-1}\).
* `quotient`, `inertia`, `weyl` and `cocycle` follow from the group-theoretic
  lemmas, applied to `D.quotient`, `D.inertia`, `D.weyl` and the centrality
  fields `Z.center`, `Z.centerH`.
  * The commutation that `quotient_of` needs is `w_comm_alpha_points`.
  * The inertia equivariance that `inertia_of` needs is `inertia_w` and
    `inertia_w'`.
  * The Galois stability of the image of \(r\) that `weyl_of` needs comes from
    `smul_mem_range_iff`.
* `compare` follows from `Q.pair.compare` by cancelling
  \(w^{-1}\circ w\) and \(w'\circ(w')^{-1}\) (`comp_cancel`).
* `intertwine` is the lemma `intertwine`.

`rationalH_iff` proves the second conjunct. The predicate `RationalH` for
`P.central` uses \(\xi'\) at the values of the cocycle. By the field
`cocycle`, these agree with the values of \(\xi\).
