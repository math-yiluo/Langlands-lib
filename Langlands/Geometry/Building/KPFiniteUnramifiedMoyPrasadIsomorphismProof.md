# Finite unramified compatibility of the Moy–Prasad comparison

The theorem `minimalCongruentMoyPrasadFiniteUnramifiedIsomorphism` proves
`MinimalCongruentMoyPrasadFiniteUnramifiedIsomorphismStatement`, the finite
unramified compatibility in Kaletha and Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), Theorem 13.5.1(1), pp. 474–476. It adds no hypotheses.
The data `hG : MoyPrasadModelStatement`, the apartment axioms `hP` and `hQ`,
and the centralizer order conditions `h₁` and `h₂` for the minimal congruent
filtration are quantified inside the statement. The proof passes them to the
lemmas below.

## The base-field homomorphism

Write `K` for the maximal unramified extension `inertiaFixedField F` and use
the apartment lift `P.unramifiedApartmentLift` of the base apartment.

1. `ParahoricBuildingData.hasGaloisMoyPrasadHom` gives, for `0 < r ≤ s` and
   each of the three cases of `MoyPrasadAlternative`, a surjective
   homomorphism `φK` from the depth-`r` group at the lifted point to the
   Lie quotient. Its kernel is the depth-`s` group inside the depth-`r`
   group, and it commutes with coefficient conjugation by every
   `σ : K ≃ₐ[F] K`. In the weakly induced case this is the product
   homomorphism. In the integer-shift case it is the truncated
   congruence–Lie homomorphism of the base change of the depth model at
   the fractional part of `r`.
   In the remaining case the torus and root-block comparisons are assembled.
   The case lemmas are in `UnramifiedDepth.Finite.ProductGalois` and
   `UnramifiedDepth.Finite.CongruenceGalois`.
2. `ParahoricBuildingData.exists_baseMoyPrasadHom_of_galois` descends `φK`
   to a surjective homomorphism `φ` over `F` with the depth-`s` group as
   kernel (`UnramifiedDepth.Finite.UnramifiedQuotientDescent`). Through
   scalar extension `rationalExtend F K G` and the Lie map
   `GenericLie.baseChangeMap`, `φ` and `φK` satisfy `MoyPrasadHom.Commutes`.
   This `φ` is the homomorphism required by
   `HasMoyPrasadComparisonOverFiniteUnramifiedExtensions`.

## Each finite unramified extension

Let `l` be a finite separable extension of ramification index one, with
data `Q`, `hQ` and `h₂`. The private lemma `compare_over_canonical_tower`
unfolds `HasFiniteUnramifiedMoyPrasadComparison`. It then rebuilds the same
coefficient tower as the statement: an embedding of `l` into the separable
closure of `F` and the induced embedding of `l` into `K`. The equivalence
`hIndex.inertiaFixedFieldEquiv` identifies `inertiaFixedField l` with `K`
over `l`, and its forward map makes `K` an algebra over
`inertiaFixedField l`. It applies
`finiteUnramifiedComparison_of_upper` from
`UnramifiedDepth.Finite.FromUpper`, which does the following.

- `exists_depthComparison_of_finiteUnramified`
  (`UnramifiedDepth.Finite.LiftDepth`) finds a rational point `q` over `l`
  and a point `y` of the apartment of `Q` whose lifts match in the common
  upper building, which is `UnramifiedLiftPointsMatch`. Under the inverse
  chart isomorphism the lift of `x` goes to a point fixed by the
  automorphisms over `l`. That point lies in the image of the lift of the
  building of `Q` (`UnramifiedDepth.Finite.LiftFixedBuilding` and
  `UnramifiedDepth.Finite.LiftMatch`). Writing it as a rational translate
  of an apartment point gives `q` and `y`. The same lemma shows that the upper point and Lie maps, translated
  by `q`, are bijective and identify the depth groups and Lie lattices at
  the lift of `y` with those at the lift of `x`.
- The upper homomorphism `φK` is pulled back along these bijective upper
  maps. It stays equivariant over `l` and descends to a surjective
  homomorphism `ψ` over `l` with the depth-`s` group as kernel
  (`UnramifiedDepth.Finite.CommonQuotient`).
- The tower identities (`UnramifiedDepth.Finite.TwistedTower`, in the form
  `MoyPrasadHom.TowerTriangle`) say that extending from `F` to `l` in the
  coordinates translated by `q`, and then from `l` to `K`, agrees with
  direct extension from `F` to `K`. This holds for points and for Lie
  vectors. `MoyPrasadHom.comparison_of_common_upper`
  (`UnramifiedDepth.Finite.LiftedSquares`) combines them with the depth
  identifications over `F` and over `l`. The point map
  `finiteUnramifiedDepthPointMap q` and the Lie map
  `finiteUnramifiedDepthLieMap q` then preserve and reflect every depth
  group and Lie lattice. Since the deeper Lie lattice is reflected,
  `MoyPrasadHom.Commutes` for `φ` and `ψ` follows from the two upper
  squares.

The main proof and `compare_over_canonical_tower` close their goals under
`with_reducible_and_instances`, with finite heartbeat limits. The supplied
terms and the unfolded statement differ only in instance paths and
abstracted auxiliary proofs, so this restricted unfolding is enough to
compare them.
