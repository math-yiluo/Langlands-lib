# An invariant open with affine generic fibre containing all fibre generic points

Module `Langlands.GroupScheme.Descent.DvrGenericAffineInvariantOpen`.

## Topological statements

- `exists_mem_specializes_of_mem_closure`: in a noetherian quasi-sober space, let `T` be
  contained in an open `U` and closed in `U` (`closure T ∩ U ⊆ T`). Then every point of
  `closure T` is a specialization of a point of `T`. The proof writes `closure T` as a finite
  union of irreducible closed sets and keeps those meeting `T`, as in
  `not_mem_closure_of_mem_fibreGenericPoints` (module `DvrInvariantQuasiAffineCover`). The
  generic point of a component containing the given point lies in `U`, hence in `T`.
- `eq_of_specializes_of_isDiscreteValuationRing_stalk`: if the stalk of a scheme at `η` is a
  discrete valuation ring and `g` is a proper generization of `η`, then `g` has no proper
  generization. The generizations of `η` are the image of `Spec 𝒪_{X,η} ⟶ X`
  (`Scheme.range_fromSpecStalk`), an embedding. A DVR has only two primes, so `g` comes from the
  zero ideal, and so does every generization of `g`.

## Main theorem

`InvariantOpenQuotient.exists_genericAffine_invariantOpen`: let `R → R'` be a faithfully flat
extension of discrete valuation rings, `G` smooth, quasi-compact and locally of finite type over
`R'`, and `D` an actual Čech datum along `Spec R' ⟶ Spec R`. Let `Q` be an
`InvariantOpenQuotient D (genericPart G)` whose structure morphism to `Spec R` is smooth,
quasi-compact and separated. Then there is an invariant open `X₁` whose generic part
`X₁ ⊓ G.X.hom ⁻¹ᵁ genericOpen R'` is affine and which contains every point of
`fibreGenericPoints G.X.hom`.

Proof. The quotient is smooth, quasi-compact and separated over the DVR `R`, so the Library's
`exists_smoothDvrFibreDenseAffineOpen` (BLR §6.4, Lemma 4) gives an affine open `U_K` of the
quotient that is dense in each fibre. Let `J` be the vanishing ideal of its complement and
`X₁` the complement of the support of the Library's `Q.closureIdeal J`: the schematic closure
in `G` of the pullback of `J` to the generic open. This ideal is invariant by
`InvariantOpenQuotient.closureIdeal_invariant`, so `X₁` is invariant. Its support is the
closure `closure T` of `T = U.ι '' (Q.proj ⁻¹' U_Kᶜ)`, a subset of the generic open `U` that is
closed in `U`. Hence:

- the generic part of `X₁` is the image of `Q.proj ⁻¹ᵁ U_K`, which is affine because `Q.proj`
  is a base change of the affine morphism `Spec R' ⟶ Spec R`;
- a point `y` of `U` with no proper generization in its fibre maps into `U_K`. A same-fibre
  generization of `Q.proj y` in `U_K` lifts along the flat projection to a generization of `y`
  (`Flat.generalizingMap`), and that lift must be `y`. So generic-fibre generic points lie in
  `X₁`;
- a special fibre generic point `η` has a DVR stalk (the Library's
  `Smooth.isDiscreteValuationRing_stalk_of_forall_specializes`). If `η` were in `closure T`, the
  first topological statement would give a proper generization `g ∈ T` of `η`. By the second,
  `g` has no proper generization, so `g` maps into `U_K` and is not in `T`, a contradiction.

Provenance: Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §6.5, proof of Theorem 1 in
the general case, printed p. 162 (PDF p. 169): "Choose an affine dense open subscheme
`U_K ⊂ X_K` and consider its pull-back `U'_K'` to `X'_K'`. Then `X'_K' − U'_K'` is thin in
`X'_K'`, and its schematic closure is `R'`-thin in `X'`." Literature ID
`bosch-lutkebohmert-raynaud-1990-neron-models`, SHA-256
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`. The `R'`-thinness is proved
here through the DVR stalks at the generic points of the special fibre.
