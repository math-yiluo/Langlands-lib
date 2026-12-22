# Surjectivity of the projections `u → u_{E/F,n}`

This module proves `Langlands.Endoscopy.Rigid.LevelProjSurjectiveStatement`, stated in
`Langlands.Endoscopy.Rigid.InnerTwistStatement`, as the theorem
`Langlands.Endoscopy.Rigid.levelProjSurjective`.

## Statement

For a field `F` of characteristic zero, a separable closure `K` of `F` and every level
`i = (E/F, n)`, the projection `levelProj i : U F K →* LevelU i` from the `K`-points of the
pro-algebraic group `u` to the `K`-points of `u_{E/F,n}` is surjective. This is the claim of
Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §3.1 (the
sentence after the definition of `u` as the limit over the index category `I_0`), that "for
every `(E/F,n)` the canonical map `u → u_{E/F,n}` is an epimorphism", read on `K`-points.

## Proof

The proof is the inverse-limit argument for finite sets: the levels form a directed set, every
`u_{E/F,n}(K)` is finite and nonempty, and every transition map is surjective, so every element
of one level lies in the image of the set of compatible families
(`CategoryTheory.Functor.eval_section_surjective_of_surjective` in Mathlib's
`Mathlib.CategoryTheory.CofilteredSystem`, a form of König's lemma).

- `Level.instPreorder`, `Level.instIsDirectedOrder`: the relation `(E/F, n) ≤ (E'/F, m)`
  (`E ⊆ E'` and `n ∣ m`, the order `≤` of the Library on `Level F K`) is a preorder, and two
  levels `(E/F, n)`, `(E'/F, n')` have the common upper bound `(EE'/F, lcm(n, n'))`, formed from
  the intersection of the two open subgroups of the Galois group.
- `quotMap_quotMap`, `quotMap_refl`, `quotMap_surjective`: the maps
  `Γ_{E'/F} → Γ_{E/F}` between the finite quotients of the Galois group compose, are the
  identity on a level, and are surjective.
- `transitionMaps_refl`, `transitionMaps_trans`, and from them `transitionU_refl`,
  `transitionU_trans`: the transition maps of (3.2), `f ↦ (a ↦ ∏_{b ↦ a} f(b)^{m/n})`, are the
  identity on a level and compose. The composition law regroups the product over the fibre of
  `Γ_{E''/F} → Γ_{E/F}` along the intermediate fibres (`Finset.prod_fiberwise_of_maps_to`) and
  uses `(k/j)·(j/i) = k/i` for the exponents.
- `transitionR_surjective`, `transitionU_surjective`: since `K` is algebraically closed, every
  value `g(a) ∈ μ_n(K)` has an `(m/n)`-th root `r(a)`, which lies in `μ_m(K)`. Choosing one
  point `s(a)` in each fibre of `Γ_{E'/F} → Γ_{E/F}`, the map that is `r(a)` at `s(a)` and `1`
  elsewhere is sent to `g`. Hence `R_{E'/F}[m](K) → R_{E/F}[n](K)` is surjective, and so is the
  induced map `u_{E'/F,m}(K) → u_{E/F,n}(K)` of quotients.
- `levelR_finite`, `levelU_finite`: `R_{E/F}[n](K)` injects into the maps from the finite group
  `Γ_{E/F}` to the finite group `μ_n(K)` (`rootsOfUnity n K`), so it and its quotient
  `u_{E/F,n}(K)` are finite.
- `levelSystem F K`: the inverse system `(E/F, n) ↦ u_{E/F,n}(K)` as a functor from the opposite
  of the preorder category of levels to types, with the transition maps as its maps.
- `levelProj_surjective`: for algebraically closed `K`, a section of `levelSystem F K` through a
  given element of a level is exactly a compatible family, that is an element of `U F K`, whose
  projection is that element.
- `levelProjSurjective`: a separable closure of a field of characteristic zero is an algebraic
  closure (`IsAlgClosure.isAlgClosed`), so the previous theorem applies.
