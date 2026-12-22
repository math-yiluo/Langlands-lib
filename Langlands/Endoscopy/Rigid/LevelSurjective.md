# `Langlands.Endoscopy.Rigid.LevelSurjective`

Surjectivity of the projections `u(K) → u_{E/F,n}(K)` from Kaletha's profinite group `u` to
its finite levels (T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math.
184 (2016), §3.1), for the definitions `Level`, `levelR`, `LevelU`, `transitionMaps`,
`transitionU`, `U` and `levelProj` of `Langlands.Endoscopy.Rigid.Gerbe`. Here
`levelR i = R_{E/F}[n](K)` is the group of maps `Γ_{E/F} → μ_n(K)`, `LevelU i` its quotient
`u_{E/F,n}(K)`, and `U F K` the inverse limit over all levels `i = (E/F, n)`.

Kaletha uses that `u` is the inverse limit of the `u_{E/F,n}` as a pro-algebraic group; this
module proves the statement used for points over a separably closed field `K` of
characteristic `0`.

## Contents

The lemmas below belong to `Langlands.Endoscopy.Rigid.LevelSurjective`.
The preorder, directedness, finiteness of the levels and the functor `levelSystem`
are those of [the finite inverse system](LevelProjSurjectiveProof.md).

- `Level.refl` and `Level.trans` express reflexivity and transitivity of refinement.
  The relation `(E/F, n) ≤ (E'/F, m)` means `E ⊆ E'` and `n ∣ m`.

- `quotMap_refl`, `quotMap_quotMap`, `transitionMaps_refl`, `transitionMaps_trans`,
  `transitionU_refl`, `transitionU_trans`: the transition maps form an inverse system. For
  `transitionMaps_trans` the product over a fibre of the composite projection
  `Γ_{E''/F} → Γ_{E/F}` is split along the intermediate projection
  (`Finset.prod_fiberwise_of_maps_to`), and the exponents multiply:
  `(n''/n') · (n'/n) = n''/n`.
- Instances `Finite (levelR i)` (an injection into maps `Γ_{E/F} → μ_n(K)`, a finite set) and
  `Finite (LevelU i)` (a quotient).
- `transitionR_surjective`: for `(E/F, n) ≤ (E'/F, m)` the transition map
  `R_{E'/F}[m](K) → R_{E/F}[n](K)`, `f ↦ (a ↦ ∏_{b ↦ a} f(b)^{m/n})`, is surjective when `K` is
  separably closed of characteristic `0`. For `f`, choose for each `a ∈ Γ_{E/F}` an
  `(m/n)`-th root `r(a)` of `f(a)` (`IsSepClosed.exists_pow_nat_eq`; `m/n` is invertible in
  `K`), and a representative `s(a) ∈ Γ_{E'/F}` of `a`; the map `g` equal to `r(a)` at `s(a)`
  and `1` elsewhere takes values in `μ_m` and maps to `f`.
- `transitionU_surjective`: the same for `u_{E'/F,m}(K) → u_{E/F,n}(K)`.
- `levelSystem`: the functor `(Level F K)ᵒᵖ ⥤ Type u`, `i ↦ u_{E/F,n}(K)`, with finite
  nonempty values.
- `levelProj_surjective`: for `K` separably closed of characteristic `0`, every projection
  `levelProj i : U F K → LevelU i` is surjective. Proof: an inverse system of finite nonempty
  sets over a directed preorder with surjective transition maps has sections through every
  point of every term (`CategoryTheory.Functor.eval_section_surjective_of_surjective`), and
  such a section is an element of `U F K`.
