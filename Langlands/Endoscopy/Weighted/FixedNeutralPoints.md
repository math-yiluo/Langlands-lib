# Connected fixed families land in the neutral fixed group

The module `Langlands.Endoscopy.Weighted.FixedNeutralPoints` proves one theorem,
`IsConnectedFixed.exists_eq_of_connected`. It adds no definitions and no axioms.

## Statement

Let `K` be a field of characteristic zero, `G` a group scheme over `K` that is affine and locally
of finite type, `α : Aut G` an automorphism and `i : D ⟶ G` a neutral fixed group of `α`
(`IsConnectedFixed α i`, module [`PrimeToFixed`](PrimeToFixed.md)). Let `P` be a `K`-scheme
whose underlying space is connected, `g : P ⟶ G` a morphism over `K` with `g ≫ α = g`, and `a` a
rational point of `P` with `g(a) = 1`. Then for every rational point `p` of `P` there is
`d ∈ D(K)` with `i(d) = g(p)`.

In words: a connected family of `α`-fixed points of `G` passing through the identity consists of
points of the neutral component of the fixed group. Two typical uses: the image of an `α`-fixed
cocharacter `G_m ⟶ G`, and the contraction `t ↦ λ(t) u λ(t)⁻¹` over the affine line of a fixed
point `u` of the unipotent group `U_G(λ)` of an `α`-fixed cocharacter `λ`.

## Proof

`IsConnectedFixed α i` provides a connected `D`, a representative `f : C ⟶ G` of the fixed
subgroup functor `endomorphismFixedSubgroup α` and an open immersion `j : D ⟶ C` with
`j ≫ f = i`.

1. `exists_smooth_fixed` (module [`ShiftCentralizer`](ShiftCentralizer.md)) gives a smooth affine
   representative `h : H ⟶ G` of the same functor. Two representatives of one subgroup functor
   are isomorphic over `G`: `IsRepresentedBy.restrictionHom` gives `r : C ⟶ H` and `r' : H ⟶ C`
   over `G`, inverse to each other because `f` and `h` are monomorphisms. So `j ≫ r : D ⟶ H` is
   an open immersion.
2. Over a field an open subgroup of a group locally of finite type is closed
   (`isClosedImmersion_of_isOpenImmersion_of_field`, module
   [`IntegralFixedReductionProof`](IntegralFixedReductionProof.md)). Since `D` is connected,
   `IdentityComponent.range_eq_identitySet` identifies the image of `j ≫ r` with the identity
   component of `H`.
3. Because `g` is fixed by `α`, it lies in the fixed subgroup functor, hence factors as
   `g = g' ≫ h`. The point `a` goes to the identity of `H`, so by
   `IdentityComponent.range_subset_identitySet` the image of the connected scheme `P` under `g'`
   lies in the identity component of `H`, that is, in the image of `j ≫ r`.
4. The rational point `g'(p)` of `H` therefore lifts through the open immersion `j ≫ r`
   (`FiniteEtaleImage.liftOver`); the lift `d` satisfies `i(d) = g(p)`.
