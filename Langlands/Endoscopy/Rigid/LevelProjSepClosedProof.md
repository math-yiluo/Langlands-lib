# Level projections over a separably closed field of characteristic zero

The module `Langlands.Endoscopy.Rigid.LevelProjSepClosedProof` uses the directed order on
levels, the identity maps, `quotMap_surjective` and the finiteness instances from
[LevelProjSurjectiveProof](LevelProjSurjectiveProof.md).

The theorem `Langlands.Endoscopy.Rigid.levelProjSurjectiveViaSepClosed` proves
`Langlands.Endoscopy.Rigid.LevelProjSurjectiveStatement` of
`Langlands/Endoscopy/Rigid/InnerTwistStatement.lean`: for a field `F` of characteristic `0`, a
separable closure `K` of `F` and every level `i = (E/F, n)` (`Level F K`), the projection
`levelProj i : u(K) → u_{E/F,n}(K)` is surjective. This is the assertion of T. Kaletha, *Rigid
inner forms of real and p-adic groups*, Ann. of Math. 184 (2016) (source id
`kaletha-rigid-inner-forms-2016`), §3.1, printed p. 570, that for every `(E/F, n)` the canonical
map `u → u_{E/F,n}` is an epimorphism, read on `K`-points. The definitions used (`Level`,
`levelR`, `LevelU`, `transitionMaps`, `transitionR`, `transitionU`, `U`, `levelProj`) are those of
`Langlands.Endoscopy.Rigid.Gerbe`.

The unbundled form `Langlands.Endoscopy.Rigid.levelProj_surjective_of_isSepClosed` assumes only
`[IsGalois F K] [IsSepClosed K] [CharZero K]`; `levelProjSurjectiveViaSepClosed` derives these from
`[CharZero F] [IsSepClosure F K]` (`IsSepClosure.sep_closed`, and `CharZero K` from the
injectivity of `algebraMap F K`; the Galois instance is found by instance search from the
separable closure).

## Proof

The transition maps of the inverse system `u_{E/F,n}(K)` are surjective and the system consists
of finite nonempty sets over a directed index set, so every element of one level extends to a
compatible family (König's lemma).

- **Directed index set.** `Level.instPreorder` makes the order of `Langlands.Endoscopy.Rigid.Gerbe`
  (`(N, n) ≤ (N', m)` when `N' ≤ N` and `n ∣ m`) a preorder, and `Level.instIsDirectedOrder` shows
  it is directed: `(N, n)` and `(N', n')` both lie below `(N ⊓ N', lcm(n, n'))`.
- **Functoriality.** `quotMap_refl` and `quotMap_quotMap_of_le` say that the maps
  `Γ ⧸ N' → Γ ⧸ N` are the identity for equal levels and compose. `transitionMaps_refl`: for equal
  levels the fibre of `a` is `{a}` and the exponent is `n/n = 1`. `transitionMaps_transitionMaps`:
  for `i ≤ j ≤ k` with orders `n ∣ m ∣ l`, the fibre over `a` of `Γ ⧸ N'' → Γ ⧸ N` is the disjoint
  union, over `b` in the fibre of `Γ ⧸ N' → Γ ⧸ N`, of the fibres of `Γ ⧸ N'' → Γ ⧸ N'` over `b`
  (`Finset.prod_fiberwise_of_maps_to`), and `(l/m)(m/n) = l/n`. `transitionU_refl` and
  `transitionU_transitionU` pass these to the quotients `u_{E/F,n}(K)`.
- **Surjective transition maps.** `exists_pow_div_eq`: if `g^n = 1` and `n ∣ m`, then since `K` is
  separably closed of characteristic `0` (`IsSepClosed.exists_pow_nat_eq`) there is `y ∈ Kˣ`
  with `y^{m/n} = g`, and then `y^m = g^n = 1`. `transitionR_surjective_of_isSepClosed`: given
  `g ∈ R_{E/F}[n](K)`, choose a section `s` of `Γ ⧸ N' → Γ ⧸ N` and such roots `y(a)` of `g(a)`,
  and let `f(b) = y(a)` when `b = s(a)` and `f(b) = 1` otherwise; `f` takes values in `μ_m(K)`, and
  `∏_{b ↦ a} f(b)^{m/n} = y(a)^{m/n} = g(a)`. `transitionU_surjective_of_isSepClosed` follows on the quotients.
- **Finiteness.** `R_{E/F}[n](K)` injects into maps from the finite group `Γ ⧸ N` to the finite
  group `rootsOfUnity n K`, so it is finite, and `u_{E/F,n}(K)` is a quotient of it. Each level is
  nonempty, being a group.
- **König's lemma.** `levelUFunctor F K : (Level F K)ᵒᵖ ⥤ Type u` is the inverse system
  `i ↦ u_i(K)` with the maps `transitionU`. Mathlib's
  `CategoryTheory.Functor.eval_section_surjective_of_surjective` (for a functor from a cofiltered
  category to finite nonempty types with surjective maps, evaluating a section at any object is
  surjective) gives a section `s` through any `x ∈ u_i(K)`. `sectionToU` reads the section as an
  element of `U F K = u(K)`, the compatible families, and `levelProj i (sectionToU s) = x`.
