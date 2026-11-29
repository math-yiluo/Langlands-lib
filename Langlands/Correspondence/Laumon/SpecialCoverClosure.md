# Closure of special covers under the operations of the Galois category

The module `Langlands.Correspondence.Laumon.SpecialCoverClosure` proves that the special covers
of `𝔾_m` relative to an end `e` are stable under the operations of the Galois category of finite
étale covers of `𝔾_m`. Here `Langlands.Henniart.Laumon.specialCover k e` means tame at
`e.opposite`, with a geometric monodromy group at `gmEndPoint k e` that has a unique Sylow
`p`-subgroup, where `p = ringChar k`. Katz (1986, (1.3.1), p. 74) notes that the finite groups
with a unique `p`-Sylow subgroup are stable under subgroups, quotients and finite products, and
states in (1.3.3), p. 75, that the special coverings form a full Galois subcategory of the tame
coverings. This module proves the stability properties behind that statement. They hold for every
field `k` and every end `e`.

## Statements

All statements are in the namespace `Langlands.Henniart.Laumon`.

- `gmOpen_connectedSpace`: `𝔾_m` is connected, because it is integral (`gmOpen_isIntegral`). So
  weil-conjectures's `Scheme.FiniteEtale.fiberFunctor` makes the geometric fibres of `𝔾_m` fibre
  functors.
- `specialCover_of_fixesFiber`: let `E₁` and `E₂` be special. Suppose that at every geometric
  point `t : Spec Ω ⟶ 𝔾_m`, every automorphism of `Scheme.FiniteEtale.fiber t` fixing the fibres
  of `E₁` and `E₂` also fixes the fibre of `X`. Then `X` is special.
- `specialCover_of_forall_fixesFiber`: a cover on whose geometric fibres every such automorphism
  acts trivially is special.
- `specialCover_of_mono_prodLift` and `specialCover_of_epi_coprodDesc`: a cover with a monomorphism
  `prod.lift f₁ f₂` into a product of two special covers is special, and so is a cover receiving
  an epimorphism `coprod.desc f₁ f₂` from a coproduct of two special covers.
- `specialCover_of_mono`: subobjects of special covers are special. This includes connected
  components and equalizers.
- `specialCover_of_epi`: quotients of special covers are special.
- `specialCover_of_iso`: isomorphic copies of special covers are special. The instance
  `specialCover_isClosedUnderIsomorphisms` records this for `ObjectProperty`.
- `specialCover_prod`, `specialCover_coprod` and `specialCover_pullback`: binary products, binary
  coproducts and fibre products of special covers (over any cover) are special.
- `specialCover_of_isTerminal` and `specialCover_of_isInitial`: the terminal cover and the empty
  cover are special.

## Proofs

`specialCover_of_fixesFiber` checks the two conditions separately.

- **Tameness at `e.opposite`.** By definition (`IsTameCoverAt`), tameness says that the image of
  each wild inertia element under `gmLocalMonodromy k e.opposite` fixes the fibre at
  `gmEndPoint k e.opposite`. Apply the hypothesis at that point.
- **Monodromy.** `gmGeometricMonodromyGroup` is the image of `gmGeometricSubgroup k t` in the
  permutations of the fibre at `t = gmEndPoint k e`. Apply
  `Langlands.CategoryTheory.Galois.subsingleton_sylow_map_toPermHom` with
  `S = gmGeometricSubgroup k t` and `p = ringChar k`, which is prime or zero
  (`CharP.char_is_prime_or_zero`).

`specialCover_of_forall_fixesFiber` gets tameness the same way. The monodromy group is trivial,
since each of its elements is the image of an automorphism acting trivially
(`fixesFiber_iff_toPermHom_eq_one`), so it has only one subgroup.

The other statements apply these two lemmas together with
`Langlands.CategoryTheory.Galois.fixesFiber_of_mono_prodLift`, `fixesFiber_of_epi_coprodDesc` and
`fixesFiber_of_isTerminal`, all applied to the fibre functors at geometric points:

- **Subobjects.** For a monomorphism `f`, `prod.lift f f` is a monomorphism, since composing it
  with the first projection gives `f`.
- **Quotients.** For an epimorphism `f`, `coprod.desc f f` is an epimorphism.
- **Products and coproducts.** `prod.lift prod.fst prod.snd` and `coprod.desc coprod.inl coprod.inr`
  are identities.
- **Fibre products.** `prod.lift (pullback.fst f g) (pullback.snd f g)` is a monomorphism, because
  maps into a pullback are determined by their two components (`pullback.hom_ext`).
- **Isomorphisms.** Apply the statement for subobjects to the inverse of the isomorphism.
- **Initial cover.** Its fibres are empty (`PreGaloisCategory.initial_iff_fiber_empty`).
