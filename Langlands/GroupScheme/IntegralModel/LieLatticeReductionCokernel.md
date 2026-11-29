# The Lie-lattice quotient of a model morphism and the special-fibre cokernel

## Setting

Let `R` be a local domain (`IsLocalRing R`, `IsDomain R`) with fraction
field `K` (`IsFractionRing R K`), maximal ideal `𝔪` and residue field
`𝔣 = IsLocalRing.ResidueField R`. Let `G` be a group scheme over `Spec K`
with `[IsAffineHom G.X.hom]`, and let `M N : IntegralModel R K G` be two
supplied integral models. Let `f : N.Hom M (𝟙 G)` be a morphism
`N.group ⟶ M.group` of group schemes over `Spec R` whose generic fibre,
read through the two supplied generic identifications, is the identity of
`G`.

The module `Langlands.GroupScheme.IntegralModel.LieLattice` gives the actual
Lie module `M.LieModule = Lie(M.group)` over `R`, its injective `R`-linear
map `M.lieMap` into `GenericLie R G = Lie(G)`, and the Lie lattice
`M.lieLattice`, which is the range of `M.lieMap`. The module
`Langlands.GroupScheme.IntegralModel.LieLatticeReduction` gives the
reduction map `M.lieReduction : M.LieModule →ₗ[R] GenericLie R M.specialFibre`
to the Lie algebra of the special fibre. The special-fibre map
`f.specialFibreMap : N.specialFibre ⟶ M.specialFibre` comes from
`Langlands.GroupScheme.IntegralModelReduction`. Its differential is
`GenericLie.map R f.specialFibreMap : Lie(N_𝔣) → Lie(M_𝔣)`. The cokernel
of this differential is the quotient of `GenericLie R M.specialFibre` by
`LinearMap.range (GenericLie.map R f.specialFibreMap)`.

## Declarations

- `Hom.map_lieReduction_comap_lieLattice f hN`: if `N` is smooth, then
  `M.lieReduction` maps `N.lieLattice.comap M.lieMap` onto
  `LinearMap.range (GenericLie.map R f.specialFibreMap)`. The submodule
  `N.lieLattice.comap M.lieMap` is the preimage of the Lie lattice of `N`
  in the Lie module of `M`. Let `V` be a vector of the Lie module of `M`
  with `M.lieMap V = N.lieMap U`. Naturality of the Lie map
  (`Hom.lieMap_naturality` with `GenericLie.map_id`) and injectivity of
  `M.lieMap` show that `V` is the differential of `f.hom` applied to `U`.
  Naturality of reduction (`Hom.lieReduction_naturality`) then shows that
  the reduction of `V` is the special-fibre differential of the reduction
  of `U`. Conversely, every vector of `Lie(N_𝔣)` is the reduction of some
  `U` (`lieReduction_surjective` for the smooth model `N`). The
  differential of `f.hom` applied to `U` lies in the preimage and reduces
  to the given image vector.
- `ker_lieReduction_le_comap_lieLattice hM h`: if `M` is smooth and
  `h : 𝔪 • M.lieLattice ≤ N.lieLattice`, then
  `LinearMap.ker M.lieReduction ≤ N.lieLattice.comap M.lieMap`. The kernel
  is `𝔪 • ⊤` by `ker_lieReduction`. For `a ∈ 𝔪`, the map `M.lieMap` sends
  `a • X` to `a • M.lieMap X ∈ 𝔪 • M.lieLattice`.
- `lieLatticeQuotientEquivSpecialFibreCokernel f hN hM h`, for smooth `N`
  and `M` and `h : 𝔪 • M.lieLattice ≤ N.lieLattice`, is an `R`-linear
  equivalence

  ```text
  M.lieLattice ⧸ N.lieLattice.comap M.lieLattice.subtype
    ≃ₗ[R] GenericLie R M.specialFibre ⧸ LinearMap.range (GenericLie.map R f.specialFibreMap).
  ```

  The submodule `N.lieLattice.comap M.lieLattice.subtype` consists of the
  vectors of `M.lieLattice` that lie in `N.lieLattice`. By
  `Hom.map_lieLattice_le` and `GenericLie.map_id`, every vector of
  `N.lieLattice` lies in `M.lieLattice`, so this is the Lie lattice of `N`
  as a submodule of that of `M`. The construction composes `M.lieReduction`
  with the projection to the cokernel. This composite is surjective because
  `M` is smooth. By the two lemmas above, its kernel is
  `N.lieLattice.comap M.lieMap`: the preimage of the image is the submodule
  itself, because the submodule contains the kernel of reduction. The first
  isomorphism theorem (`LinearMap.quotKerEquivOfSurjective`) and transport
  along `M.lieLatticeEquiv : M.LieModule ≃ₗ[R] M.lieLattice` give the
  equivalence.
- `lieLatticeQuotientEquivSpecialFibreCokernel_mk`: for `X : M.LieModule`,
  the equivalence sends the class of the lattice vector
  `M.lieLatticeEquiv X` (whose value is `M.lieMap X`) to the class of
  `M.lieReduction X` in the cokernel.

## Relation to the literature

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), prove
Proposition B.10.15 (printed pp. 693–694; PDF pp. 724–725) for the smooth
models `𝒯_r` of the minimal congruent filtration of a torus. In the case
`0 ≤ r < s < r + 1` the proof uses the identity
`cok(Lie(𝒯̄_s) → Lie(𝒯̄_r)) = cok(t(k)_s ⊗_𝔬 𝔣 → t(k)_r ⊗_𝔬 𝔣) = t(k)_r/t(k)_s`
of `𝔣`-vector spaces. The proof of Proposition B.10.17 (printed p. 695; PDF
p. 726) uses it again. In this identity `𝒯̄` denotes the special fibre,
and `t(k)_r` is the lattice of the Lie algebra of the torus with
`Lie(𝒯̄_r) = t(k)_r ⊗_𝔬 𝔣`. The equivalence of this module is that identity
for a general morphism `N → M` of smooth models extending the generic
identity, with `M = 𝒯_r` and `N = 𝒯_s`. The book notes that `t(k)_r/t(k)_s`
is an `𝔣`-vector space since `r < s < r + 1`. Here the corresponding lattice
condition is the hypothesis `𝔪 • M.lieLattice ≤ N.lieLattice`. The
identification `Lie(𝒳) ⊗_𝔬 𝔣 = Lie(𝒳_𝔣)` for a smooth model is Remark 2.10.8(4)
(printed p. 123; PDF p. 154). In the Lean proof it enters through
`lieReduction_surjective` and `ker_lieReduction`. The authors' corrections
of 1 November 2024 have no entry for §2.10 and do not change the proofs of
Propositions B.10.15 and B.10.17. Registered source
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.

## Provenance

Derived. The construction and its proof are internal and composed from the
Library's `IntegralModel.lieMap`, `lieLattice`, `lieLatticeEquiv`,
`Hom.lieMap_naturality` and `Hom.map_lieLattice_le`
(`IntegralModel.LieLattice`), and `IntegralModel.lieReduction`,
`lieReduction_surjective`, `ker_lieReduction`, `Hom.lieReduction_naturality`
and `GenericLie.map_id` (`IntegralModel.LieLatticeReduction`). They also use
Mathlib's quotient and first isomorphism API for modules. No external code
is adapted.

## Not claimed

- The file does not construct the `𝔣`-vector space structure on either
  quotient; the equivalence is `R`-linear.
- No cokernel group scheme is constructed, and the Lie algebra of a
  cokernel `cok(𝒯̄_s → 𝒯̄_r)` is not compared with the cokernel of Lie
  algebras.
- The Lie bracket is not treated.
