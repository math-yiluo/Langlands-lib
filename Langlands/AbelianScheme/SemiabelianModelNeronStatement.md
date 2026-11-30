# Néron models of abelian varieties with a semiabelian group model

`Langlands.AbelianScheme.SemiabelianModelNeronStatement` says that semiabelian
reduction passes from a smooth separated group model of an abelian variety to
its Néron model. The module states the proposition and does not prove it.

## Statement

The universe is `u`. For

- a discrete valuation ring `V` (`IsDiscreteValuationRing V`, a domain) with
  fraction field `K` (`IsFractionRing V K`),
- an abelian scheme `B` over `Spec K` with a Néron model
  `N : NeronModel V K B` (`Langlands/AbelianScheme/NeronModel.lean`), and
- a commutative group scheme `G : CommGroupScheme (Spec V)` whose structure
  morphism `G.X.hom` is smooth, separated and quasi-compact, together with an
  isomorphism of commutative group schemes over `Spec K` from `B` to the
  generic fibre of `G` (its base change along
  `NeronModelInfra.specGenericFibreInclusion V K : Spec K ⟶ Spec V`),

if `G.HasGeometricSemiabelianReduction`
(`Langlands/AbelianScheme/GroupSchemeSemiabelianReduction.lean`), then
`N.HasGeometricSemiabelianReduction`
(`Langlands/AbelianScheme/PotentialSemistableReductionStatement.lean`). Both
conditions say that the identity component of the fibre over the algebraic
closure `k̄` of the residue field `k` of `V` is an extension of an abelian
variety by a split torus.

The isomorphism with the generic fibre is only assumed to exist; the statement
does not ask it to be compatible with `N.genericIso`.

## Relation to the sources

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), registered as
`bosch-lutkebohmert-raynaud-1990-neron-models` (printed page `p` is PDF page
`p + 7`).

- §7.4, Proposition 3 (printed pp. 182–183, PDF pp. 189–190), over a discrete
  valuation ring `R` with fraction field `K`: let `A_K` be an abelian variety
  with Néron model `A`, and let `G` be a smooth and separated `R`-group scheme
  which is an `R`-model of `A_K`. Assume that `G` has semi-abelian reduction.
  Then the canonical morphism `G → A` is an open immersion; it is an
  isomorphism on identity components.
- §7.4 (printed p. 181, PDF p. 188): a smooth group scheme of finite type has
  semi-abelian reduction at `s` if the identity component of its fibre at `s`
  is an extension of an abelian variety by an affine torus.

The statement follows from Proposition 3, applied to `A_K = B`, `A` the group
of `N` and the given `G`:

- `G` is smooth, hence locally of finite presentation, and quasi-compact over
  `Spec V`, so it is of finite type, as the definition of semi-abelian
  reduction in §7.4 requires. The given isomorphism of group schemes makes `G`
  an `R`-model of `A_K`, and the canonical morphism `G → A` is the
  homomorphism extending it, which exists by the Néron mapping property.
- The hypothesis gives semi-abelian reduction of `G` in the sense of §7.4. The
  identity component of the special fibre commutes with extension of the base
  field, so `H = G_k⁰` is a smooth connected commutative group over `k` with
  `H_k̄` an extension of an abelian variety by a torus `T'`. A homomorphism
  from a torus to an abelian variety is trivial, so `T'` is the only maximal
  torus of `H_k̄`. By SGA 3, Exposé XIV, Théorème 1.1 and Remarque 1.5 b)
  (registered as `sga3-exposes-xi-xii-xiv-gille-polo-2008`, `Expo14.pdf`
  pp. 1–3), `H` has a unique maximal torus `T`, obtained by descent from the
  maximal torus of `H_k̄`, so `T_k̄ = T'`. Then `(H/T)_k̄ = H_k̄/T'` is an
  abelian variety, so `H/T` is a proper smooth connected group, an abelian
  variety, and `H` is an extension of it by the torus `T`.
- Proposition 3 then gives an isomorphism `G⁰ → A⁰` of the identity
  components, so the special fibres satisfy `G_k⁰ ≅ A_k⁰` as group schemes.
  Extending scalars to `k̄`, the identity components of `G_k̄` and `A_k̄` are
  isomorphic, and the extension of an abelian variety by a split torus
  carries over. This is `N.HasGeometricSemiabelianReduction`.

The statement is used in
`Langlands/AbelianScheme/SemistableJacobianNeronReduction.lean`, where the
group model `G` is the one given by
`Langlands.AbelianScheme.SemistableJacobianSemiabelianModelStatement` (in
BLR, `Pic⁰` of a semistable curve), as in BLR §7.4, the discussion after
Theorem 1 (printed pp. 181–182, PDF pp. 188–189).
