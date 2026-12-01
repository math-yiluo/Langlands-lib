# Semiabelian reduction passes from a group model to the Néron model: proof

The module `Langlands.AbelianScheme.SemiabelianModelNeronProof` proves the proposition
`Langlands.AbelianScheme.SemiabelianModelNeronStatement` (module
`Langlands.AbelianScheme.SemiabelianModelNeronStatement`, imported unchanged). The
exact-target theorem is `Langlands.AbelianScheme.semiabelianModelNeron`. The module also
proves three auxiliary results.

## Statement proved

For a discrete valuation ring `V` with fraction field `K`, an abelian variety `B` over `K` with
a Néron model `N`, and a smooth, separated, quasi-compact commutative group scheme `G` over
`Spec V` whose generic fibre is isomorphic to `B` as a commutative group scheme: if
`G.HasGeometricSemiabelianReduction`, then `N.HasGeometricSemiabelianReduction`. Both say
that the identity component of the fibre over the algebraic closure `k` of the residue field
of `V` has a split semiabelian presentation (an extension of an abelian variety by a split
torus). The module's theorem uses neither that `G` is quasi-compact nor any compatibility of
the given isomorphism with `N.genericIso`.

## Auxiliary results

### `Langlands.AbelianScheme.smoothOfRelativeDimension_of_genericIso`

Let `V` be a discrete valuation ring with fraction field `K` and `G` a commutative group scheme
over `Spec V`, smooth over `Spec V`, whose generic fibre is isomorphic to an abelian variety `B`
of dimension `d`. Then `G` is smooth of relative dimension `d` over `Spec V`.

Proof. `B` is connected (geometrically connected over `K`) and smooth, hence irreducible
(`Langlands.AlgebraicGeometry.irreducibleSpace_of_smooth_connected`). Every point of `G` over
the generic point of `Spec V` lies in the image of the generic fibre
(`Scheme.Pullback.range_fst` and
`Langlands.AlgebraicGeometry.ProperOfFibres.bot_mem_range_SpecMap_of_injective`), hence in the
image of `B`. Since `G` is flat over the domain `V`, its total space is irreducible
(`Langlands.AlgebraicGeometry.ProperOfFibres.irreducibleSpace_of_flat`), in particular
connected. So `G` is smooth of some relative dimension `m`
(`Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension`). By base change, so are the
generic fibre and `B`. At any point of `B` the local topological dimension equals both `m`
and `d` (`Langlands.AlgebraicGeometry.fieldSmooth_topologicalKrullDimAt`), so `m = d`.

### `Langlands.AbelianScheme.exists_prime_isUnit_natCast`

In a local ring `V`, some prime `ℓ` (namely `2` or `3`) is a unit. Either `-2` or `1 - (-2) = 3`
is a unit (`IsLocalRing.isUnit_or_isUnit_one_sub_self`).

## Proof of `semiabelianModelNeron`

Let `e : B ≅ G_K` be the given isomorphism, `JG ⟶ G_k` the identity component of the geometric
special fibre with split semiabelian presentation `PG`, `s = geometricSpecialPoint V` and
`j : Spec K ⟶ Spec V`.

1. *The homomorphism `F : G ⟶ N`.* The Néron mapping property of `N` extends the generic
   isomorphism `e⁻¹ ≫ N.genericIso` to a homomorphism `F : G ⟶ N.group` whose base change along
   `j` is that isomorphism
   (`Langlands.AbelianScheme.baseChange_map_surjective_of_neronModelPropertyBundle`).
2. *Trivial generic kernel.* For every scheme `T` over `Spec K` and every point `a` of `G` over
   `T` (viewed over `Spec V`) with `a ≫ F = 1`, `a = 1`. The point `a` corresponds to a point
   `b` of `G_K` over `T` under the multiplicative bijection `baseChangePointsEquiv j`, which is
   natural in homomorphisms (`baseChangePointsEquiv_comp`). Then `b` is killed by the base change
   of `F`, which is an isomorphism, so `b = 1` and `a = 1`.
3. *A prime.* `exists_prime_isUnit_natCast` gives a prime `ℓ` invertible in `V`, hence nonzero
   in `k`.
4. *Dimensions.* Let `d` be the dimension of `B`. `G` is smooth of relative dimension `d` by
   `smoothOfRelativeDimension_of_genericIso`, and so is `N.group`
   (`NeronModel.smoothOfRelativeDimension`). By base change along `s`, so are the geometric
   special fibres `G_k` and `N_k = N.geometricSpecialFibre`, and so is the open subgroup `JG`.
5. *The identity component of `N_k`.* `Langlands.GroupScheme.RelativeIdentityComponent.smoothExistence`
   gives a relative identity component `i : JN ⟶ N_k`, smooth with geometrically connected
   fibres. By `IsRelativeIdentityComponent.isClosedImmersion_of_field` from `RelativeIdentityComponentFiberComparison`, `i` is also a closed immersion. `N.group` is
   quasi-compact over `Spec V` (part of the Néron model property), so `N_k` and `JN` are
   quasi-compact over `Spec k`. `JN` is commutative because `i` is a monomorphism into the
   commutative `N_k`, connected, and smooth of relative dimension `d` as an open subscheme of
   `N_k`.
6. *The map of identity components.* The base change `F_k : G_k ⟶ N_k` restricts to a
   homomorphism `ψ : JG ⟶ JN` with `ψ ≫ i = (JG ⟶ G_k) ≫ F_k`
   (`IsRelativeIdentityComponent.exists_comp_eq`).
7. *Injectivity on `ℓ`-power torsion.* Let `x` be a `k`-point of `JG` with `x ^ (ℓ ^ n) = 1`
   and `x ≫ ψ = 1`. Its image `y` in `G_k` satisfies `y ^ (ℓ ^ n) = 1` and `y ≫ F_k = 1`. Under
   `baseChangePointsEquiv s`, `y` corresponds to a point `z` of `G` over `Spec k` (viewed over
   `Spec V`) with `z ^ (ℓ ^ n) = 1` and `z ≫ F = 1`. Since `ℓ ^ n` is a unit in `V` and step 2
   holds, `Langlands.GroupScheme.eq_one_of_pow_eq_one_of_comp_eq_one` (module
   `Langlands.GroupScheme.GenericKernelTorsionTriviality`, using that `G` is separated) gives
   `z = 1`. Hence `y = 1` and, as the inclusion of `JG` is a monomorphism, `x = 1`. By
   `Langlands.GroupScheme.Tate.PrimeAdic.rationalMap_injective_of_torsion`, the map of rational
   `ℓ`-adic Tate modules induced by `ψ` is injective.
8. *Conclusion.* `Langlands.AbelianScheme.nonempty_splitSemiabelianPresentation_of_tateInjective`
   (module `Langlands.AbelianScheme.TateInjectiveSplitSemiabelian`), applied to `ψ`, `PG` and
   the dimension `d` of `JG` and `JN`, gives a split semiabelian presentation of `JN`.
   Together with `i`, this is `N.HasGeometricSemiabelianReduction`.

## Relation to the sources

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §7.4, Proposition 3 (printed
pp. 182–183, PDF pp. 189–190), registered as `bosch-lutkebohmert-raynaud-1990-neron-models`.
For a smooth separated `R`-model `G` with semi-abelian reduction of an abelian variety with
Néron model `A`, the canonical morphism `G → A` is an open immersion and an isomorphism on
identity components. The statement proved here is the consequence that the identity
component of the geometric special fibre of `A` is semiabelian. The proof follows the source
in extending the generic isomorphism by the Néron mapping property and in showing injectivity
on `ℓ`-torsion of the special fibre. It differs in two places:

- The torsion injectivity is proved without passing to a strictly henselian base, by
  generization in the étale torsion scheme
  (`Langlands/GroupScheme/GenericKernelTorsionTriviality.md`).
- The conclusion comes from counting dimensions of rational Tate modules over `k`
  (`Langlands/AbelianScheme/TateInjectiveSplitSemiabelian.md`). The source instead shows that
  the map of special fibres has finite kernel, using the density of torsion points, and
  applies Zariski's Main Theorem.

The module does not prove that `G → A` is an open immersion or an isomorphism on identity
components.
