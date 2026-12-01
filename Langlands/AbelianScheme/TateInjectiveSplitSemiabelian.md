# Semiabelian structure detected by an injective map of rational Tate modules

The module `Langlands.AbelianScheme.TateInjectiveSplitSemiabelian` proves the step over an
algebraically closed field `k` used by
`Langlands/AbelianScheme/SemiabelianModelNeronProof.lean`. Let `ℓ` be a prime invertible in
`k`. Let `J` be an extension of an abelian variety by a split torus, and `J'` a smooth,
quasi-compact, connected commutative group scheme over `k` of the same dimension. If a
homomorphism `J ⟶ J'` is injective on rational `ℓ`-adic Tate modules, then `J'` is also an
extension of an abelian variety by a split torus. The module also proves two auxiliary
results.

## Results

### `Langlands.GroupScheme.Tate.PrimeAdic.rationalMap_injective_of_torsion`

Let `S` be a scheme, `G` and `H` commutative group objects in `Over S`, `f : G ⟶ H` a
homomorphism, `T` an object of `Over S` and `p` a prime. Assume that for every `n` and every
point `x : T ⟶ G.X` with `x ^ (p ^ n) = 1` and `x ≫ f = 1`, `x = 1`. Then the map
`rationalMap T p f` of rational `p`-adic Tate modules over `T`
(`Langlands/AbelianScheme/Tate/PrimeAdic.lean`) is injective.

Proof. The hypothesis says that each level map `levelMap T f (p ^ n)` on `p ^ n`-torsion
points has trivial kernel (`mem_levelGroup`). A point of the integral Tate module is
determined by its levels (`evaluation`), so the integral map `map T p f` is injective. The
rational map is its base change `LinearMap.baseChange ℚ_[p]`, which is `lTensor` with the flat
`ℤ_[p]`-module `ℚ_[p]`, so it is injective by `Module.Flat.lTensor_preserves_injective_linearMap`.

### `Langlands.AbelianScheme.eq_one_of_smooth_connected_affine_of_proper`

Let `k` be a field, `H` a group scheme over `Spec k`, smooth and affine with connected total
space, and `P` a commutative group scheme over `Spec k`, proper over `Spec k`. Then every
homomorphism `f : H ⟶ P` is trivial. For instance, a torus has only the trivial homomorphism
to an abelian variety.

Proof.

1. The kernel of `f` is a closed (`kernelι_isClosedImmersion`) normal
   (`Langlands.GroupScheme.HopfPrimitive.isNormal_range_kernelι`) subgroup of `H`. So
   `Langlands.GroupScheme.normalSubgroupQuotientExistence` gives an fppf quotient
   `π : H ⟶ I` by it, with `I` affine and locally of finite type over `Spec k`.
2. `f` factors as `π ≫ j` with `j : I ⟶ P` a monomorphism
   (`FppfKernelFactorization.factor`, `fac`, `mono_factor`). A monomorphism of separated group
   schemes of finite type over a field is a closed immersion
   (`Langlands.GroupScheme.finiteTypeMonomorphism`; `I` is affine and `P` proper over
   `Spec k`), so `I` is proper over `Spec k`.
3. `I` is smooth (the target of an fppf quotient of a smooth group) and connected (the
   image of the connected `H` under the surjection `π`), hence geometrically connected
   (`Langlands.GroupScheme.geometricallyConnected_of_connected`). Its structure morphism is an
   isomorphism on global sections by
   `Langlands.AlgebraicGeometry.fieldSmoothProperConnectedGlobalFunctions`. Because `I` is
   affine, the structure morphism is isomorphic to `Spec` of that map
   (`arrowIsoSpecΓOfIsAffine`), so it is an isomorphism.
4. Since `I` is a point over `Spec k`, `π` is the trivial homomorphism, and so is
   `f = π ≫ j`.

### `Langlands.AbelianScheme.nonempty_splitSemiabelianPresentation_of_tateInjective`

Let `k` be an algebraically closed field and `ℓ` a prime with `(ℓ : k) ≠ 0`. Let `J` and `J'`
be commutative group schemes over `Spec k` such that

- `J` is smooth of relative dimension `d` and has a split semiabelian presentation
  `P : SplitSemiabelianPresentation J` (an abelian variety quotient whose kernel is the split
  torus of rank `P.torusRank`, `Langlands/AbelianScheme/PotentialSemistableReductionStatement.lean`);
- `J'` is smooth of relative dimension `d`, quasi-compact over `Spec k`, with connected total
  space.

Let `ψ : J ⟶ J'` be a homomorphism whose map of rational `ℓ`-adic Tate modules at the
`k`-points, `rationalMap (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom ψ)`, is injective. Then
`J'` has a split semiabelian presentation.

Proof. Write `μ = P.torusRank` and `D` for the dimension of the rational Tate module `V(J')`
of `J'`.

1. *Chevalley quotient of `J'`.* `Langlands.AbelianScheme.commutativeChevalley` gives an abelian
   variety `B'` and a smooth surjective homomorphism `q : J' ⟶ B'` whose kernel is smooth,
   affine and connected. Let `a` be the dimension of `B'`
   (`exists_hasRelativeDimension_of_field`).
2. *Upper bound.* `Langlands.AbelianScheme.commutativeChevalleyTateRank` gives `D ≤ d + a`, and
   if `D = d + a` the kernel of `q` is a torus.
3. *First lower bound.* `Langlands.AbelianScheme.splitSemiabelianTateRank` gives
   `dim V(J) + μ = 2d`. Since `V(ψ)` is injective, `D ≥ dim V(J) = 2d − μ`.
4. *Second lower bound.* `V(q) : V(J') → V(B')` is surjective: the integral map is surjective
   by `Langlands.AbelianScheme.chevalleyQuotientTateSurjective`, and base change preserves
   surjectivity. `dim V(B') = 2a` by
   `Langlands.AbelianScheme.Tate.PrimeAdic.geometricPrimeAdicRank`. So
   `D = 2a + dim ker V(q)` by rank–nullity. Let `t` be the composite of the isomorphism from the
   split torus `𝔾_m^μ` onto the kernel of the quotient map of `P`
   (`SplitSemiabelianTateRank.kernelGrpIso`), the kernel inclusion into `J`, and `ψ`. Then
   - `V(t)` is injective. The first two maps form a monomorphism, so their Tate map is
     injective (`rationalMap_injective_of_mono`), and `V(ψ)` is injective
     (`rationalMap_comp`).
   - `t ≫ q = 1` by `eq_one_of_smooth_connected_affine_of_proper`, because the split torus is
     smooth, affine and connected (`smooth_splitTorus`, `isAffineHom_splitTorus_spec`) and
     `B'` is proper. Hence `V(t)` lands in `ker V(q)` (`rationalMap_comp`, `rationalMap_one`).

   `V(𝔾_m^μ)` contains `μ` linearly independent vectors
   (`exists_linearIndependent_rational_splitTorus`). Their images under the injective map
   `V(t)`, restricted to `ker V(q)`, are linearly independent. So
   `dim ker V(q) ≥ μ` and `D ≥ 2a + μ`.
5. *Conclusion.* Adding the lower bounds, `2D ≥ 2d + 2a`, so `D = d + a` by step 2. The kernel of
   `q` is therefore a torus, and `SplitSemiabelianPresentation.ofTorusKernel` turns `q` into a
   split semiabelian presentation of `J'`.

## Relation to the sources

The theorem replaces the final step of the proof of Bosch, Lütkebohmert and Raynaud,
*Néron Models* (1990), §7.4, Proposition 3 (printed p. 183, PDF p. 190), registered as
`bosch-lutkebohmert-raynaud-1990-neron-models`. There, since prime-to-`p` torsion points are
dense in every connected subgroup of the semiabelian special fibre `G_k` (with `k` separably
closed), injectivity on that torsion makes the kernel of `G_k → A_k` finite. The morphism is
then quasi-finite, and by dimension and Zariski's Main Theorem the map of identity components
is an isomorphism. The theorem here concludes only that the target is semiabelian, and
derives it from the dimension count of rational Tate modules above. The count replaces the
density of torsion points and BLR's direct application of Zariski's Main Theorem to
`G⁰ → A⁰`. It does not avoid Zariski's Main Theorem altogether.
`eq_one_of_smooth_connected_affine_of_proper`, used in step 4, calls
`Langlands.GroupScheme.finiteTypeMonomorphism`. That proof concludes with Mathlib's
`IsClosedImmersion.iff_isProper_and_mono`, which rests on the finiteness of proper locally
quasi-finite morphisms in `Mathlib/AlgebraicGeometry/ZariskisMainTheorem.lean`.
