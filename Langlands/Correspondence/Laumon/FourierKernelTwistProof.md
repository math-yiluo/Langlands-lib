# Proof of the kernel twist on the affine line

Module `Langlands.Correspondence.Laumon.FourierKernelTwistProof`.

`fourierKernelTwist` proves `FourierKernelTwistStatement` (module
`Langlands.Correspondence.Laumon.FourierRankComparisons`) in every universe `u`. For a finite
field `k`, a prime `ℓ ≠ char k`, an additive character `ψ`, `a ∈ k`, the fibre kernel
`L = Lψ(a x) = fourierFibreKernel k ℓ ψ a` and a bounded constructible complex `K` on the affine
line `A = (fourierLine k).left`:

1. `r(K ⊗ L) = r(K)` (`genericRank`);
2. `a_z(K ⊗ L) = a_z(K)` (`totalConductor`) at every closed point `z` of `A`;
3. for every `n`, the local monodromy at `∞` of `𝓗ⁿ(K ⊗ L)` is equivalent to
   `infinityTwistedMonodromy k ℓ K n ψ a`, the tensor product of the local monodromies at `∞`
   of `𝓗ⁿK` and `𝓗⁰L`.

This is the step in G. Laumon, *Transformation de Fourier, constantes d'équations
fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987), proof of Proposition
(2.3.1.1), pp. 158–159, where the Euler–Poincaré formula (2.2.1.2) is applied to `K ⊗ Lψ(x s')`
and the result is written with the local terms of `K`.

## Proof

Let `B₀ = Lψ(a x)` be the Artin–Schreier sheaf of `a x` on `A`, a module object over `ℚ̄_ℓ`.
`E = adicSheafEquivCondensedMod ℓ A` is the equivalence between `ℓ`-adic sheaves and such module
objects. The module `Langlands.Correspondence.Laumon.FourierKernelLine` supplies:

* `L ≅ B₀[0]` (`nonempty_fourierFibreKernel_obj_iso_fourierLine`) and `𝓗⁰L ≅ E⁻¹B₀`
  (`nonempty_curveCohomologySheaf_fourierFibreKernel_zero_iso`);
* `B₀` is flat (`condensedArtinSchreierSheafOf_flat`), `E⁻¹B₀` is lisse
  (`isAdicLisseSheaf_condensedArtinSchreierSheafOf`), its stalks at points with values in
  algebraically closed fields are lines
  (`finrank_geometricStalkFunctor_condensedArtinSchreierSheafOf`), and `t^*B₀ ≅ 𝟙` at every such
  point `t` (`nonempty_upperStar_condensedArtinSchreierSheafOf_iso_unit`).

The module `Langlands.Correspondence.Laumon.CohomologySheafTensorFlat` gives, for flat `B₀`
with `L ≅ B₀[0]`:

* `𝓗ⁱ(K ⊗ L) ≅ 𝓗ⁱK ⊗ E⁻¹B₀` for every `i` (`nonempty_curveCohomologySheaf_tensor_iso`);
* `𝓗ⁱ(K ⊗ L)` and `𝓗ⁱK` have the same stalk dimension at every point `t` with `t^*B₀ ≅ 𝟙`
  (`geometricStalkDimension_curveCohomologySheaf_tensor`).

So for every `i`, `𝓗ⁱ(K ⊗ L)` and `𝓗ⁱK` have the same stalk dimension at every point with values
in an algebraically closed field. From this:

1. The generic rank is the alternating sum of the dimensions of the generic stalks. These are
   stalk dimensions at the generic geometric point
   (`genericStalk_finrank_eq`, module `LisseStalkDimension`), so `r(K ⊗ L) = r(K)`.
2. `a_z(K) = r(K) + s_z(K) − r_z(K)`, where `s_z` is the Swan term `localSwanTerm` and `r_z` the
   stalk rank `stalkRank`. Each term is unchanged:
   * `r_z`: the stalk dimension at a closed point `z` is a stalk dimension at a geometric point
     over `z` (`stalkDimension_eq_geometricStalkDimension`, module `StalkDimensionBaseChange`,
     at `geometricFiberPointOfFinitePoint`).
   * `s_z`: apply `localSwanTerm_eq_of_iso_tensor_line` (module `TensorLineMonodromy`) with the
     lisse sheaf `𝓛 = E⁻¹B₀` of rank one. The point `z` is closed
     (`isClosed_singleton_of_mem_finitePoints`, module `CurvePerverseLocalTerms`). The affine
     line is smooth of relative dimension `1` over `k`
     (`AffineSpace.smoothOfRelativeDimension_over`). It is a Noetherian space, being locally
     Noetherian and quasi-compact as it is of finite type over `k`.
3. `𝓗ⁿ(K ⊗ L) ≅ 𝓗ⁿK ⊗ E⁻¹B₀ ≅ 𝓗ⁿK ⊗ 𝓗⁰L`. Then `infinityMonodromy_equiv_tprod_of_iso`
   (module `TensorLineMonodromy`) gives the equivalence with the tensor product of the local
   monodromies, which is `infinityTwistedMonodromy k ℓ K n ψ a` by definition.

## Declarations used

The module declares only `fourierKernelTwist`. It imports `FourierKernelLine`,
`TensorLineMonodromy`, `CohomologySheafTensorFlat` and `CurvePerverseLocalTerms`. The theorem
depends only on `propext`, `Classical.choice` and `Quot.sound`.
