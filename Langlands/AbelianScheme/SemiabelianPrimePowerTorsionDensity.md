# Density of prime-power torsion in a split semiabelian group

The module `Langlands.AbelianScheme.SemiabelianPrimePowerTorsionDensity` proves that, over an
algebraically closed field `k` and for a prime `ℓ` invertible in `k`, the `ℓ`-power torsion
`k`-points are dense in a commutative group scheme which is an extension of an abelian variety
by a split torus. All declarations are in the namespace
`Langlands.AbelianScheme.SemiabelianPrimePowerTorsion`; the torsion locus is
`Langlands.GroupScheme.PrimePowerTorsionLocus.torsionLocus`.

## Main result

```lean
theorem dense_torsionLocus (P : SplitSemiabelianPresentation G) (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : (ℓ : k) ≠ 0) : Dense (torsionLocus G.toGrp ℓ)
```

Here `G : CommGroupScheme (Spec (CommRingCat.of k))`, `k` is algebraically closed, and
`P : SplitSemiabelianPresentation G` (from
`Langlands/AbelianScheme/PotentialSemistableReductionStatement.lean`) presents `G` through a
smooth surjective homomorphism `q` onto an abelian scheme `B = P.quotient` whose
scheme-theoretic kernel is isomorphic to a split torus `T`. This fixed-prime result supplies
the density input for the finite-kernel criterion
`Langlands.AbelianScheme.SemiabelianTorsionImageFiniteKernelStatement`. The proof of that
criterion follows Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §7.4, proof of
Proposition 3 (printed p. 183). There, for a group scheme with semi-abelian reduction over a
discrete valuation ring with separably closed residue field, the residue-field points of the
special fibre of finite order not divisible by the residue characteristic are dense in each
connected subgroup of the special fibre. The result here, for the powers of a single prime `ℓ`
over an algebraically closed field, is a variant of that density statement.

## Proof

Let `Z` be the closure of `torsionLocus G.toGrp ℓ`.

- `torsionLocus_eq_locus`: for an abelian scheme the torsion locus is, by definition, the set
  `Tate.PrimePowerTorsion.locus`, which is dense by
  `Tate.PrimePowerTorsion.dense_locus_of_ne_zero`.
- `smooth_hom`: `G` is smooth over `k`, as the composite of the smooth map `q` and the smooth
  structure map of `B`.
- `range_kernelι_subset_closure`: the torus `T` lies in `Z`. The torsion locus of the split
  torus is dense (`dense_torsionLocus_splitTorus`), hence so is that of the kernel of `q`,
  through the isomorphism `SplitSemiabelianTateRank.kernelGrpIso`; and the inclusion of the
  kernel maps the closure of its torsion locus into `Z`.
- `mem_closure_of_isClosed`: a closed point `y` of `G` with `q y` in the torsion locus of `B`
  lies in `Z`. Let `g` be the `k`-point at `y` (`pointOfClosedPoint`) and `b` an `ℓ^n`-torsion
  `k`-point of `B` at `q y`; then `g ≫ q = b` (`ext_of_apply_closedPoint_eq`), so `g^(ℓ^n)` is a
  `k`-point of the kernel. The kernel points are `ℓ^n`-divisible
  (`SplitSemiabelianTateRank.kernel_pow_surjective`), say `g^(ℓ^n) = s^(ℓ^n)` with `s` in `T`.
  Then `g' = g s⁻¹` is killed by `ℓ^n`, and `y` is the point of `s * g'`, the right translate
  by `g'` of a point of `T ⊆ Z`; it lies in `Z` by `mulRight_mapsTo_closure`.
- `dense_torsionLocus`: suppose `Z` is not everything. Its complement `W` is open and nonempty,
  and `q` is an open map (smooth, hence flat and locally of finite presentation, hence
  universally open: `UniversallyOpen.of_flat`). The open set `q(W)` meets the dense torsion
  locus of `B` at the point `b` of an `ℓ`-power torsion `k`-point; `b` is a closed point. The
  set `W ∩ q⁻¹(b)` is nonempty and locally closed, and `G` is a Jacobson space (locally of finite
  type over a field), so it contains a closed point `y` (`nonempty_inter_closedPoints`). By the
  previous step `y ∈ Z`, contradicting `y ∈ W`.
