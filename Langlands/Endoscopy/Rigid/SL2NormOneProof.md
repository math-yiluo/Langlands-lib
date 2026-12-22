# `H¹(u → W, μ₂ → E¹)` has four elements

Module: `Langlands.Endoscopy.Rigid.SL2NormOneProof`.

The theorem `Langlands.Endoscopy.Rigid.SL2.normOneRigidH1` proves
`Langlands.Endoscopy.Rigid.SL2.NormOneRigidH1Statement` of
`Langlands/Endoscopy/Rigid/SL2FactorStatement.lean`. Let `F` be a field of characteristic `0`
with separable closure `K`, `E/F` an extension of degree `2`, `W` a canonical extension and
`iotaT` a family with `IsKalethaTorusFamily`. Let `X : TorusObject F` with `X.IsValid K`,
`X.S ≅ E¹` (`WeilGm.normOneCommGroupScheme (CommRingCat.of F) E`) and
`Nat.card (pointSubgroup K X.z) = 2`. Then `SchemeRigidH1 W X.z` has four elements. This is the
case `G = SL₂`, `Z = μ₂`, `S = E¹` of T. Kaletha, *Rigid inner forms of real and p-adic groups*,
Ann. of Math. 184 (2016) (source id `kaletha-rigid-inner-forms-2016`), Theorem 4.8, where
`Ȳ_{+,tor} = ½ℤ/2ℤ` is cyclic of order `4` (§5.4, printed pp. 609–610).

## Proof

`iotaT X hX` is an equivalence `YbarPlusTor X.q ≃ SchemeRigidH1 W X.z` (`TorusFamily`), so the
goal becomes `Nat.card (YbarPlusTor X.q) = 4`, where `YbarPlusTor X.q` is the torsion of
`Ȳ / augmentationImage X.q` with `Y = Ylat F K X.S` and `Ȳ = Ylat F K X.Sbar`. Only the
equivalence is used; the other properties of `IsKalethaTorusFamily` are not needed.

1. **Field facts.** `K` is separably closed (`IsSepClosure.sep_closed`) and of characteristic
   `0`. `E/F` is separable, every minimal polynomial of an element of `E` splits in `K`
   (`IsSepClosed.splits_codomain`), and `AlgHom.card_of_splits` gives two `F`-embeddings
   `E → K`.
2. **`Y ≅ ℤ`.** `Y` is identified with the cocharacters of `E¹_K` (`cocharacterLattice.congr`
   of the base change of `X.S ≅ E¹`), then with the sum-zero vectors of `ℤ^{E → K}`
   (`WeilGm.normOneSeparableEmbeddingCocharacterEquiv`), and these form a copy of `ℤ` when the
   index set has two elements (`sumZeroAddEquivInt`). Let `y₀` be the generator.
3. **The Galois action on `Y`.** `rep_pm_one`: on a lattice isomorphic to `ℤ` every element of a
   group acts by `1` or by `-1` (the two integers `a` and `b` by which `σ` and `σ⁻¹` multiply
   satisfy `ab = 1`). Some `σ₀` moves `y₀`: otherwise the image of `y₀` in the cocharacters of
   `E¹_K` would be fixed by `Γ`
   (`cocharacterLattice.galoisRepresentation_postcompose`), hence `0` by
   `WeilGm.normOneGaloisFixedLattices` (no nonzero fixed cocharacter of `E¹`), while `y₀ ≠ 0`.
4. **Equivariance.** `latticeMap X.q` is postcomposition with the base change of `q`, so it
   commutes with the Galois actions (`cocharacterLattice.galoisRepresentation_postcompose`).
5. **Points of `S`.** `S` and `S̄` split over `K`
   (`AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure`).
   `cocharacterEvalHom_bijective`: for a generator `y₀` of a cocharacter lattice `≅ ℤ`, the
   evaluation `x ↦ y₀(x)`, `Kˣ → S(K)` (`cocharacterEvalHom`), is bijective. It is the composite
   of `Kˣ ≅ Kˣ ⊗ ℤ ≅ Kˣ ⊗ Y` (`TensorProduct.rid`, the generator) with the tensor-point
   equivalence `TorusPointsTensorGalois.coefficientPointEquiv` of a split torus.
6. **Points of `S̄`.** `exists_split_coordinates`: for a torus split over `K` there are a finite
   set `J`, an isomorphism `c : Ȳ ≅ ℤ^J` and a bijection `Ψ : S̄(K) ≅ (Kˣ)^J` with
   `Ψ(ν(x)) = (x ^ c(ν)_j)_j`. They come from a splitting `S̄_K ≅ 𝔾_m^J`
   (`TorusPointsTensor.latticeCongr`, `TorusPointsTensor.latticeCoordinates`), the tensor-point
   equivalence and `TensorProduct.piScalarRight`.
7. **`q` on points.** Set `n = c(q y₀) ∈ ℤ^J`. By `cocharacterEvalHom_map`, `q(y₀(x)) = (q y₀)(x)`,
   so under steps 5 and 6 the map `q : S(K) → S̄(K)` becomes `x ↦ (x ^ n_j)_j`. `X.IsValid K` says
   that `q` is surjective on `K`-points with kernel `pointSubgroup K X.z`, the image of `Z(K)`,
   which has two elements by hypothesis. So `x ↦ (x ^ n_j)_j` is
   surjective from `Kˣ` onto `(Kˣ)^J` and its kernel has two elements.
8. **Rank and degree.** `units_pow_unique_index`: if `K` is separably closed of characteristic
   `0`, and `x ↦ (x ^ n_j)_j` is surjective with kernel of order `2`, then `J` has exactly one
   element `j₀` and `n_{j₀} = ±2`. The proof:
   * `n_j ≠ 0`, since `2` is no root of unity (`two_zpow_ne_one`);
   * `J` is nonempty, since the kernel would otherwise be all of the infinite group `Kˣ`
     (`infinite_units`);
   * two indices `j ≠ j₀` are impossible: an `x` with `x ^ n_{j₀} = 1` and `x ^ n_j = 2` would
     give `2 ^ n_{j₀} = 1`;
   * the kernel is `μ_{|n_{j₀}|}(K)`, which has `|n_{j₀}|` elements
     (`HasEnoughRootsOfUnity.natCard_rootsOfUnity`).

   Composing `c` with evaluation at `j₀`, and with a sign if needed, gives `c' : Ȳ ≅ ℤ` with
   `c'(q y₀) = 2`.
9. **`I Y = 4 Ȳ`.** `augmentation_span_eq`: by step 3, `σ(q y) - q y = q(σ y - y)` is `0` or
   `-2 q y`, and `c'(q y) = 2 e(y)` for the coordinate `e : Y ≅ ℤ` of step 2. So every generator
   of `augmentationImage X.q` lies in the span of `c'⁻¹(4)`. Conversely
   `c'⁻¹(4) = -(σ₀(q y₀) - q y₀)`, because `σ₀ y₀ = -y₀`.
10. **Count.** `card_torsion_quotient_span_four`: for `M ≅ ℤ` the quotient
    `M / ⟨c⁻¹(4)⟩` is all torsion and is isomorphic to `ZMod 4` (via
    `LinearMap.quotKerEquivOfSurjective`), so its torsion has four elements;
    `card_torsion_quotient_of_eq` applies it to `augmentationImage X.q`.

The helper results are stated in the namespace
`Langlands.Endoscopy.Rigid.SL2.NormOneRigidH1`. The results about `Kˣ` and about lattices
(`zpow_eq_one_iff_pow_natAbs`, `two_zpow_ne_one`, `infinite_units`, `units_pow_unique_index`,
`card_torsion_quotient_span_four`, `card_torsion_quotient_of_eq`, `rep_pm_one`,
`augmentation_span_eq`, `sum_fin_two_equiv`, `sumZeroAddEquivInt`) do not mention group schemes.
