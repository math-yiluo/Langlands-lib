# Rational points and full torsion of the Picard group after a finite separable extension: proof

`Langlands.AbelianScheme.CurvePicardTorsionExtension.curvePicardTorsionExtension`
proves `Langlands.AbelianScheme.CurvePicardTorsionExtensionStatement`. Let
`c : C ⟶ Spec K` be a smooth proper geometrically connected curve of genus
`g = c.genus` over a field `K` and let `n` be a natural number with
`(n : K) ≠ 0`. The theorem produces a finite separable extension `L` of `K`
(an intermediate field of an algebraic closure `Ω` of `K`), an `L`-rational
point of `C_L = pullback c (Spec.algebraMap K L)` and an injective group
homomorphism `(ℤ/nℤ)^{2g} →* Pic(C_L)`. The proof works uniformly in the genus;
for `g = 0` the homomorphism has trivial source.

The route goes through the Jacobian of `C` over `K`: the `n`-torsion points of
the Jacobian become rational over a finite separable extension because the
`n`-torsion subgroup scheme is finite étale, and over a field where `C` has a
rational point the rational points of the Jacobian are the degree-zero classes
of the Picard group.

## Auxiliary results of the module

They lie, like the main theorem, in the namespace
`Langlands.AbelianScheme.CurvePicardTorsionExtension`.

- `exists_intermediateField_forall_algHom_mem` (algebra). Let `R` be a finite
  étale algebra over a field `K`, `Ω` a field extension of `K` and `L₀ ⊆ Ω` a
  finite separable intermediate field. Then some finite separable intermediate
  field `L ⊇ L₀` contains `φ r` for every `K`-algebra map `φ : R → Ω` and every
  `r ∈ R`. Proof: take `L = L₀ ⊔ K(S)`, where `S` is the set of images of the
  elements of a `K`-basis of `R` under all `K`-algebra maps `R → Ω`. This set is
  finite (a finite-dimensional algebra has finitely many `K`-algebra maps to a
  field). Its elements are integral, so `K(S)` is finite-dimensional. They are
  separable: `φ r` is the image of the class of `r` in the field
  `R / ker φ`, which is separable over `K` since `R` is étale. Every `φ r` lies
  in the `K`-span of the images of the basis, hence in `L`.

- `bijective_toSheafify_tensorUnit`. Let `X` be a smooth proper geometrically
  integral curve over a field `k` with a section `σ` of `X ⟶ Spec k`. Then the
  sheafification map from the degree-zero classes on `X ×_k k` (the base change
  along the unit object `𝟙_ (Over (Spec k))`) to `Pic^0_{X/k}(k)` is bijective.
  Proof: sheafification induces a morphism `β : Pic^0_{X/k} ⟶ Pic_{X/k}` of
  sheaves through which the map from degree-zero classes to `Pic_{X/k}`
  factors. It is locally injective, hence injective on sections. With the
  section, `ℒ ↦ (σ^* ℒ, [ℒ])` is a bijection `Pic(X_k) ≃ Pic(Spec k) × Pic_{X/k}(k)`
  (`AlgebraicGeometry.bijective_pic_split`, whose hypothesis on the
  pushforward of the structure sheaf is
  `AlgebraicGeometry.isIso_pushforwardUnitMap_pullback_snd_of_geometricallyIntegral`),
  and `Pic(Spec k)` is trivial. Injectivity follows. For surjectivity, a section
  `s` of `Pic^0_{X/k}` is fppf-locally the class of a degree-zero module, so
  `β s` has fibrewise degree zero
  (`AlgebraicGeometry.Scheme.exists_flat_mem_of_mem_fppfTopology_over`,
  `AlgebraicGeometry.picardDegree_map`). The class `ℒ` with
  `(σ^* ℒ, [ℒ]) = (1, β s)` therefore has degree zero, and the injectivity of
  `β` identifies its image with `s`. The argument is that of the package
  theorem `AlgebraicGeometry.exists_picardZero_equiv_picardFunctorDegree_zero`,
  written for a given section.

- `bijective_toSheafify_overMap`. Let `C` be a smooth proper geometrically
  integral curve over `k`, `K/k` a field extension and `σ` a `K`-rational point
  of `C_K = C ×_k K`. Then the sheafification map from the degree-zero classes
  on `C ×_k K` to `Pic^0_{C/k}(K)` is bijective; here `Spec K` is the
  `k`-scheme `(Over.map g).obj (𝟙_ _)` for `g : Spec K ⟶ Spec k`. Proof: `C_K`
  is a smooth proper geometrically integral curve over `K`, so
  `bijective_toSheafify_tensorUnit` applies to it. The base-change isomorphisms
  `AlgebraicGeometry.picardFunctorDegreeIsoOfIsPullback` and
  `AlgebraicGeometry.picardSubfunctorDegreeIsoOfIsPullback`, which commute with
  sheafification
  (`AlgebraicGeometry.whiskerLeft_toSheafify_picardFunctorDegreeIsoOfIsPullback_hom`),
  carry that bijection to the one claimed.

## The main theorem

1. *Geometric integrality.* A smooth morphism is geometrically reduced, and a
   smooth geometrically connected morphism is geometrically irreducible
   (`AlgebraicGeometry.GeometricallyIrreducible.of_smooth_of_geometricallyConnected`),
   so `c` is geometrically integral. The genus `c.genus` equals the arithmetic
   genus (`AlgebraicGeometry.Scheme.genus_eq_arithmeticGenus`).

2. *The Jacobian.* `AlgebraicGeometry.exists_commGrpObj_representableBy_picardFunctorDegree`,
   applied with the separable closure of `K`, gives a commutative group scheme
   `J₀` over `K` that represents `Pic^0_{C/K}` by some `e`, with the group law
   of `J₀` corresponding to the tensor product
   (`AlgebraicGeometry.IsPicardZeroMul`). Moreover `J₀` is proper, smooth of
   relative dimension `g` and geometrically integral. It is therefore an abelian
   variety (`AlgebraicGeometry.IsAbelianVariety`) of dimension `g`
   (`AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension`,
   `AlgebraicGeometry.IsAbelianVariety.topologicalKrullDim_eq`).

3. *Its `n`-torsion is finite étale.* Let `A = J₀[n]`
   (`AlgebraicGeometry.torsionSubgroupScheme J₀ n`). It is finite over `K`
   (`AlgebraicGeometry.isFinite_torsionSubgroupScheme`) and étale since `n` is
   prime to the characteristic (`AlgebraicGeometry.etale_torsionSubgroupScheme`).
   So `A` is affine and `Γ(A)` is a finite étale `K`-algebra.

4. *A separable closed point.* By
   `AlgebraicGeometry.Scheme.Hom.dense_setOf_isClosed_finite_isSeparable`, `C`
   has a closed point `x` whose residue field `κ(x)` is finite and separable
   over `K`. Choose a `K`-embedding `ι : κ(x) → Ω` into the algebraic closure
   `Ω = AlgebraicClosure K`.

5. *The field `L`.* `exists_intermediateField_forall_algHom_mem`, applied to
   `R = Γ(A)` and `L₀ = ι(κ(x))`, gives a finite separable intermediate field
   `L ⊆ Ω` containing `ι(κ(x))` and the images of all `K`-algebra maps
   `Γ(A) → Ω`.

6. *The rational point.* The composite `Spec L ⟶ Spec κ(x) ⟶ C` lies over `K`
   and, paired with the identity of `Spec L`, gives a section
   `σ : Spec L ⟶ C_L` of the projection `C_L ⟶ Spec L`.

7. *The `n`-torsion of `J₀` is rational over `L`.* Points of the affine
   `K`-scheme `A` with values in a field extension `F` of `K` are the
   `K`-algebra maps `Γ(A) → F` (`AlgebraicGeometry.Scheme.Hom.overHomEquivAlgHom`).
   Every `K`-algebra map `Γ(A) → Ω` takes values in `L`, so composing with
   `Spec Ω ⟶ Spec L` is a bijection `A(L) → A(Ω)`. Via
   `AlgebraicGeometry.torsionByPointsEquiv`, which identifies `A(T)` with the
   `n`-torsion of the group `J₀(T)`, this gives an additive isomorphism
   `J₀(L)[n] ≅ J₀(Ω)[n]`. By
   `AlgebraicGeometry.IsAbelianVariety.nonempty_addEquiv_torsionBy_points`,
   `J₀(Ω)[n] ≅ (ℤ/nℤ)^{2g}`.

8. *Points of the Jacobian and the Picard group of `C_L`.* Let `T` be `Spec L`
   as a `K`-scheme in the form `(Over.map (Spec L ⟶ Spec K)).obj (𝟙_ _)`, which is
   isomorphic to `Over.mk (Spec L ⟶ Spec K)`. Let
   `G = AlgebraicGeometry.picardSubgroupDegreeZero (C ↘ Spec K) T` be the
   subgroup of degree-zero classes of `Pic(C ×_K T)`. By
   `bijective_toSheafify_overMap` and the rational point `σ`, sheafification is
   a bijection `G ≃ Pic^0_{C/K}(T)`. Since the representation `e` respects the
   group laws, `AlgebraicGeometry.exists_mulEquiv_of_isPicardZeroMul` makes
   `G ≃* J₀(T)` a group isomorphism.

9. *The homomorphism.* The required map is the composite
   `(ℤ/nℤ)^{2g} ≅ J₀(Ω)[n] ≅ J₀(L)[n] ⊆ J₀(L) ≅ J₀(T) ≅ G ⊆ Pic(C ×_K T) ≅ Pic(C_L)`.
   The last isomorphism is pullback (`AlgebraicGeometry.Scheme.Pic.mapHom`)
   along the canonical isomorphism `C_L ≅ C ×_K T` of fibre products over
   equal morphisms. Each map is injective, so the composite is.

## Sources

The Stacks Project, chapter *Algebraic Curves* (tag 0BRV), version ed88ff78,
registered as `stacks-project-ed88ff78-algebraic-curves` (printed page = PDF
page), Lemma 17.2 (tag 0CDU, printed pp. 36–37), states the result for
`g ≥ 1`. Its proof first finds a rational point over a finite separable
extension: for `g ≥ 2` by Lemma 13.9 (tag 0CD4, printed p. 29), with a degree
bound; for `g = 1` by a closed point with separable residue field (Varieties,
Lemma 25.6). The proof then uses `Pic(X_{k̄})[n] ≅ (ℤ/nℤ)^{⊕2g}` (Lemma 17.1,
tag 0C1Z, printed p. 36, deduced there from `Pic^0_{X/k}` being a
`g`-dimensional abelian variety) and takes the fixed field of the kernel of the
continuous Galois action on `Pic(X_{k^{sep}})[n]`.

The Lean proof differs from this route in two ways. It uses the closed point
with separable residue field for every genus, since the Lean statement
asks for no degree bound. This is the Stacks Project, chapter *Varieties*,
Lemma 33.25.6 (tag 056U): a scheme smooth over a field has a dense set of
closed points with finite separable residue fields. The registered snapshot is
`stacks-schemes-smooth-over-fields-04qm-2026-11-03`, file `056U.html`. Instead of the Galois action, the Lean proof
works with the finite étale `n`-torsion subgroup scheme `J₀[n]` of the
Jacobian: all its geometric points are defined over the finite separable field
generated by the images of `Γ(J₀[n])` in `Ω`. The comparison with the Picard
group goes through the Jacobian's rational points over a field where `C` has a
rational point. This replaces the identification of `Pic^0(X)` with the
`k`-points of `Pic^0_{X/k}` used in the proof of Lemma 17.1.

The theorem gives an injective homomorphism into `Pic(C_L)`, as the statement
asks; the module does not prove that its image is all of `Pic(C_L)[n]`.
