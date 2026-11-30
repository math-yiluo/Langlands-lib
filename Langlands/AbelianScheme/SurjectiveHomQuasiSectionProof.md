# Surjective homomorphisms of abelian varieties have quasi-sections: proof

`Langlands.AbelianScheme.surjectiveHomQuasiSection` proves
`Langlands.AbelianScheme.SurjectiveHomQuasiSectionStatement.{u}` from the module
`Langlands.AbelianScheme.SurjectiveHomQuasiSectionStatement`:

```lean
theorem surjectiveHomQuasiSection : SurjectiveHomQuasiSectionStatement.{u}
```

So: let `k` be any field and `f : A ⟶ B` a homomorphism of abelian schemes over `Spec k`
with `Surjective (hom f)`. Then some `g : B ⟶ A` and some natural number `n > 0` satisfy
`g ≫ f = n • 𝟙 B`. No hypothesis on `k` is used: it may have any characteristic and need
not be perfect.

## Route

The statement's Markdown derives the result from the semisimplicity of the isogeny
category (Conrad, *Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*, 2006,
registered as `conrad-2006-chow-kk-image-trace-lang-neron`, Corollary 3.20). The Lean proof
takes a different route and never builds abelian subvarieties or complements. It uses
polarizations and duals, the idea behind J. S. Milne, *Abelian Varieties* (1986, author
revision of January 2, 2022, registered as `milne-abelian-varieties-1986-author-2022`),
§12, Proposition 12.1 and its proof (PDF p. 19). There a complement of an abelian
subvariety is obtained from the kernel of `A → A^∨ → B^∨`. Here the dual composite is used
directly. Write `A^∨`, `B^∨` for the dual abelian schemes, `λ_A : A ⟶ A^∨` and
`λ_B : B ⟶ B^∨` for Mumford homomorphisms of ample line bundles, and `f^∨ : B^∨ ⟶ A^∨` for
the dual of `f`. The proof shows:

1. `λ_A` is an isogeny, so some `ψ : A^∨ ⟶ A` and `n > 0` satisfy `ψ ≫ λ_A = n • 𝟙`.
2. `φ := λ_B ≫ f^∨ : B ⟶ A^∨` has finite scheme kernel. This step uses that `f` is
   surjective.
3. The endomorphism `(φ ≫ ψ) ≫ f` of `B` has finite scheme kernel.
4. An endomorphism of `B` with finite kernel is an isogeny and has a quasi-inverse `d`.
   Then `g := d ≫ φ ≫ ψ` works.

Steps 2 and 3 are the same argument, which the proof calls the antidiagonal argument. It
starts from a point `x : T ⟶ A` with `T` proper over `k`, and from the information that
the line-bundle class classified by `x ≫ λ` becomes trivial along the section
`t ↦ (t, -x t)` of `T ×_k A → T`. Over a field this restriction equals
`-(x^*[L] + (-x)^*[L])`, the negative of the class of `x^*(L ⊗ (-1)^*L)`. The bundle
`L ⊗ (-1)^*L` is ample, so `x` has finite image by
`Langlands.AlgebraicGeometry.Picard.finite_range_of_ample_pullback_trivial`. The same
idea, applied to `λ_A` alone, is the Library's proof that the kernel of a Mumford map of
an ample bundle is finite (`AmpleMumfordIsogeny.isFinite_kernel`).

## Declarations

All auxiliary declarations are in the namespace
`Langlands.AbelianScheme.SurjectiveHomQuasiSection`. The final theorem is in
`Langlands.AbelianScheme`.

### Dual data and Mumford data

- `prerequisites : Rosati.Prerequisites.{u}` collects the nine tensor and Picard inputs of
  the dual abelian scheme from their Library proofs: `pullbackTensorComparisonIsIso`,
  `pullbackTensorComposition`, `pullbackTensorUnitCoherence`,
  `explicitPullbackTensorAssociativity`, `tensorMonoidalLeftUnitorComparison`,
  `pullbackTensorSymmetry`, `picardZeroPullback`, `mumfordBundlePicardZero` and
  `picardZeroUniversalBaseChange`.
- `dualData A : Rosati.DualData A`, for an abelian scheme `A` over a field: the dual scheme
  with its geometry, the inverse of the Poincaré bundle and its evaluation, all taken from
  `PolarizedFiniteLevel.DualWitness.ofQuasiSeparated A`.
- The structure `MumfordData P A` holds an ample line bundle `L` on `A` and the
  normalization data that define its Mumford map:
  - a line bundle `B` on the base with `e^*L ⊗ B ≅ O`;
  - an inverse `M` of the normalized bundle, with its evaluation isomorphism.

  `MumfordData.map d W` is the Mumford map `mumfordSchemeMapOfLineBundle` as a morphism
  `A.X ⟶ (W.dual P).X`. `MumfordData.hom d W : A ⟶ W.dual P` is the same map as a
  homomorphism, built with `mumfordHomOfLineBundle` and
  `relativeMumfordSchemeMapHomomorphism`. By `MumfordData.groupHom_hom` the underlying
  morphism of `hom` is `map`, by `rfl`.
- `nonempty_mumfordData P A`: every abelian scheme over a field has Mumford data. The
  ample bundle comes from `GroupScheme.fieldAmpleExistence`. The bundle `B` is the tensor
  inverse of `e^*L`, and `M` is the tensor inverse of the normalized bundle.
- `MumfordData.isIsogeny P d W`: over any field, `groupHom (d.hom W)` is an isogeny. Its
  scheme kernel is finite by `AmpleMumfordIsogeny.isFinite_kernel`. The map is therefore
  finite by `GroupScheme.HomIsogeny.isFinite_of_finite_kernel`, and surjective by
  `fieldFiniteMumfordMapSurjective`. Finally
  `GroupScheme.HomIsogeny.isIsogeny_of_finite_kernel_of_surjective_of_field` (module
  `Langlands.GroupScheme.FieldFiniteKernelHomIsogeny`) gives flatness.

### The antidiagonal argument

- `finite_range_of_pullback_negSection_eq_zero P W d x h`: let `T` be proper over the field
  and `x : T ⟶ A.X`. Suppose the class `pointClass P A W (x ≫ d.map W)` pulls back to zero
  along `negSection A x`, the section `t ↦ (t, -x t)`. Then `Set.range x.left` is finite.
  By `MumfordPicardClass.pullback_negSection_pointClass_mumford` the hypothesis says that
  `x^*[L] + (x⁻¹)^*[L] = 0`. Write `ι` for the inversion of `A` and
  `L' := L ⊗ ι^*L`. Then `x^*[L'] = 0`, because `(x⁻¹).left = x.left ≫ ι`. The bundle `L'`
  is ample: `ι^*L` is ample by `closedImmersionPullbackAmple`, since `ι` is an
  isomorphism and hence a closed immersion, and a tensor product of ample bundles is ample
  by `ampleTensor`. Finally
  `finite_range_of_ample_pullback_trivial` applies to `x.left` and `L'`.

### Finiteness lemmas

- `isFinite_of_finite_univ p`: a proper morphism whose source has finitely many points is
  finite. Its fibres are finite, so it is locally quasi-finite by
  `LocallyQuasiFinite.of_finite_preimage_singleton`, and Mathlib's
  `IsFinite.of_isProper_of_locallyQuasiFinite` (Zariski's main theorem) applies.
- `isFinite_of_injective_of_finite_range p c hc hr`: a proper morphism `p` is finite if its
  source maps injectively, by some morphism `c`, onto a finite set.
- `isProper_kernel g` (an instance): the scheme kernel of a homomorphism of abelian
  schemes over a field is proper over the field. The inclusion of the kernel is a closed
  immersion (`GroupScheme.kernelι_isClosedImmersion`).
- `kernelι_comp g`: the inclusion of the kernel, composed with `g`, is the unit point `1`.

### The dual map

- `dualMap P WA WB f : WB.dual P ⟶ WA.dual P` is the dual homomorphism
  `dualAbelianSchemeMapFromEvaluation` of `f : A ⟶ B`. By `groupHom_dualMap` its
  underlying morphism is `dualSchemeMap homPicardZeroPullback f`, by `rfl`.

### Step 2: `λ_B ≫ f^∨` has finite kernel

`isFinite_kernel_dual_comp P WA WB dB f hf`: if `hom f` is surjective, the scheme kernel
of `φ := dB.hom WB ≫ dualMap P WA WB f` is finite over the field.

Let `y : Y ⟶ B` be the inclusion of the kernel `Y` of `φ`, so `y ≫ φ = 1`. The morphism
`hom f` is proper, because `A` is proper and `B` is separated. Form the fibre product
`V = A ×_B Y` of `hom f` and `y` with projections `j : V ⟶ A` and `q : V ⟶ Y`. Let `T` be
`V` viewed over the field through `q`. Then `T` is proper over the field, and `q` is
surjective, as a base change of `hom f`. Let `x : T ⟶ A` be given by `j`, so that
`x ≫ f = q ≫ y`. The steps are:

1. `((x ≫ f) ≫ λ_B) ≫ f^∨ = q ≫ y ≫ φ = 1`, so its class vanishes (`pointClass_one`).
2. By `MumfordPicardClass.pointClass_dualSchemeMap_hom`, composing with the dual of `f`
   pulls the class back along `(t, a) ↦ (t, f a)`.
3. By `negSection_homFamilySpaceMap`, the section `t ↦ (t, -x t)` maps to
   `t ↦ (t, -(x ≫ f) t)`. Hence the class of `(x ≫ f) ≫ λ_B` restricts to zero along
   `negSection B (x ≫ f)`.
4. `finite_range_of_pullback_negSection_eq_zero`, for `B`, shows that `x ≫ f` has finite
   image. As `q` is surjective, the image of `y` lies in it.
5. `y` is a closed immersion, hence injective, and `isFinite_of_injective_of_finite_range`
   concludes.

### Step 3: `(φ ≫ ψ) ≫ f` has finite kernel

`isFinite_kernel_comp P WA WB dA dB f hf ψ n hn hψ`: given `ψ : WA.dual P ⟶ A` and `n > 0`
with `ψ ≫ dA.hom WA = n • 𝟙`, the scheme kernel of
`((dB.hom WB ≫ dualMap P WA WB f) ≫ ψ) ≫ f` is finite.

Let `z : Z ⟶ B` be the inclusion of this kernel and `c := z ≫ φ ≫ ψ : Z ⟶ A`, so
`c ≫ f = 1`. The steps are:

1. `c ≫ λ_A = (z ≫ φ) ≫ (n • 𝟙)`, the underlying morphism of `n • 𝟙` is the `n`-th power
   of the identity (`hom_nsmul_eq_pow`), and so `c ≫ λ_A = (z ≫ φ)^n` in the group of
   points (`MonObj.comp_pow`).
2. By `pointClass_pow`, `pointClass_dualSchemeMap_hom` and `negSection_homFamilySpaceMap`,
   the restriction of the class of `c ≫ λ_A` along `negSection A c` is `n` times the
   pullback of the class of `z ≫ λ_B` along `negSection B (c ≫ f)`.
3. `negSection B 1` is the unit section (`negSection_one`). Every point class is trivial
   along it (`pointClass_relativeSection`). So the restriction vanishes, and
   `finite_range_of_pullback_negSection_eq_zero`, for `A`, shows that `c` has finite
   image.
4. So `c ≫ λ_A = (z ≫ φ) ≫ (n • 𝟙)` has finite image. The homomorphism `n • 𝟙` of `A^∨`
   is `multiplication (WA.dual P) n`, an isogeny by
   `isIsogeny_multiplication_of_statement` with `GroupScheme.multiplicationIsogeny`. Its
   fibres are finite (`Scheme.Hom.finite_preimage`), so `z ≫ φ` has finite image.
5. `φ` has finite kernel by Step 2, so it is finite by
   `GroupScheme.HomIsogeny.isFinite_of_finite_kernel`. Its fibres are finite too, so `z`
   has finite image, and `isFinite_of_injective_of_finite_range` concludes as before.

### Assembly

`surjectiveHomQuasiSection`: fix `k`, `A`, `B`, `f` and `hf`. Choose Mumford data `dA` and
`dB` (`nonempty_mumfordData`) and the dual data `WA := dualData A` and `WB := dualData B`.

- `exists_quasiInverse_of_isIsogeny`, applied to the isogeny `dA.hom WA`
  (`MumfordData.isIsogeny`), gives `ψ` and `n > 0` with `ψ ≫ dA.hom WA = n • 𝟙`.
- `exists_comp_eq_nsmul_of_isFinite_kernel f (φ ≫ ψ)` with Step 3 gives `g` and `N > 0`
  with `g ≫ f = N • 𝟙 B`.

Both lemmas are in `Langlands.AbelianScheme.SurjectiveHomQuasiSectionReduction`.

## Dependencies

Besides the statement module, the module imports:

- `Langlands.AbelianScheme.SurjectiveHomQuasiSectionReduction`: quasi-inverses of
  isogenies, and quasi-sections from a finite kernel;
- `Langlands.GroupScheme.FieldFiniteKernelHomIsogeny`: a surjective homomorphism with
  finite kernel over any field is an isogeny;
- `Langlands.AlgebraicGeometry.Picard.AmplePullbackTrivialFiniteImage`: finite image when
  an ample bundle pulls back to a trivial one on a proper scheme;
- `Langlands.AlgebraicGeometry.Picard.MumfordPointClassAntidiagonal`: point classes of dual
  maps and Mumford maps along the sections `t ↦ (t, -x t)`;
- `Langlands.AlgebraicGeometry.Picard.AmpleMumfordMapIsogeny`, for
  `AmpleMumfordIsogeny.isFinite_kernel` and `fieldFiniteMumfordMapSurjective`;
- `Langlands.AlgebraicGeometry.Picard.AmpleTensorProof`, for `ampleTensor`;
- `Langlands.AlgebraicGeometry.Picard.MumfordSchemeMapHomomorphismProof`, for
  `relativeMumfordSchemeMapHomomorphism`;
- `Langlands.AbelianScheme.PolarizedFiniteLevel.QuasiSeparatedDualWitness`, for
  `DualWitness.ofQuasiSeparated`;
- `Langlands.AbelianScheme.FieldAmpleExistenceProof`, for `fieldAmpleExistence`;
- `Langlands.AbelianScheme.MultiplicationSpecialization` and
  `Langlands.AbelianScheme.MultiplicationIsogenyProof`, for multiplication isogenies;
- the proof modules of the nine dual-scheme inputs listed under `prerequisites`.
