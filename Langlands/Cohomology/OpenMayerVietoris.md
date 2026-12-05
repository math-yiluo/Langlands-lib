# Cohomology of open subsets through one injective resolution

Let `X : TopCat.{u}`, `R` a commutative ring, `F` a sheaf of `R`-modules on `X` and
`I : InjectiveResolution F`. For an open `U`, `sectionComplex I U` is the complex of sections
of `I` over `U`, and `H I n U` is its cohomology in degree `n`. For `V ≤ U`, `resC I h` is
restriction of sections (a map of complexes) and `res I n h` the induced map on cohomology;
`res_comp` and `res_refl_apply` give functoriality.

`isoOrdinary I n U` identifies `H I n U` with the ordinary cohomology
`TopologicalDerivedSections.ordinaryCohomology (TopCat.of U) R n` of the restriction
`(OpenDerivedEvaluation.restrict U R).obj F`. It composes the computation of right derived
functors by an injective resolution (`InjectiveResolution.isoRightDerivedObj`) with
`OpenDerivedEvaluation.rightDerivedEvaluationIso`. `isoOrdinaryTop` is the case `U = ⊤`,
which is the ordinary cohomology of `F` on `X`. Using one resolution for all opens is what
makes restriction maps into maps of complexes, so that the arguments below are
elementwise.

## Mayer–Vietoris

For opens `A` and `B`, `prodComplex I A B` is the degreewise product of the section complexes
over `A` and `B`. `fC` restricts from `A ⊔ B` to both pieces and `gC` takes the difference of
the restrictions to `A ⊓ B`. `mvShortComplex_shortExact` says that
`0 → Γ(A ⊔ B, I) → Γ(A, I) × Γ(B, I) → Γ(A ⊓ B, I) → 0` is a short exact sequence of
complexes. It is checked degreewise:

- injectivity and exactness in the middle are the sheaf property for the two-set cover of
  `A ⊔ B` (`IntervalGluing.eq_of_rsec_eq₂`, `IntervalGluing.exists_glue₂`);
- surjectivity holds because each term of `I` is flasque
  (`CompactSoft.isFlasque_of_injective`): a section over `A ⊓ B` extends to `A`, and the pair
  (extension, 0) maps to it.

`mvδ I A B n : H I n (A ⊓ B) ⟶ H I (n + 1) (A ⊔ B)` is the connecting morphism of the
homology sequence (`HomologicalComplex.HomologySequence`). The cohomology of `prodComplex` is
detected by the two projections (`eq_zero_of_fstC_sndC`, from
`fstC ≫ inlC + sndC ≫ inrC = 𝟙`). Consequences:

- `exists_mvδ_eq`: a class over `A ⊔ B` of degree `n + 1` whose restrictions to `A` and `B`
  vanish is in the image of `mvδ`.
- `mvδ_res_sub`: `mvδ` kills `res a - res b` for classes `a` over `A` and `b` over `B`.
- `eq_zero_of_res`: if every class of degree `n` over `A ⊓ B` is such a difference, a class
  of degree `n + 1` over `A ⊔ B` vanishing on `A` and on `B` is zero.
- `finite_of_mv`: if `H I (n + 1) A`, `H I (n + 1) B` and `H I n (A ⊓ B)` are finite, so is
  `H I (n + 1) (A ⊔ B)`. The kernel of restriction to `A` and `B` lies in the image of the
  finite group `H I n (A ⊓ B)` (`AddMonoidHom.finite_iff_finite_ker_range`).

## Local vanishing

`exists_res_eq_zero`: a class of degree `n + 1` over `U` vanishes on some open
neighbourhood `V ≤ U` of any given point of `U`. A representing cocycle `s` is locally a
coboundary, since the image sieve of the differential at `s` covers `U`
(`SiteCech.imageSieve_mem_of_injectiveResolution`, exactness of `I` in positive degrees).
On a member `V` of that sieve the restricted cycle equals `toCycles` of a primitive, and
`toCycles_comp_homologyπ` makes its class zero.

## Degree zero

`aug I U : F(U) ⟶ Γ(U, I⁰)` is the augmentation on sections. It is injective
(`aug_injective`: monomorphisms of sheaves are injective on sections), and its image is the
kernel of the differential on sections (`exists_aug_eq`). The latter is left exactness of
sections (`ModuleFlasque.sections_exact_of_left_exact`) applied to the kernel fork
`InjectiveResolution.isLimitKernelFork`. `φ I U : F(U) ⟶ H I 0 U` lifts the augmentation to
cycles and passes to cohomology. It is bijective (`φ_bijective`) and commutes with
restriction (`φ_naturality`).

## Locally constant coefficients

Take `F = LocallyConstantFunctions.sheaf X R M`. `restrictLCFIso R M U` identifies its
restriction to `U` with the sheaf of locally constant functions on the subspace `U`. Over an
open `V` of the subspace, the restricted sheaf has sections the locally constant functions
on the image of `V` in `X`, and `toImage`/`fromImage` are mutually inverse homeomorphisms
between `V` and that image. `isZero_H_of_contractible` follows: if `U` is a contractible
space then `H J (n + 1) U = 0` for any injective resolution `J` of the sheaf of locally
constant functions. It applies `TopologicalDerivedSections.isZero_ordinaryCohomology_of_contractible`
through `isoOrdinary` and `restrictLCFIso`.

## Disjoint covers

- `eq_zero_of_res_of_disjoint`: if `A ⊓ B = ⊥`, a class of positive degree over `A ⊔ B`
  vanishing on `A` and on `B` is zero. This is `eq_zero_of_res`, since the cohomology over
  `⊥` vanishes (`isZero_H_bot`: every term of the section complex over the empty set is
  zero).
- `eq_zero_of_res_of_pairwiseDisjoint`: let `U` be covered by the pairwise disjoint opens
  `W i`, `i ∈ s`, `s` finite. A class of positive degree over `U` whose restrictions to all
  `U ⊓ W i` vanish is zero. The proof is by induction on `s`, splitting off one member.

The Mayer–Vietoris sequence of two open sets is a standard fact of sheaf cohomology. Here it
is derived directly from flasqueness of injective sheaves and the sheaf property, as
described above.
