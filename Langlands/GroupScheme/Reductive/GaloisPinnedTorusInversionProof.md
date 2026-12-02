# Galois descent of a pinned automorphism inverting a maximal torus (proof)

Module `Langlands.GroupScheme.Reductive.GaloisPinnedTorusInversionProof` proves

- `Langlands.GroupScheme.galoisPinnedTorusInversion : GaloisPinnedTorusInversionStatement.{u}`,

the proposition `Langlands.GroupScheme.GaloisPinnedTorusInversionStatement` of module
`Langlands.GroupScheme.Reductive.GaloisPinnedTorusInversionStatement`, at its universe parameter
`u` and with no added hypothesis. In words: for a finite Galois extension `K/k`, an affine group
scheme `G` over `k`, a commutative group scheme `T` over `k` with `j : T → G`, a split pinning `p`
of `G_K` whose torus inclusion is `eT : p.torus ≅ T_K` followed by `j_K`, and a root pinning `Y`
of the opposite base `negBase p.base`, if the canonical semilinear Galois maps
`Lie.baseChangeGaloisEquiv k K G σ` send simple-root vectors of `p` to simple-root vectors of `p`
and those of `Y` to those of `Y`, then every automorphism `ψ` of `G_K` that inverts `p.torus` and
whose differential sends the vector of `p` at `ChevalleyData.negSimple a` to `Y.rootVector a` is
`φ_K` for an automorphism `φ` of `G` with `j ≫ φ.hom = CommGroupScheme.groupHom (-𝟙 T) ≫ j`.

The route follows the descent argument behind Conrad, *Reductive group schemes* (2014), Theorem
6.1.17 and Exercise 7.3.6(i): the Galois conjugates of `ψ` satisfy the same pinned conditions, so
pinned rigidity makes `ψ` Galois-equivariant, and Galois descent of homomorphisms gives `φ`. The
semilinear compatibility of differentials with conjugation that it uses is proved in module
`Langlands.GroupScheme.Descent.GaloisConjugateDifferential`. The file adds no axioms.

The file declares a local instance, `galoisPinnedTorusInversionProofBaseChangeAffine`, recording
that `G_K` has affine structure morphism (the second projection of a pullback of an affine
morphism), and a private lemma `groupHom_comp_groupHom` (`CommGroupScheme.groupHom` preserves
composition, by definition).

## Inversion on tori and base change

For schemes `S`, `S'` and `b : S' ⟶ S`:

- `comp_groupHom_neg_one`: for a commutative group scheme `C` over `S`, the homomorphism
  `CommGroupScheme.groupHom (-𝟙 C)` sends every point `x` (over any `U : Over S`) to `x⁻¹`. This is
  `comp_groupHom_zsmul` at `m = -1`.
- `baseChange_map_groupHom_neg_one`: base change along `b` carries `groupHom (-𝟙 C)` to
  `groupHom (-𝟙 C_{S'})`, where `C_{S'} = (CommGroupScheme.baseChange b).obj C`. Both sides
  invert points: compare them on points (`hom_ext_points`) through the injective, multiplicative
  bijection `baseChangePointsEquiv b C` and its naturality `baseChangePointsEquiv_comp`.
- `baseChange_comp_eq_of_inversion`: let `j : T → G` be a homomorphism over `S` from a commutative
  group scheme, `P` a commutative group scheme over `S'` with `i : P → G_{S'}`, `e : P ≅ T_{S'}`,
  and `ψ : G_{S'} → G_{S'}`. If `i = e ≫ j_{S'}` and `i ≫ ψ = (-1) ≫ i`, then
  `j_{S'} ≫ ψ = (-1)_{S'} ≫ j_{S'}`, where `(-1)_{S'}` is the base change of
  `groupHom (-𝟙 T)`. Proof: `j_{S'} = e⁻¹ ≫ i`, `e⁻¹ ≫ (-1) ≫ e = -1` on `T_{S'}`, and the previous
  lemma.

## The conjugate of `ψ` equals `ψ`

- `baseChange_comp_descentConjugate`: for `b : S ⟶ B`, an endomorphism `a` of `S` with
  `a ≫ b = b`, homomorphisms `j : T → G` and `t : T → T` over `B`, and `f : G_S → G_S` with
  `j_S ≫ f = t_S ≫ j_S`, also `j_S ≫ descentConjugate b a ha f = j_S ≫ f`. Proof: conjugation
  preserves composition and fixes base-changed homomorphisms (`descentConjugate_comp`,
  `descentConjugate_baseChange`), so it fixes `j_S ≫ f = t_S ≫ j_S`.
- `hom_eq_of_torus_of_rootVector`: let `K` be a field, `G` an affine group scheme over `K` with a
  split pinning `p`, and `ψ, ψ'` automorphisms of `G`. If `p.inclusion ≫ ψ'.hom = p.inclusion ≫
  ψ.hom` and for every simple root `c` of `p.base` there is a simple root `c'` with
  `Lie.targetMapLinear ψ'.hom K (p.pinning.rootVector c) = Lie.targetMapLinear ψ.hom K
  (p.pinning.rootVector c')`, then `ψ'.hom = ψ.hom`. Proof: the automorphism `θ = ψ' ≪≫ ψ.symm = ψ⁻¹
  ∘ ψ'` (first `ψ'`, then `ψ⁻¹`) is the identity on the torus, and its differential sends the vector
  at `c` to the vector at `c'`: the differential of `ψ'` sends it to the image of the vector at `c'`
  under the differential of `ψ`, which the differential of `ψ⁻¹` cancels
  (`Lie.targetMapLinear_comp`, `Lie.targetMapLinear_hom_inv`). An automorphism that is the identity
  on the torus preserves each weight space of the Lie algebra
  (`lieKernelHomLinear_mem_weightSpace_of_transport` with the identity comparison of tori), so the
  nonzero vector at `c'` lies in the weight spaces of both roots `c` and `c'`; weight spaces of
  distinct characters are disjoint (`weightSpace_disjoint`, using smoothness from connected
  reductivity) and the roots are injective, so `c' = c`. Hence `θ` fixes the torus inclusion and
  every simple-root vector, and pinned rigidity (`pinnedAutomorphismRigidity`) gives `θ = Iso.refl`,
  that is `ψ' = ψ`.
- `exists_targetMapLinear_rootVector_of_galois`: let `K/k` be a field extension, `G` affine over
  `k`, `p` a split pinning of `G_K`, `Y` a root pinning of `negBase p.base`, `σ ∈ Aut_k(K)` and
  `f, f' : G_K → G_K`. Assume `Lie.baseChangeGaloisEquiv k K G σ.symm` sends each simple-root
  vector of `p` to one of `p`, `Lie.baseChangeGaloisEquiv k K G σ` sends each vector of `Y` to one
  of `Y`, the differential of `f` sends the vector of `p` at `ChevalleyData.negSimple a` to
  `Y.rootVector a` for every simple root `a` of `negBase p.base`, and
  `Lie.targetMapLinear f' K (g x) = g (Lie.targetMapLinear f K x)` for every `x`, where
  `g = Lie.baseChangeGaloisEquiv k K G σ`. Then for every simple root `c0` of `p.base` there is a
  simple root `c'` with `Lie.targetMapLinear f' K (p.pinning.rootVector c0) =
  Lie.targetMapLinear f K (p.pinning.rootVector c')`. Proof: write the vector at `c0` as `g`
  applied to the vector at some `c1` (inverting `g` by `baseChangeGaloisEquiv_symm_apply`); `c1`
  is `negSimple a1` for the simple root `a1 = -c1` of `negBase p.base` (`negIndex_negIndex`,
  `mem_negBase_support`); so `f'` sends the vector at `c0` to `g (Y.rootVector a1)`, which is
  `Y.rootVector a2 = f(vector at negSimple a2)` for some `a2`; take `c' = negSimple a2`.
- `descentConjugate_eq_of_pinnedTorusInversion`: under the hypotheses of the target, for every
  `σ ∈ Aut_k(K)`, the conjugate `descentConjugate (algebraBaseMap k K) (galoisBaseMap k K σ)
  (galoisBaseMap_over k K σ) ψ.hom` equals `ψ.hom`. Proof: the conjugates of `ψ.hom` and
  `ψ.inv` are mutually inverse, giving an automorphism `ψ'`. By `baseChange_comp_eq_of_inversion`
  (with `i = p.inclusion`, `e = eT`) and `baseChange_comp_descentConjugate`, `ψ'` agrees with `ψ`
  after `j_K`, hence on the torus of `p`. By `targetMapLinear_descentConjugate_baseChangeGaloisEquiv`
  the differential of `ψ'` is the conjugate of that of `ψ` by the Galois map of `σ`, so
  `exists_targetMapLinear_rootVector_of_galois` (with the Galois hypotheses at `σ.symm` and `σ`)
  and `hom_eq_of_torus_of_rootVector` give `ψ' = ψ`.

## The target

`galoisPinnedTorusInversion`: by `descentConjugate_eq_iff`, the previous lemma is the compatibility
hypothesis of `Descent.GaloisHom.iso` for every `σ`, which yields `φ : G ≅ G` with
`φ_K = ψ.hom` (`Descent.GaloisHom.baseChange_iso_hom`). For the torus equation, base change along
`Spec K → Spec k` is faithful on morphisms of group schemes, because it is pullback along a
surjective, flat, quasi-compact morphism (`fieldExtension_fpqc`; `Over.pullback` is faithful,
`Functor.map_injective`). After base change, `j ≫ φ.hom` becomes `j_K ≫ ψ.hom` and
`groupHom (-𝟙 T) ≫ j` becomes `(-1)_K ≫ j_K`, and these agree by `baseChange_comp_eq_of_inversion`.
