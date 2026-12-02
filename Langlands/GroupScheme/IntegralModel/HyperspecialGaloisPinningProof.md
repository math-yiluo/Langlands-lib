# Proof: Galois-stable pinnings and an integral pinned torus-inverting automorphism

Module `Langlands.GroupScheme.IntegralModel.HyperspecialGaloisPinningProof` proves

```
theorem Langlands.GroupScheme.IntegralModel.hyperspecialGaloisPinning :
    HyperspecialGaloisPinningStatement.{u}
```

the proposition of `Langlands.GroupScheme.IntegralModel.HyperspecialGaloisPinningStatement`, at
its universe `u` and with no further hypothesis. The theorem uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`. The module declares local instances: the normed-field
structure `localNormedField F` of a local field, the extension of its valuation by the spectral
valuation of an algebraic extension `L`, the resulting `𝒪[F]`-algebra structure on
`extensionIntegers F L`, and affineness of base changes of affine group schemes.

## The classical argument

A model with connected reductive fibres over `𝒪[F]` is a reductive group scheme; it is
quasi-split and splits over the integers of a finite unramified extension (Conrad, *Reductive
group schemes* (2014), Corollary 5.2.14). Over those integers the pinned Isomorphism Theorem
(Conrad, Theorem 6.1.17) lifts the negation of the based root datum, from a pinning of a base to a
pinning of the opposite base, to an automorphism of the model. The implemented proof follows this
outline; the choices made to obtain Galois compatibility are described below.

## Construction in the proof

Let `F`, `G`, `M` be as in the statement, `O = 𝒪[F]`.

1. **The torus `S`.** `exists_maximalSplitTorus_of_reductive_localField` (module
   `HyperspecialMaximalSplitTorus`) supplies `S` and `jS` with the four required properties.
2. **A torus `T₀ ⊇ S` of the model.** `M.group` is reductive
   (`isReductive_of_reductive_localField`) and `O` is Henselian. `HenselianTorusLifting.containingMaximalData`
   gives a relative torus `T₀` over `O` with a closed inclusion into `M.group` whose special fibre
   is a maximal torus, and a factorization of `jS` through it. The statement's `T` is the generic
   fibre of `T₀`, `j = M.genericTorusMap T₀ _`, and `s` is the generic fibre of the
   factorization, so `s ≫ j = M.genericTorusMap S jS`.
3. **The extension `E` and the ring `A`.** `UnramifiedTorusSplitting.exists_finiteUnramified_isSplitTorus`
   gives a finite Galois arithmetically unramified intermediate field `E` of the separable
   closure over which `T₀` splits, after base change to `A = extensionIntegers F E`. The
   condition `A ∩ F = 𝒪[F]` is `spectralIntegerRange_intersection`; the scalar towers are those of
   the valuation-integer algebras.
4. **Split data over `A`.** With a splitting `e`, the coordinate torus
   `i = e⁻¹ ≫ (T₀ → M.group)_A` of `N = M.baseChange A E` is closed and fibrewise maximal
   (`isFibrewiseMaximalTorus_baseChange_of_residue`), so `localSplitDataOfFibrewiseMaximalTorus`
   gives a fibrewise root datum `P` and root lines free of rank one over the local ring `A`.
5. **Generic fibre.** `genericTorusIso` identifies the coordinate split torus over `E` with
   `T_E`, the generic fibre of `i` is the corresponding base change of `j`
   (`genericSplitTorusHom_baseChange`), and `genericRootDatum` transports `P` to a reduced root
   datum `P_E` of `j_E` (`isRootDatumOf_genericRootDatum`). In particular `T_E` is split and
   `j_E` is a maximal torus; by `IsMaximalTorus.of_baseChange` so is `j`.
6. **A regular cocharacter over `F`.** The generic fibre of a relative Borel subgroup of the model
   (`henselianFiniteResidueQuasiSplit`, `IsRelativeBorelSubgroup.fieldPoint`) makes `G`
   quasi-split, so `quasiSplitMaximalTorusCentralizer` shows that `j` represents the centralizer of
   the maximal split torus `M.genericTorusMap S jS`. The resulting `TorusCentralizerTorusData`
   supplies a cocharacter `ν₀` of `T` over `F` whose base change is regular
   (`regularCocharacter_baseChange_isRegular`), hence pairs nonzero with every root of `P_E`.
7. **Galois-compatible field pinnings.** `GaloisCompatiblePinningData.ofRegularCocharacter`
   applied to `ν₀` and to `-ν₀` gives two split pinnings of `G_E` with torus `T_E`, inclusion `j_E`
   and root datum `P_E`, with bases `b₊` and `b₋` and Galois-compatible simple-root vectors indexed
   by the supports of these bases. By `ofRegularCocharacter_isPos`, the positive system of `b₊`
   consists of the roots pairing positively with the base change of `ν₀`, and that of `b₋` of the
   roots pairing positively with the base change of `-ν₀`; the support of each base (its simple
   roots) consists of the indecomposable roots of its positive system. Hence `-α` is positive for
   `b₋` exactly when `α` is positive for `b₊`. `RootDatum.mem_support_iff_of_neg`, applied to the
   root-negating involution `k ↦ reflectionPerm k k`, transfers indecomposability through this
   correspondence of positive systems
   (`RootPairing.Base.mem_support_iff_positive_indecomposable`), and with `mem_negBase_support`
   gives `(negBase b₊).support = b₋.support`.
8. **Integral generators.** `A` is a discrete valuation ring with a uniformizer coming from `F`
   (`exists_uniformizer_of_arithmeticUnramified`). For each root `α`, the image under `N.lieMap`
   of a generator of the integral root line lies in the weight space of `j_E` for `P_E.root α`
   (`lieMap_mem_weightSpace_genericSplitTorusHom` and transport along `genericTorusIso`), is
   nonzero, and has exactly its `A`-multiples in the Lie lattice
   (`mem_range_of_smul_lieMap_mem_lieLattice`). The Lie lattice is stable under the Galois action
   (`lieMap_coefficientConjugateLie` with `integerGaloisEquiv`). Then
   `RootPinning.exists_integral_galoisCompatible`, applied to both field pinnings, rescales their
   simple-root vectors to Galois-compatible vectors that are unit multiples of the integral
   generators.
9. **The integral automorphism.** Transporting `b₊` to a base `bI` of `P` (`RootPairing.Base.map`
   along the identity-indexed equivalence between `P_E` and `P`), the rescaled vectors define
   trivializations of the integral root lines for `bI` and for `negBase bI`.
   `affinePinnedIsomorphismTheorem` applied with the negation equivalence `negEquiv P` gives an
   automorphism `φ` of `N.group`, a torus automorphism `τ` acting by `m ↦ -m` on characters, and
   the Lie condition on simple-root vectors. `splitTorus.eq_neg_of_pointsEquiv` identifies `τ` with
   inversion.
10. **Assembly.** `ψ = N.genericAut φ`; `N.isoOfAut φ` is the required automorphism of `M_A`. The
    pinning `p` is the first field pinning with the rescaled vectors (its torus isomorphism with
    `T_E` is the identity), and `Y` is the rescaled pinning of `b₋`, reindexed to
    `negBase p.base`. Galois compatibility of `p` and `Y` is that of the rescaled vectors.
    `genericSplitTorusHom_comp_genericAut` and `genericTorusIso` show that `ψ` inverts `T_E`. The
    differential condition follows from the integral Lie condition of `φ` through
    `genericAut_targetMapLinear_lieMap` and `equiv_lieMap_smulOfUnit_trans`, because the index
    `ChevalleyData.negSimple a` is the image of `a` under `negEquiv P`.

## Supporting modules

`HyperspecialMaximalSplitTorus`, `UnramifiedTorusFiniteSplitting`, `UnramifiedSpectralIntegers`,
`HyperspecialSplitTorusFibres`, `TorusModelGenericSplitting`, `IntegralLineRescaling`,
`IntegralGaloisRootPinning` and `IntegralTorusInversion`, all in
`Langlands.GroupScheme.IntegralModel`; each has its own page.
