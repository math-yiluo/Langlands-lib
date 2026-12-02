# Connectedness of the zero locus of a section of an ample line bundle

The module `Langlands.AlgebraicGeometry.Picard.AmpleDivisorZeroLocusConnected` proves that
the published proposition `AmpleDivisorGeometricallyConnectedStatement` follows from the
proposition `AmpleInverseFirstCohomologyVanishingStatement`: the vanishing of
`H¹(X, L⁻ᵐ)` for `m ≫ 0` on a smooth proper connected scheme `X` of dimension at least two
over an algebraically closed field, with `L` ample. That vanishing is a hypothesis of the
main theorem here; this module does not prove it. The module
`AmpleDivisorGeometricallyConnectedProof` combines the main theorem with
`Langlands.AlgebraicGeometry.Picard.ampleInverseFirstCohomologyVanishing`, which proves the
vanishing, into `Langlands.AlgebraicGeometry.Picard.ampleDivisorGeometricallyConnected`.

All declarations are in the namespace
`Langlands.AlgebraicGeometry.Picard.AmpleDivisorZeroLocus` and have universe parameter `u`.

## Main results

- `ampleDivisorGeometricallyConnected_of_vanishing
  (H : AmpleInverseFirstCohomologyVanishingStatement.{u}) :
  AmpleDivisorGeometricallyConnectedStatement.{u}`.
- `isConnected_compl_sectionOpen H Ω X f d hsm hp M hM n hn t`: over an algebraically closed
  field `Ω`, for `f : X ⟶ Spec Ω` smooth of relative dimension `d + 2` and proper, with `X`
  connected, `M` ample, `n ≥ 1` and `t : M.powSections n`, the complement
  `(M.sectionOpen t)ᶜ` of the generation locus of `t` (the set where `t` vanishes) is
  connected, which in Mathlib includes nonempty.
- `connectedSpace_of_isPullback_isAlgClosed H k Ω q j d M hM n hn t hj a b h`: in the
  situation of the target statement, every pullback `Z` of `j ≫ q` along
  `Spec Ω ⟶ Spec k`, with `Ω` an algebraically closed field over `k`, is a connected space.

## Auxiliary lemmas

- `preconnectedSpace_of_surjective_appTop (i : Z ⟶ X) (hX : IsField Γ(X, ⊤))
  (hi : Function.Surjective i.appTop) : PreconnectedSpace Z`. If `Z` were the disjoint union
  of two nonempty clopen subsets `U` and `V`, the section equal to `1` on `U` and `0` on `V`
  (glued with `TopCat.Sheaf.existsUnique_gluing'`) would be `i.appTop c` for some `c` in the
  field `Γ(X, ⊤)`. Restricted to `U` it is `1`, so `c ≠ 0`; then `c` is a unit, and so is its
  image restricted to `V`, which is `0`. This contradicts `V ≠ ∅`.
- `surjective_appTop_of_isZero (f : X ⟶ Spec R) (i : Z ⟶ X) [IsClosedImmersion i]
  (h : IsZero ((relativeCohomology f 1).obj (kernelModule i))) :
  Function.Surjective i.appTop`. The short complex
  `RelativeDivisorFibreSequence.divisorSequence i`, `0 ⟶ 𝓘_Z ⟶ 𝒪_X ⟶ i_* 𝒪_Z ⟶ 0` with
  `𝓘_Z = StructureKernelModule.kernelModule i`, is short exact: exactness and the
  monomorphism come from `kernelModuleIsKernel i`, the epimorphism from
  `RelativeEffectiveDivisorBaseChangeProof.epi_unitToPushforwardUnit i`. The long exact
  sequence of the right derived functors of `relativeGlobalSections f`
  (`Langlands.Cohomology.DerivedPlus.epi_rightDerived_zero_map_of_isZero`) makes the degree-`0`
  map epi when `H¹(𝓘_Z)` vanishes. Through `rightDerivedZeroIsoSelf` this is the map on global
  sections `Γ(X, 𝒪_X) ⟶ Γ(Z, 𝒪_Z)`, that is `i.appTop`.
- `isRegularSection_of_nonempty (L : LineBundle X) (σ : Γ(L.obj, ⊤))
  (hs : (trivializationOpen L.obj σ : Set X).Nonempty) : IsRegularSection L σ`, for an integral
  scheme `X`. The multiplication map `𝒪_X ⟶ L` by `σ` is a monomorphism
  (`mono_sectionHom_of_nonempty_trivializationOpen`), hence injective on sections over every
  open set (`CechResolution.app_injective_of_mono`); on sections it is `c ↦ c • σ|_W`
  (`LineBundleDescent.sectionHom_app`).
- `isZero_relativeCohomology_zeroKernel f hσ N p h`: for a regular section `σ` of `L` and a
  tensor inverse `N` of `L` (`p : L ⊗ N ≅ 𝒪_X`), vanishing of `H¹(N)` gives vanishing of `H¹`
  of `SectionZeroIdeal.zeroKernel σ`, the ideal sheaf of the zero scheme of `σ`. The
  isomorphism is `tensorInverseDualIso L N p : N ≅ L^∨` followed by evaluation at `σ`,
  `evalHom σ : L^∨ ⟶ zeroKernel σ`, an isomorphism for a regular section (`isIso_evalHom`).
- `not_isFinite_of_isIso_appTop K X f d hsm`: if `X` is nonempty, `f : X ⟶ Spec K` is smooth
  of relative dimension `d + 2` and `f.appTop` is an isomorphism, then `f` is not finite. A
  finite `f` is affine, so it would be an isomorphism, `X` would be a single point, and the
  local ring at that closed point would have Krull dimension `0` (`ringKrullDim_stalk_eq_coheight`)
  instead of `d + 2` (`fieldSmoothClosedPointStalkDimension`).

## Proof of `isConnected_compl_sectionOpen`

1. `X` is regular (`IsRegular.of_smooth`), locally noetherian, and integral
   (`IsRegular.isIntegral`, as `X` is connected). Since `f` is proper and `X` is connected and
   reduced, `f.appTop : Ω ⟶ Γ(X, ⊤)` is an isomorphism
   (`isIso_appTop_of_proper_connected_reduced`), so `Γ(X, ⊤)` is a field.
2. The hypothesis `H` gives `m₀` with `H¹(X, (M⁻¹)^{⊗m}) = 0` for all `m ≥ m₀`.
   `LineBundle.exists_sections_above_degree` gives `m ≥ m₀`, `m ≥ 1`, and a section `σ` of
   `L := M^{⊗m}` with the same generation locus as `t` (a power of `t`). It remains to show that
   `(trivializationOpen L σ)ᶜ` is connected.
3. Nonempty: if `σ` generated `L` everywhere, then `L ≅ 𝒪_X`
   (`isIso_sectionHom_of_trivializationOpen_eq_top`). `L` is ample
   (`positiveTensorPowerAmple`), so `f` would be finite (`properAmpleTrivialFinite`), which
   `not_isFinite_of_isIso_appTop` excludes.
4. Preconnected: if the generation locus is empty, the complement is all of `X`, which is
   connected. Otherwise `σ` is a regular section (`isRegularSection_of_nonempty`). Let
   `i : Z ⟶ X` be the closed immersion of the zero scheme of `σ`
   (`(zeroIdeal L σ).subschemeι`). Its ideal sheaf `kernelModule i` is `zeroKernel σ`, so by
   `isZero_relativeCohomology_zeroKernel` (with `N = (M⁻¹)^{⊗m}`, a tensor inverse of `L` by
   `tensorPowInverseIso`) its `H¹` vanishes. By `surjective_appTop_of_isZero`,
   `Γ(X, ⊤) ⟶ Γ(Z, ⊤)` is surjective, so `Z` is preconnected by
   `preconnectedSpace_of_surjective_appTop`. The image of `i` is the support of the zero ideal
   (`Scheme.IdealSheafData.range_subschemeι`), which is the complement of the generation locus
   (`SectionZeroIdeal.mem_support_iff_not_mem_trivializationOpen`); the image of a
   preconnected space is preconnected.

## Proof of `connectedSpace_of_isPullback_isAlgClosed`

Let `ψ : Spec Ω ⟶ Spec k`, `X := W ×_k Ω` with projections `p : X ⟶ W` and `f : X ⟶ Spec Ω`.
Then `f` is smooth of relative dimension `d + 2` and proper (stable under base change), and `X`
is connected because `q` is geometrically connected
(`GeometricallyConnected.connectedSpace_of_subsingleton`). The projection `p` is affine, so
the pullback of `M` is ample (`LineBundle.IsAmple.pullback_of_isAffineHom`), and the pulled
back section `M.pullbackPowSection p t` has generation locus `p⁻¹(M.sectionOpen t)`
(`LineBundle.sectionOpen_pullbackPowSection`). By `isConnected_compl_sectionOpen`,
`p⁻¹((M.sectionOpen t)ᶜ) = p⁻¹(range j)` is connected.

The given square exhibits `Z` as `Y ×_k Ω`; the induced map `c : Z ⟶ X` makes `Z` the pullback
of `j` along `p` (`IsPullback.of_bot`), so `c` is a closed immersion with image `p⁻¹(range j)`
(`Scheme.Pullback.range_snd`). A closed embedding onto a connected set has connected source.

## Proof of `ampleDivisorGeometricallyConnected_of_vanishing`

By `geometricallyConnected_iff` and `geometrically_iff_of_commRing` it suffices to show that
for every field `K` over `k` and every pullback square `Z = Y ×_k K`, the space `Z` is
connected. Let `Ω` be the algebraic closure of `K`. Pasting pullback squares, `Z ×_K Ω` is the
pullback of `j ≫ q` along `Spec Ω ⟶ Spec k`, hence connected by
`connectedSpace_of_isPullback_isAlgClosed`. The projection `Z ×_K Ω ⟶ Z` is surjective
(surjectivity is stable under base change, and `Spec Ω ⟶ Spec K` is surjective), so `Z` is
connected as the continuous image of a connected space.

## Sources

The argument is the proof of Stacks Project Lemma 33.48.3 (tag 0FD9, in Section 33.48
"Enriques-Severi-Zariski", tag 0FVD; registered as
`stacks-enriques-severi-zariski-0fvd-2026-11-30`): for a proper scheme `X` over a field, an
ample invertible `𝓛` and a regular section `s`, if `X` is connected and the closed points have
depth at least two, then `Z(s)` is connected. The Stacks proof uses Lemma 33.48.1 (tag 0FD7,
`H⁰(X, 𝓛^{⊗-n}) = 0` for `n ≫ 0`) and Lemma 33.48.2 (tag 0FD8, `H¹(X, 𝓛^{⊗-n}) = 0` for
`n ≫ 0`) to show `Γ(X, 𝒪_X) ≅ Γ(Z(s^n), 𝒪_{Z(s^n)})` and concludes from the idempotents.
Only the
surjectivity half is used here, which needs Lemma 33.48.2 alone: a quotient of a field has
no nontrivial idempotents. Nonemptiness is proved separately, from ampleness and
`dim X ≥ 2`.

It is the connectedness step in the proof of Lemma 10.3 of J. S. Milne, *Jacobian
varieties* (registered as `milne-jacobian-varieties-1986-author-2021`), which cites
Hartshorne, *Algebraic Geometry*, III, Corollary 7.9. The reduction to an algebraically
closed base field also follows Milne's proof.
