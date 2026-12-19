# Simply connected central covers over the integers of a local field, by unramified descent

Let `F` be a nonarchimedean local field with valuation ring \(\mathcal O_F\).
Write \(\breve{\mathcal O}\) = `fixedFieldIntegers F` for the valuation ring of
the maximal unramified extension \(\breve F\) = `inertiaFixedField F`. This
module builds a simply connected central cover of a semisimple reductive group
scheme over \(\mathcal O_F\) from one over \(\breve{\mathcal O}\). It descends
that cover along \(\mathcal O_F \to \breve{\mathcal O}\). Since
\(\breve{\mathcal O}\) is a strictly Henselian local ring, the module derives
`Langlands.GroupScheme.LocalSimplyConnectedCentralCover` from the existence of
simply connected central covers over strictly Henselian local rings. Together
with the module
`Langlands.GroupScheme.IntegralModel.SimplyConnectedCoverTorusModelReduction`,
this reduces `Langlands.GroupScheme.SimplyConnectedCoverModelStatement` to that
strictly Henselian existence statement.

The descent uses unramified descent of smooth integral models
(Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, 2023, Section 2.10).
Smooth models and their homomorphisms are determined by their integral points
over \(\breve{\mathcal O}\). So a smooth model over \(\breve{\mathcal O}\) with
Galois-stable integral points descends to \(\mathcal O_F\), and so does a
homomorphism that maps integral points to integral points. The Library forms of
these facts used here are `unramifiedSmoothModelDescent` and
`unramifiedSmoothHomExtension`.

## Declarations

- `Langlands.GroupScheme.IsFibrewiseSimplyConnected.of_baseChange`. Take a
  surjective `b : T ⟶ S` and a group scheme `G` over `S`. If the base change of
  `G` along `b` has simply connected geometric fibres, so does `G`.
- `Langlands.GroupScheme.IsFibrewiseSimplyConnected.of_iso`. Simple
  connectedness of the geometric fibres is invariant under isomorphism.
- `Langlands.GroupScheme.IntegralModel.baseChangeUnramified_comap_integralPoints`.
  Take an integral model `𝒢M` of `G` over \(\mathcal O_F\), a homomorphism
  `π₀ : Sc ⟶ G`, and a model `M'` of \(Sc_{\breve F}\) over
  \(\breve{\mathcal O}\). Let `ψ : M' ⟶ 𝒢M_{\breve{\mathcal O}}` be a model
  homomorphism extending \(\pi_{0,\breve F}\) that is universally closed on
  underlying schemes. Then the integral points of `M'` are the rational points
  whose image is integral for \(𝒢M_{\breve{\mathcal O}}\).
- `Langlands.GroupScheme.IntegralModel.baseChangeUnramified_rationalConjugate_mem`.
  In the same situation, the integral points of `M'` are stable under every
  `σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F`.
- `Langlands.GroupScheme.IntegralModel.exists_descent_of_universallyClosed_hom`.
  Take `N` an integral model of `H` over \(\mathcal O_F\), `f : G ⟶ H`, a
  smooth model `M'` of \(G_{\breve F}\) over \(\breve{\mathcal O}\), and a
  universally closed model homomorphism `ψ : M' ⟶ N_{\breve{\mathcal O}}`
  extending \(f_{\breve F}\). Then there are a model `M` of `G` over
  \(\mathcal O_F\), a model homomorphism `φ : M ⟶ N` extending `f`, and an
  isomorphism of models `e : M_{\breve{\mathcal O}} ≅ M'` (identity on generic
  fibres) such that the base change of `φ.hom` to \(\breve{\mathcal O}\) is
  `e.iso.hom ≫ ψ.hom`.
- `Langlands.GroupScheme.IntegralModel.exists_simplyConnectedCentralCover_of_unramified`.
  Take a reductive `𝒢` over \(\mathcal O_F\) with semisimple geometric fibres,
  and a central isogeny `π₀ : Sc ⟶ 𝒢_F` from a simply connected `Sc`. Take a
  reductive `𝒞` over \(\breve{\mathcal O}\) with simply connected geometric
  fibres and a central isogeny `π : 𝒞 ⟶ 𝒢_{\breve{\mathcal O}}`. Then `𝒢` has
  a central isogeny from a reductive group scheme over \(\mathcal O_F\) with
  simply connected geometric fibres.
- `Langlands.GroupScheme.StrictlyHenselianSimplyConnectedCentralCover` (a
  `Prop`). For every Henselian local ring `A` with separably closed residue
  field, every reductive `G` over `A` with semisimple geometric fibres has a
  central isogeny `p : C ⟶ G` from a reductive `C` with simply connected
  geometric fibres. This is the case of a strictly Henselian local base in
  Conrad, *Reductive group schemes*, 2014, Exercise 6.5.2(i). Over such a base
  `G` is split, since it splits étale-locally (Conrad, Lemma 5.1.3) and every
  étale cover of a strictly Henselian local scheme has a section. The cover is
  then obtained from the Existence and Isogeny Theorems for split groups
  (Conrad, Theorem 6.1.16), applied to the simply connected root datum.
- `Langlands.GroupScheme.localSimplyConnectedCentralCover_of_strictlyHenselian`:
  `StrictlyHenselianSimplyConnectedCentralCover.{u} →
  LocalSimplyConnectedCentralCover.{u}`.
- `Langlands.GroupScheme.simplyConnectedCoverModel_of_strictlyHenselianSimplyConnectedCentralCover`:
  `StrictlyHenselianSimplyConnectedCentralCover.{u} →
  SimplyConnectedCoverModelStatement.{u}`.

## Proofs

**Fibrewise simple connectedness.** For `of_baseChange`, take a point `s` and a
preimage `t` with `b t = s`. The geometric fibre of the base change at `t` is
isomorphic to the base change of `G` along the composite geometric point
`geometricPoint T t ≫ b` (`baseChangeCompIso`). That point lies over `s`.
`fieldSimplyConnected_iff_geometricFiber` turns simple connectedness of a base
change of `G` to an algebraically closed field over `s` into that of the
geometric fibre at `s`. `of_iso` maps the iso along base change to each
geometric point.

**Integral points.** `baseChangeUnramified_comap_integralPoints` is
`IntegralModel.Hom.comap_integralPoints_of_universallyClosed` for `ψ`
(\(\breve{\mathcal O}\) is a valuation ring). For Galois stability, rewrite
membership in the integral points of `M'` through the preimage. Then
`TensorTorusPoints.rationalConjugate_map` commutes the image under
\(\pi_{0,\breve F}\) with conjugation by `σ`. The integral points of the base
change of `𝒢M` are stable under conjugation
(`mem_baseChangeUnramified_integralPoints_rationalConjugate_iff`).

**Descent of a homomorphism.** `exists_descent_of_universallyClosed_hom`
applies `unramifiedSmoothModelDescent` to `M'`, with the Galois stability
above. This gives a smooth `M` and `e : M_{\breve{\mathcal O}} ≅ M'`. The
integral points of \(M_{\breve{\mathcal O}}\) are those of `M'`
(`IntegralModel.Iso.integralPoints_eq`). By the preimage description they map
into the integral points of \(N_{\breve{\mathcal O}}\). So
`unramifiedSmoothHomExtension` extends `f` to `φ : M ⟶ N`. The base change of
`φ` (`IntegralModel.Hom.baseChangeCoefficients`) and `e.iso.hom ≫ ψ.hom` are
both model homomorphisms \(M_{\breve{\mathcal O}} ⟶ N_{\breve{\mathcal O}}\)
extending \(f_{\breve F}\). The second is compatible with the generic
isomorphisms by the compatibilities of `e` and `ψ`. A model homomorphism is
determined by its generic fibre (`IntegralModel.Hom.hom_eq`), so the two agree.

**The cover over \(\mathcal O_F\).** In
`exists_simplyConnectedCentralCover_of_unramified`, let `𝒢M` be `𝒢` as a model
of \(G_0 = 𝒢_F\) with the identity generic isomorphism. Two simply connected
covers of the semisimple group \(G_{0,\breve F}\) are compared.

1. The base change of `π₀` to \(\breve F\) is one
   (`isSimplyConnected_fieldExtension_iff`, `isSemisimpleFieldExtension`,
   `simplyConnectedCentralCoverUniversalProperty`).
2. The generic fibre of `π`, followed by the generic isomorphism of
   \(𝒢M_{\breve{\mathcal O}}\), is the other
   (`fieldSimplyConnected_iff_geometricFiber`).

Uniqueness of simply connected covers (`IsSimplyConnectedCover.iso`,
`IsSimplyConnectedCover.iso_hom_comp`) gives
\(e_C : Sc_{\breve F} ≅ 𝒞_{\breve F}\) compatible with both. So `𝒞` with
generic isomorphism \(e_C^{-1}\) is a model `M'` of \(Sc_{\breve F}\), smooth
because `𝒞` is reductive. `π` is a model homomorphism
`ψ : M' ⟶ 𝒢M_{\breve{\mathcal O}}` extending \(\pi_{0,\breve F}\). It is finite
because central isogenies are finite (`IsCentralIsogeny.isFinite`), hence
universally closed. The previous step gives `M`, `φ : M ⟶ 𝒢M` and `e` with
\(\varphi_{\breve{\mathcal O}} = e ≫ \pi\).

The base change \(\mathcal O_F \to \breve{\mathcal O}\) is surjective, flat and
quasi-compact (`valuationInteger_fpqc`). So `M.group` is reductive
(`IsReductive.of_baseChange`, as \(M_{\breve{\mathcal O}} ≅ 𝒞\)). It has simply
connected geometric fibres (`IsFibrewiseSimplyConnected.of_baseChange`). And
`φ.hom` is a central isogeny, because its base change \(e ≫ \pi\) is one
(`IsCentralIsogeny.iso_comp`, `centralIsogenyFpqcReflection`).

**Reduction to strictly Henselian rings.**
`localSimplyConnectedCentralCover_of_strictlyHenselian` applies the hypothesis
with `A` = \(\breve{\mathcal O}\). It is Henselian
(`fixedFieldIntegersIsHenselian`), and its residue field is an algebraic
closure of that of `F` (`fixedFieldResidueIsAlgClosure`), hence separably
closed. The group is the base change of `𝒢`, which is reductive
(`IsReductive.baseChange`). Its geometric fibres are base changes of `𝒢` to
algebraically closed fields, hence semisimple
(`IsReductive.isSemisimple_baseChange`, `baseChangeCompIso`). The resulting
cover goes into `exists_simplyConnectedCentralCover_of_unramified`. The final
theorem composes this with
`simplyConnectedCoverModel_of_localSimplyConnectedCentralCover`.
