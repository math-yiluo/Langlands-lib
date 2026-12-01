# The toric part is orthogonal to the fixed part under polarization Weil pairings

`Langlands.AbelianScheme.StrictHenselianToricWeilOrthogonalityStatement` is the inclusion
(2.4.6) of Grothendieck's orthogonality theorem (SGA 7 I, Exposé IX, Théorème 2.4), in the
form with a polarization of 2.5: the toric part is orthogonal to the fixed part for the
Weil pairing transported along a polarization. It is stated for the Mumford polarizations
of ample line bundles, in the rational `ℓ`-adic Tate module, and pinned to the same
specialization map as `StrictHenselianToricKernelAugmentationStatement`. The module states
the proposition and does not prove it. The module
`Langlands.AbelianScheme.StrictHenselianToricKernelAugmentationReduction` proves that it
implies `StrictHenselianToricKernelAugmentationStatement`.

## Statement

The universe is `u`. The data are those of `StrictHenselianToricKernelAugmentationStatement`
(module `Langlands.AbelianScheme.StrictHenselianToricKernelAugmentationStatement`), in the
same order:

- a discrete valuation ring `W` that is a `HenselianLocalRing` with separably closed residue
  field (`IsSepClosed (ResidueField W)`), and a fraction field `L` of `W`;
- an abelian scheme `A` over `Spec L`, a Néron model `N : NeronModel W L A`, a natural
  number `ℓ` with `Fact ℓ.Prime`, and `hℓ : IsUnit (ℓ : W)`;
- a natural number `μ` and a homomorphism of commutative group schemes
  `t : GroupScheme.splitTorus.commGroupScheme (Spec k) (ULift (Fin μ)) ⟶ N.geometricSpecialFibre`
  whose underlying morphism of schemes `CommGroupScheme.hom t` is a monomorphism, where `k` is
  `AlgebraicClosure (ResidueField W)`;
- an algebraically closed field `Ω` in universe `u`, a geometric point
  `s : Spec Ω ⟶ Spec L`, and invertibility witnesses `hu` for the powers of `ℓ` in
  `Γ(Spec L, ⊤)`;
- a vector `w` of the rational `ℓ`-adic Tate module
  `GroupScheme.Tate.PrimeAdic.Rational T (Over.mk (𝟙 _)) ℓ` of the torus `T = 𝔾_m^μ` at its
  `k`-points.

The further data are:

- a proof `P : PolarizedFiniteLevel.Prerequisites` of the tensor, Picard and polarization
  propositions on which the dual abelian scheme and the Mumford homomorphism are built, and
  a proof `compatibility : RelativeFiniteWeilTransitionStatement` of the compatibility of the
  finite-level Weil pairings with the transition maps, on which the `ℓ`-adic Weil pairing is
  built. Both are propositions, so the statement does not depend on the choice of these
  proofs;
- a line bundle `M : LineBundle A.X.left` on `A` with `M.IsAmple`;
- a vector `v` of the fixed subspace
  `V = Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s) torsionFiniteEtale A ℓ hu`
  of `U = Tate.PrimeAdic.Rational A (Over.mk s) ℓ` under the action
  `Tate.PrimeAdic.rationalMonodromyRepresentation s (geometricFiberFinite s)
  torsionFiniteEtale A ℓ hu` of the finite étale fundamental group at `s`.

Write `Wd = PolarizedFiniteLevel.DualWitness.ofQuasiSeparated A` for the dual witness of `A`
over the quasi-separated base `Spec L` (the Library's dual scheme of `A` with its geometry,
the chosen inverse of the Poincaré bundle and its evaluation), `A^∨ = Wd.dual P` for the
dual abelian scheme, and
`λ_M = PolarizedFiniteLevel.lineBundleMumford P A Wd M : A ⟶ A^∨` for the Mumford
homomorphism of `M`. Write

`e_M = primeRationalWeilAlongHomBilinearMap P.preservation P.composition P.unitCoherence
P.associativity P.comparison P.symmetry P.stability Wd.hasDual Wd.geometry Wd.inverseBundle
Wd.evaluation compatibility (Over.mk s) ℓ λ_M`

for the rational `ℓ`-adic Weil pairing along `λ_M`, a `ℚ_ℓ`-bilinear map
`U × U → TateTwist.Rational Γ(Spec Ω, ⊤) ℓ` given by `e_M(x, y) = e(x, V_ℓ(λ_M) y)`, where
`e : U × V_ℓ(A^∨) → ℚ_ℓ(1)` is the Weil pairing of `A` with its dual (module
`Langlands.AbelianScheme.Tate.WeilRationalPrimeAlongHom`). Let
`sp = (N.fixedTateEquiv s ℓ hu).trans (N.specialTateEquiv ℓ hℓ) : V ≃ₗ[ℚ_ℓ] V_ℓ(N_k)` be the
specialization of the fixed part described in the Markdown of
`StrictHenselianToricKernelAugmentationStatement`, and
`V_ℓ(t) = GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom t)`.

The conclusion is

`e_M (sp⁻¹ (V_ℓ(t) w), v) = 0`,

where `sp⁻¹ (V_ℓ(t) w)` is viewed in `U`.

## Relation to the source

Grothendieck, *Modèles de Néron et monodromie*, SGA 7 I, Exposé IX (Lecture Notes in
Mathematics 288, 1972), in the registered transcription
`grothendieck-1972-sga7-i-expose-ix-sections-2-4-transcription`, file
`SGA7-I-Expose-IX-section-2.html`, with the notation recalled in the Markdown of
`StrictHenselianToricKernelAugmentationStatement`: `U = T_ℓ(A(K̄))`, `U' = T_ℓ(A'(K̄))` for
the dual abelian variety `A'`, the fixed part `U^f = U^I` (2.2.3, 2.2.5) and the toric part
`U^t ⊂ U^f` (2.3).

- Théorème 2.4, part a) of the proof, gives the inclusion (2.4.6),
  `U^t ⊂ U^f ∩ (U'^f)^⊥`, for the canonical pairing `φ : U × U' → T_ℓ(K̄^*)` (1.0.3): the
  toric part is orthogonal to `U'^I`. The proof uses the biextension of `(A^o, A'^o)` by
  `G_m` extending the Poincaré biextension and SGA 7 VIII 4.10. Remarque 2.6 a) notes an
  alternative proof of (2.4.6) by weights of Frobenius after reduction to a finite residue
  field.
- 2.5 restates the theorem with a polarization `ξ` of `A_K`: the alternating form
  `φ_ξ(x, y) = φ(x, ψ_ξ(y))` on `U` (2.5.1), deduced from `φ` by transport of structure on
  the second argument along the isogeny `ψ_ξ : A_K → A'_K`. With `V = U^I` and `W = U^t`
  (2.5.3), the theorem reads `W = V ∩ V^⊥` (2.5.2), the orthogonal being taken for `φ_ξ`.
  The inclusion `W ⊂ V^⊥` contained in it is the orthogonality stated here.

The Lean statement is this inclusion `W ⊂ V^⊥`, rationally and in the strictly Henselian
case, for the polarization `ξ` given by the Mumford homomorphism `λ_M` of an ample line
bundle. It follows from (2.4.6) as follows. For `v ∈ U^I`, the vector `ψ_ξ(v)` lies in
`U'^I`, because `ψ_ξ` is defined over `K` and so commutes with the Galois action. For `x`
in the toric part, (2.4.6) gives `φ(x, ψ_ξ(v)) = 0`, that is, `φ_ξ(x, v) = 0`. The Markdown of
`StrictHenselianToricKernelAugmentationStatement` explains why, in the strictly Henselian
case, `V` is the rational form of `U^I` and the vectors `sp⁻¹ (V_ℓ(t) w)` lie in the rational
toric part. The Lean pairing `e_M` follows the convention of 2.5: the homomorphism to the
dual is applied to the second argument. The source's `φ` and the Library's `e` may differ by
a sign or by the identification of the roots of unity, which does not affect the vanishing.

Conversely, for each ample `M` the vanishing stated here is the rational form of (2.4.6)
itself for the specified toric vectors; it tests the whole fixed part of the dual. The
homomorphism `λ_M` is a polarization, hence an isogeny `A → A^∨` over `L`. By Proposition
2.2.6 (2.2.6.1) an isogeny induces an isogeny of the fixed parts of the Tate modules, and 2.5
uses the isogeny `ψ_ξ` in the same way. So after extending scalars to `ℚ_ℓ`, `V_ℓ(λ_M)` is an
isomorphism `V_ℓ(A) → V_ℓ(A^∨)` that commutes with monodromy and maps `V` onto the rational
fixed part `V_ℓ(A^∨)^I`: if `y'` is a fixed vector of `V_ℓ(A^∨)`, its inverse image is
fixed, by equivariance and injectivity. Hence, for the same vector `x = sp⁻¹ (V_ℓ(t) w)`,
`e_M(x, v) = 0` for every `v ∈ V` holds if and only if `e(x, y') = 0` for every rational
fixed vector `y'` of the dual. The polarization form is used so that `x` and `v` lie in the
same space `U`. This is the form in which the module
`Langlands.AbelianScheme.StrictHenselianToricKernelAugmentationReduction` uses the statement:
the pairing `e_M` is nondegenerate and invariant under monodromy when `W` is strictly
Henselian.
