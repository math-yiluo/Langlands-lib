import Langlands.Global.AdelicRelativeSpectralTransformSpaces
import Langlands.GroupScheme.Dynamic.RepresentedStructure

/-! # The unitary spectral transform on `[G]`

Getz–Hahn §10.5 (10.22)–(10.24) and Theorem 10.5.1 (Arthur 2005, Theorem 7.2(b), on
`[G] = A_G G(F) \ G(𝔸)`): for a family of associate parabolics, the map
`(F_P)_P ↦ ∑_P n_P⁻¹ ∫_{i(𝔞_M^G)^*} E(F_P(λ), λ) dλ` on smooth compactly supported families
extends to a linear isometry from the Weyl-compatible families on `i(𝔞_M^G)^*` onto the closed
subspace `L²_𝒫([G])` of the association class, when the coordinates are compatible with the
Haar measures (`RelativeSpectralTransformStatement`). Compatible coordinates exist
(`RelativeSpectralChartExistenceStatement`), and for arbitrary coordinates the map is a positive
multiple of such an isometry (`RelativeSpectralTransformScaleStatement`). -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct ENNReal NNReal

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  Langlands.Analysis.Meromorphic

set_option synthInstance.maxHeartbeats 400000 in
/-- The unitary spectral transform on `[G]` (Getz–Hahn (10.22)–(10.24), Theorem 10.5.1).
Let `K` be a maximal compact subgroup and `P₀` a minimal parabolic with `P₀(𝔸)K = G(𝔸)`, and
`(P i)_{i ∈ I}` a finite family of pairwise associate standard parabolics `P i = M i ⋉ U i`
(`P₀ ⊆ P i`) with presentations `r i` and Levi projections `π i`, `P i(𝔸)K = G(𝔸)`,
`μ_{M i}` compatible Haar measures, coordinates `e i` of `X^*(P i) ⊗ ℝ` and weights `β i ≥ 0`
with integral `1` (these define `H_{P i}`), and `(w i i' t, cw i i' t)` an enumeration of each
`Ω(P i, P i')`. Let `eG` be coordinates of `𝔞_G^*` in which the Haar measure of `A_G` is `κ`
times Lebesgue measure (`IsSplitCentreChart`, `κ ≠ 0`) and `er i` coordinates of
`(𝔞_{M i}^G)^*` with `(er i, e i)` adapted to `eG` (`IsRelativeParameterChart`); the measure
`dλ` on `i(𝔞_{M i}^G)^*` is `κ • spectralMeasure (m i)`. Let `τ i i' t` be the coordinate
form of `λ ↦ wλ` on the relative parameters, preserving Lebesgue measure, and
`n_i = ∑ i', |Ω(P i, P i')|`. For operators `Mop i i' t x = M(w i i' t, i e_i(x))`
(`IsImaginaryIntertwiningOperator`), there is a linear isometry `Ē` from the Weyl-compatible
families on the relative parameters (`relativeSymmetricFamilySpace`, norm
`∑ i, n_i⁻¹ ∫ ‖F_i(λ)‖² dλ`) into `L²([G])` such that the smooth compactly supported families
are dense, `Ē` sends each of them, `F_i(λ) = ∑ j, c i j λ • v i j`, to
`∑ i, n_i⁻¹ ∫ ∑ j, c i j λ • E(v i j, λ) dλ` over `i(𝔞_{M i}^G)^*` for all Eisenstein
continuations `E` holomorphic near `i𝔞_{P i}^*`, and the range of `Ē` is the space
`parabolicSpectrum` of each `P i`, that is `L²_𝒫([G])` for the association class `𝒫` of the
family. -/
def RelativeSpectralTransformStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (I : Type) [Fintype I]
    (P M U : I → GroupScheme (Spec (CommRingCat.of F)))
    (A : I → CommGroupScheme (Spec (CommRingCat.of F)))
    [∀ i, IsAffine (P i).X.left] [∀ i, IsAffine (M i).X.left]
    [∀ i, LocallyOfFiniteType (M i).X.hom] [∀ i, IsAffine (U i).X.left]
    (p : ∀ i, P i ⟶ G) [∀ i, IsClosedImmersion (p i).hom.hom.left] (iU : ∀ i, U i ⟶ P i)
    (l : ∀ i, M i ⟶ P i) [∀ i, IsClosedImmersion (iU i ≫ p i).hom.hom.left]
    (a : ∀ i, (A i).toGrp ⟶ M i) (r : ∀ i, ParabolicRootPresentation (p i) (l i) (a i))
    [∀ i, Mono (r i).data.i.hom.hom.left] [∀ i, Fintype (relativeWeylGroup (r i).data.i)]
    [∀ i, Mono (CommGroupScheme.groupHom (r i).data.f).hom.hom.left]
    (hA : ∀ i, IsSplitTorus (A i).toGrp) (hT : ∀ i, IsSplitTorus (r i).data.T.toGrp)
    (π : ∀ i, P i ⟶ M i),
    haveI : ∀ i, LocallyOfFiniteType (P i).X.hom := fun i =>
      IsClosedSubgroup.locallyOfFiniteType (j := p i)
        (inferInstance : IsClosedImmersion (p i).hom.hom.left)
    (∀ i, LeviSubgroup.IsGeometricUnipotentRadical (iU i)) →
    (∀ i, IsIso (subgroupMultiplication (l i) (iU i))) → (∀ i, l i ≫ π i = 𝟙 (M i)) →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : ∀ i, IsIwasawaCompact (p i) K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth),
      IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
    ∀ (P₀ : GroupScheme (Spec (CommRingCat.of F))) [IsAffine P₀.X.left] (p₀ : P₀ ⟶ G)
      [IsClosedImmersion p₀.hom.hom.left],
      IsMinimalParabolicSubgroup p₀ → IsIwasawaCompact p₀ K →
      (∀ i, SubgroupFunctor.range p₀ ≤ SubgroupFunctor.range (p i)) →
    ∀ (μM : ∀ i, Measure (AdelicGroupPoints F (M i))) [∀ i, (μM i).IsHaarMeasure],
      (∀ i, IsIwasawaCompatibleMeasure K (hK i).isCompact (p i) (iU i) (l i) (μM i)) →
    ∀ (n : I → ℕ) (e : ∀ i, (Fin (n i) → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (P i))
      (β : ∀ i, (Fin (n i) → ℝ) → ℝ),
      (∀ i, Continuous (β i) ∧ HasCompactSupport (β i) ∧ (∀ y, 0 ≤ β i y) ∧
        ∫ y, β i y = 1) →
    ∀ {nG : ℕ} (eG : (Fin nG → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G) (κ : ℝ≥0) (hκ : κ ≠ 0)
      (m : I → ℕ) (er : ∀ i, (Fin (m i) → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (p i)),
      IsSplitCentreChart hG eG κ → (∀ i, IsRelativeParameterChart (p i) eG (er i) (e i)) →
    ∀ (T : I → I → Type) [∀ i i', Fintype (T i i')]
      (w : ∀ i i', T i i' → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X))
      (cw : ∀ i i', T i i' → (M i' ⟶ M i)),
      (∀ i i' t, IsWeylConjugation (p i) (l i) (p i') (l i') (w i i' t) (cw i i' t)) →
      (∀ i i', Function.Injective (fun t => weylParameter (l i) (cw i i' t) (π i'))) →
      (∀ i i', ∀ s ∈ weylParameterSet (p i) (l i) (p i') (l i') (π i'),
        ∃ t, weylParameter (l i) (cw i i' t) (π i') = s) →
      (∀ i i', Nonempty (T i i')) →
    ∀ (τ : ∀ i i', T i i' → (Fin (m i) → ℝ) → (Fin (m i') → ℝ)),
      (∀ i i' t y, (er i' (τ i i' t y) : RealCharacterParameter F (P i')) =
        realWeylParameter (l i) (cw i i' t) (π i') (er i y)) →
    ∀ (hτ : ∀ i i' t, MeasurePreserving (τ i i' t) volume volume),
    let nP : I → ℕ := fun i => ∑ i', Fintype.card (T i i')
    ∀ (Mop : ∀ i i', T i i' → (Fin (n i) → ℝ) →
        inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i)
            (e i) (β i) →L[ℂ]
          inducedHilbertSpace K (hK i').isCompact rho hsmooth hcalc (p i') (iU i') (l i')
            (μM i') (e i') (β i')),
      (∀ i i' t, IsImaginaryIntertwiningOperator (hK i) (hK i') rho hsmooth hcalc (iU i) (l i)
        (a i) (r i) (hA i) (hT i) (iU i') (l i') (π i') (w i i' t) (cw i i' t) (μM i) (μM i')
        (e i) (e i') (β i) (β i') (Mop i i' t)) →
    ∃ Ebar : relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ hκ
        T er τ hτ Mop →ₗᵢ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G),
      (Submodule.span ℂ {Φ : relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m
          nP κ hκ T er τ hτ Mop |
            ∃ k v c, IsRelativeSmoothCompactFamily hK rho hsmooth hcalc iU l μM n e β m nP κ
              k v c Φ.1}).topologicalClosure = ⊤ ∧
      (∀ (Φ : relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ hκ
            T er τ hτ Mop)
          (k : I → ℕ) (v : ∀ i, Fin (k i) → AdelicGroupPoints F G → ℂ)
          (c : ∀ i, Fin (k i) → (Fin (m i) → ℝ) → ℂ),
        IsRelativeSmoothCompactFamily hK rho hsmooth hcalc iU l μM n e β m nP κ k v c Φ.1 →
        ∀ (E : ∀ i, Fin (k i) → ComplexCharacterParameter F (P i) → AdelicGroupPoints F G → ℂ)
          (D : ∀ i, Set (ComplexCharacterParameter F (P i))),
          (∀ i, Set.range (imaginaryParameter F (P i)) ⊆ D i) →
          (∀ i j g, IsMeromorphicInCoordinatesOn (fun lam => E i j lam g) (D i)) →
          (∀ i j, ∃ R : ℝ, ∀ lam, (r i).IsRegularParameter (hA i) (hT i) R lam →
            E i j lam = (hK i).eisensteinSeries (v i j) lam) →
          ⇑(Ebar Φ) =ᵐ[RestrictionSplitCentre.canonicalMeasure F G] fun y => ∑ i,
            ((nP i : ℂ))⁻¹ * ∫ x, ∑ j, c i j x *
              E i j (imaginaryParameter F (P i) (er i x : RealCharacterParameter F (P i))) y.out
              ∂((κ : ℝ≥0∞) • spectralMeasure (m i))) ∧
      ∀ i, LinearMap.range Ebar.toLinearMap =
        parabolicSpectrum (hK i) rho hsmooth hcalc (iU i) (l i) (r i) (hA i) (hT i)

set_option synthInstance.maxHeartbeats 400000 in
/-- The spectral transform on `[G]` for arbitrary coordinates (Getz–Hahn (10.22)–(10.24) with
an unnormalized `dλ`): the data and hypotheses of `RelativeSpectralTransformStatement` without
the compatibility of the coordinates `er i`, `e i` with each other and with the Haar measure of
`A_G`, and with `dλ = spectralMeasure (m i)` in the coordinates `er i`. Then there are `κ > 0`
and a linear isometry `Ē` from the Weyl-compatible families into `L²([G])` such that the smooth
compactly supported families are dense, the integral
`∑ i, n_i⁻¹ ∫ ∑ j, c i j λ • E(v i j, λ) dλ` of each of them is `κ Ē(F)`, and the range of
`Ē` is the space `parabolicSpectrum` of each `P i`. So a change of the normalizations multiplies
the transform by a positive constant. -/
def RelativeSpectralTransformScaleStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (_hG : IsConnectedReductive G) (I : Type) [Fintype I]
    (P M U : I → GroupScheme (Spec (CommRingCat.of F)))
    (A : I → CommGroupScheme (Spec (CommRingCat.of F)))
    [∀ i, IsAffine (P i).X.left] [∀ i, IsAffine (M i).X.left]
    [∀ i, LocallyOfFiniteType (M i).X.hom] [∀ i, IsAffine (U i).X.left]
    (p : ∀ i, P i ⟶ G) [∀ i, IsClosedImmersion (p i).hom.hom.left] (iU : ∀ i, U i ⟶ P i)
    (l : ∀ i, M i ⟶ P i) [∀ i, IsClosedImmersion (iU i ≫ p i).hom.hom.left]
    (a : ∀ i, (A i).toGrp ⟶ M i) (r : ∀ i, ParabolicRootPresentation (p i) (l i) (a i))
    [∀ i, Mono (r i).data.i.hom.hom.left] [∀ i, Fintype (relativeWeylGroup (r i).data.i)]
    [∀ i, Mono (CommGroupScheme.groupHom (r i).data.f).hom.hom.left]
    (hA : ∀ i, IsSplitTorus (A i).toGrp) (hT : ∀ i, IsSplitTorus (r i).data.T.toGrp)
    (π : ∀ i, P i ⟶ M i),
    haveI : ∀ i, LocallyOfFiniteType (P i).X.hom := fun i =>
      IsClosedSubgroup.locallyOfFiniteType (j := p i)
        (inferInstance : IsClosedImmersion (p i).hom.hom.left)
    (∀ i, LeviSubgroup.IsGeometricUnipotentRadical (iU i)) →
    (∀ i, IsIso (subgroupMultiplication (l i) (iU i))) → (∀ i, l i ≫ π i = 𝟙 (M i)) →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : ∀ i, IsIwasawaCompact (p i) K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth),
      IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
    ∀ (P₀ : GroupScheme (Spec (CommRingCat.of F))) [IsAffine P₀.X.left] (p₀ : P₀ ⟶ G)
      [IsClosedImmersion p₀.hom.hom.left],
      IsMinimalParabolicSubgroup p₀ → IsIwasawaCompact p₀ K →
      (∀ i, SubgroupFunctor.range p₀ ≤ SubgroupFunctor.range (p i)) →
    ∀ (μM : ∀ i, Measure (AdelicGroupPoints F (M i))) [∀ i, (μM i).IsHaarMeasure],
      (∀ i, IsIwasawaCompatibleMeasure K (hK i).isCompact (p i) (iU i) (l i) (μM i)) →
    ∀ (n : I → ℕ) (e : ∀ i, (Fin (n i) → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (P i))
      (β : ∀ i, (Fin (n i) → ℝ) → ℝ),
      (∀ i, Continuous (β i) ∧ HasCompactSupport (β i) ∧ (∀ y, 0 ≤ β i y) ∧
        ∫ y, β i y = 1) →
    ∀ (m : I → ℕ) (er : ∀ i, (Fin (m i) → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (p i))
      (T : I → I → Type) [∀ i i', Fintype (T i i')]
      (w : ∀ i i', T i i' → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X))
      (cw : ∀ i i', T i i' → (M i' ⟶ M i)),
      (∀ i i' t, IsWeylConjugation (p i) (l i) (p i') (l i') (w i i' t) (cw i i' t)) →
      (∀ i i', Function.Injective (fun t => weylParameter (l i) (cw i i' t) (π i'))) →
      (∀ i i', ∀ s ∈ weylParameterSet (p i) (l i) (p i') (l i') (π i'),
        ∃ t, weylParameter (l i) (cw i i' t) (π i') = s) →
      (∀ i i', Nonempty (T i i')) →
    ∀ (τ : ∀ i i', T i i' → (Fin (m i) → ℝ) → (Fin (m i') → ℝ)),
      (∀ i i' t y, (er i' (τ i i' t y) : RealCharacterParameter F (P i')) =
        realWeylParameter (l i) (cw i i' t) (π i') (er i y)) →
    ∀ (hτ : ∀ i i' t, MeasurePreserving (τ i i' t) volume volume),
    let nP : I → ℕ := fun i => ∑ i', Fintype.card (T i i')
    ∀ (Mop : ∀ i i', T i i' → (Fin (n i) → ℝ) →
        inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i)
            (e i) (β i) →L[ℂ]
          inducedHilbertSpace K (hK i').isCompact rho hsmooth hcalc (p i') (iU i') (l i')
            (μM i') (e i') (β i')),
      (∀ i i' t, IsImaginaryIntertwiningOperator (hK i) (hK i') rho hsmooth hcalc (iU i) (l i)
        (a i) (r i) (hA i) (hT i) (iU i') (l i') (π i') (w i i' t) (cw i i' t) (μM i) (μM i')
        (e i) (e i') (β i) (β i') (Mop i i' t)) →
    ∃ κ : ℝ, 0 < κ ∧
    ∃ Ebar : relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP 1 one_ne_zero
        T er τ hτ Mop →ₗᵢ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G),
      (Submodule.span ℂ {Φ : relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m
          nP 1 one_ne_zero T er τ hτ Mop |
            ∃ k v c, IsRelativeSmoothCompactFamily hK rho hsmooth hcalc iU l μM n e β m nP 1
              k v c Φ.1}).topologicalClosure = ⊤ ∧
      (∀ (Φ : relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP 1 one_ne_zero
            T er τ hτ Mop)
          (k : I → ℕ) (v : ∀ i, Fin (k i) → AdelicGroupPoints F G → ℂ)
          (c : ∀ i, Fin (k i) → (Fin (m i) → ℝ) → ℂ),
        IsRelativeSmoothCompactFamily hK rho hsmooth hcalc iU l μM n e β m nP 1 k v c Φ.1 →
        ∀ (E : ∀ i, Fin (k i) → ComplexCharacterParameter F (P i) → AdelicGroupPoints F G → ℂ)
          (D : ∀ i, Set (ComplexCharacterParameter F (P i))),
          (∀ i, Set.range (imaginaryParameter F (P i)) ⊆ D i) →
          (∀ i j g, IsMeromorphicInCoordinatesOn (fun lam => E i j lam g) (D i)) →
          (∀ i j, ∃ R : ℝ, ∀ lam, (r i).IsRegularParameter (hA i) (hT i) R lam →
            E i j lam = (hK i).eisensteinSeries (v i j) lam) →
          ⇑((κ : ℂ) • Ebar Φ) =ᵐ[RestrictionSplitCentre.canonicalMeasure F G] fun y => ∑ i,
            ((nP i : ℂ))⁻¹ * ∫ x, ∑ j, c i j x *
              E i j (imaginaryParameter F (P i) (er i x : RealCharacterParameter F (P i))) y.out
              ∂(spectralMeasure (m i))) ∧
      ∀ i, LinearMap.range Ebar.toLinearMap =
        parabolicSpectrum (hK i) rho hsmooth hcalc (iU i) (l i) (r i) (hA i) (hT i)

/-- Compatible coordinates exist (so `RelativeSpectralTransformStatement` is not vacuous): for a
finite family of standard parabolics `P i = M i ⋉ U i` (containing a minimal parabolic `P₀`) of
a connected reductive group with Levi projections `π i` and enumerations `(w i i' t, cw i i' t)`
of the sets `Ω(P i, P i')`, there are coordinates `eG` of `𝔞_G^*` and `κ ≠ 0` with
`IsSplitCentreChart hG eG κ`, coordinates `er i` of `(𝔞_{M i}^G)^*` and `e i` of
`X^*(P i) ⊗ ℝ` adapted to `eG`, and maps `τ i i' t` with `er i' (τ i i' t y) = w (er i y)` that
preserve Lebesgue measure. -/
def RelativeSpectralChartExistenceStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (I : Type) [Fintype I]
    (P M U : I → GroupScheme (Spec (CommRingCat.of F)))
    (A : I → CommGroupScheme (Spec (CommRingCat.of F)))
    [∀ i, IsAffine (P i).X.left] [∀ i, IsAffine (M i).X.left]
    [∀ i, LocallyOfFiniteType (M i).X.hom] [∀ i, IsAffine (U i).X.left]
    (p : ∀ i, P i ⟶ G) [∀ i, IsClosedImmersion (p i).hom.hom.left] (iU : ∀ i, U i ⟶ P i)
    (l : ∀ i, M i ⟶ P i) [∀ i, IsClosedImmersion (iU i ≫ p i).hom.hom.left]
    (a : ∀ i, (A i).toGrp ⟶ M i) (r : ∀ i, ParabolicRootPresentation (p i) (l i) (a i))
    [∀ i, Mono (r i).data.i.hom.hom.left] [∀ i, Fintype (relativeWeylGroup (r i).data.i)]
    [∀ i, Mono (CommGroupScheme.groupHom (r i).data.f).hom.hom.left]
    (_hA : ∀ i, IsSplitTorus (A i).toGrp) (_hT : ∀ i, IsSplitTorus (r i).data.T.toGrp)
    (π : ∀ i, P i ⟶ M i),
    (∀ i, LeviSubgroup.IsGeometricUnipotentRadical (iU i)) →
    (∀ i, IsIso (subgroupMultiplication (l i) (iU i))) → (∀ i, l i ≫ π i = 𝟙 (M i)) →
    ∀ (P₀ : GroupScheme (Spec (CommRingCat.of F))) [IsAffine P₀.X.left] (p₀ : P₀ ⟶ G)
      [IsClosedImmersion p₀.hom.hom.left],
      IsMinimalParabolicSubgroup p₀ →
      (∀ i, SubgroupFunctor.range p₀ ≤ SubgroupFunctor.range (p i)) →
    ∀ (T : I → I → Type) [∀ i i', Fintype (T i i')]
      (w : ∀ i i', T i i' → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X))
      (cw : ∀ i i', T i i' → (M i' ⟶ M i)),
      (∀ i i' t, IsWeylConjugation (p i) (l i) (p i') (l i') (w i i' t) (cw i i' t)) →
      (∀ i i', Function.Injective (fun t => weylParameter (l i) (cw i i' t) (π i'))) →
      (∀ i i', ∀ s ∈ weylParameterSet (p i) (l i) (p i') (l i') (π i'),
        ∃ t, weylParameter (l i) (cw i i' t) (π i') = s) →
    ∃ (nG : ℕ) (eG : (Fin nG → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G) (κ : ℝ≥0) (m n : I → ℕ)
      (er : ∀ i, (Fin (m i) → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (p i))
      (e : ∀ i, (Fin (n i) → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (P i))
      (τ : ∀ i i', T i i' → (Fin (m i) → ℝ) → (Fin (m i') → ℝ)),
      κ ≠ 0 ∧ IsSplitCentreChart hG eG κ ∧
      (∀ i, IsRelativeParameterChart (p i) eG (er i) (e i)) ∧
      (∀ i i' t y, (er i' (τ i i' t y) : RealCharacterParameter F (P i')) =
        realWeylParameter (l i) (cw i i' t) (π i') (er i y)) ∧
      ∀ i i' t, MeasurePreserving (τ i i' t) volume volume

end Langlands.Global
