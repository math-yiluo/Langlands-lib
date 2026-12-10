import Langlands.Global.AdelicRelativeSpectralTransformGram
import Langlands.Global.AdelicSpectralTransformProof
import Langlands.Global.AdelicSpectralTransformReduction
import Langlands.Global.AdelicRelativeSpectralTransformStatement

/-! # The relative transform: Arthur's formula, closedness and the Gram identity -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal NNReal

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
  Langlands.Analysis.Meromorphic RestrictionSplitCentre

section Sum

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {I : Type} [Fintype I] {P : I → GroupScheme (Spec (CommRingCat.of F))}
  [∀ i, IsAffine (P i).X.left] [∀ i, LocallyOfFiniteType (P i).X.hom]
  {p : ∀ i, P i ⟶ G}

/-- The transform `θ(g) = ∑ i, n_i⁻¹ ∫ ∑ j, c i j(y) E_{ij}(i er_i(y))(g) dλ` of coefficients
`c i j` on the relative parameters, with `dλ = κ • spectralMeasure (m i)`. -/
def relativeTransformSum {m : I → ℕ}
    (er : ∀ i, (Fin (m i) → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (p i)) (nP : I → ℕ)
    (κ : ℝ≥0) {k : I → ℕ} (c : ∀ i, Fin (k i) → (Fin (m i) → ℝ) → ℂ)
    (E : ∀ i, Fin (k i) → ComplexCharacterParameter F (P i) → AdelicGroupPoints F G → ℂ)
    (g : AdelicGroupPoints F G) : ℂ :=
  ∑ i, ((nP i : ℂ))⁻¹ * ∫ x, ∑ j, c i j x *
    E i j (imaginaryParameter F (P i) (er i x : RealCharacterParameter F (P i))) g
    ∂((κ : ℝ≥0∞) • spectralMeasure (m i))

end Sum

section Transform

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {I : Type} [Fintype I] {P M U : I → GroupScheme (Spec (CommRingCat.of F))}
  {A : I → CommGroupScheme (Spec (CommRingCat.of F))}
  [∀ i, IsAffine (P i).X.left] [∀ i, LocallyOfFiniteType (P i).X.hom]
  [∀ i, IsAffine (M i).X.left] [∀ i, LocallyOfFiniteType (M i).X.hom]
  [∀ i, IsAffine (U i).X.left]
  {p : ∀ i, P i ⟶ G} [∀ i, IsClosedImmersion (p i).hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : ∀ i, IsIwasawaCompact (p i) K) {N d : ℕ}
  (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth) (iU : ∀ i, U i ⟶ P i)
  {l : ∀ i, M i ⟶ P i} {n : I → ℕ}
  {e : ∀ i, (Fin (n i) → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (P i)}
  {m : I → ℕ} (nP : I → ℕ) {κ : ℝ≥0}
  {a : ∀ i, (A i).toGrp ⟶ M i} (r : ∀ i, ParabolicRootPresentation (p i) (l i) (a i))
  [∀ i, Mono (r i).data.i.hom.hom.left] [∀ i, Fintype (relativeWeylGroup (r i).data.i)]
  [∀ i, Mono (CommGroupScheme.groupHom (r i).data.f).hom.hom.left]
  (hA : ∀ i, IsSplitTorus (A i).toGrp) (hT : ∀ i, IsSplitTorus (r i).data.T.toGrp)
  (hG : IsConnectedReductive G) {nG : ℕ} {eG : (Fin nG → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G}
  {er : ∀ i, (Fin (m i) → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (p i)}

/-- **Arthur's formula for a lifted family.** For adapted charts, `κ ≠ 0` and a nonzero smooth
compactly supported `b`, the function on `G(F) \ G(𝔸)` given by Arthur's formula for the coefficients
`c i j(y) b(z)` (in chart coordinates `(y, z)` of `i𝔞_P^*`) is the quotient lift by the profile of
`b` of `y ↦ κ⁻¹ θ(y.out)`, `θ = relativeTransformSum`. -/
theorem relativeArthurFormula_eq
    (hU : ∀ i, LeviSubgroup.IsGeometricUnipotentRadical (iU i))
    (hchart : ∀ i, IsRelativeParameterChart (p i) eG (er i) (e i)) (hκ : κ ≠ 0)
    {b : (Fin nG → ℝ) → ℂ} (hbs : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (hb0 : b ≠ 0) {k : I → ℕ} (v : ∀ i, Fin (k i) → AdelicGroupPoints F G → ℂ)
    (c : ∀ i, Fin (k i) → (Fin (m i) → ℝ) → ℂ)
    (hv : ∀ i j, IsSquareIntegrableInducedForm K (hK i).isCompact rho hsmooth hcalc (p i) (iU i)
      (l i) (v i j))
    (hc : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (c i j) ∧ HasCompactSupport (c i j))
    (E : ∀ i, Fin (k i) → ComplexCharacterParameter F (P i) → AdelicGroupPoints F G → ℂ)
    (D : ∀ i, Set (ComplexCharacterParameter F (P i)))
    (hD : ∀ i, Set.range (imaginaryParameter F (P i)) ⊆ D i)
    (hE : ∀ i j g, IsMeromorphicInCoordinatesOn (fun lam => E i j lam g) (D i))
    (hreg : ∀ i j, ∃ R : ℝ, ∀ lam, (r i).IsRegularParameter (hA i) (hT i) R lam →
      E i j lam = (hK i).eisensteinSeries (v i j) lam) :
    (fun y : RationalQuotient F G => ∑ i, ((nP i : ℂ))⁻¹ * ∫ x, ∑ j,
        (c i j (relativeChartInverse (r i) hG eG (er i) (e i) x).1 *
          b (relativeChartInverse (r i) hG eG (er i) (e i) x).2) *
          E i j (imaginaryParameter F (P i) (e i x)) y.out ∂(spectralMeasure (n i))) =
      ambientProfileQuotientLift hG eG b
        (fun y => ((κ : ℝ) : ℂ)⁻¹ * relativeTransformSum er nP κ c E y.out) := by
  have hrep : ∀ (f : CanonicalQuotient F G → ℂ) (g : AdelicGroupPoints F G),
      ambientProfileQuotientLift hG eG b f (LeftCosetSpace.mk (rationalSubgroup F G) g) =
        ambientWavePacketProfile eG b g *
          f (LeftCosetSpace.mk (canonicalRationalSubgroup F G) g) :=
    (wavePacketProductPairing F G hG eG b hbs hbc hb0).2.1
  have hdesc (g : AdelicGroupPoints F G) :
      (fun g => ((κ : ℝ) : ℂ)⁻¹ * relativeTransformSum er nP κ c E g)
          (LeftCosetSpace.mk (canonicalRationalSubgroup F G) g).out =
        (fun g => ((κ : ℝ) : ℂ)⁻¹ * relativeTransformSum er nP κ c E g) g := by
    simp only [relativeTransformSum]
    rw [relativeTransformSum_descent iU r hA hT hG hK hU rho hsmooth hcalc er nP κ c v E D
      hv hc hD hE hreg g]
  rw [ambientProfileQuotientLift_eq_of_descent hG eG b hrep
    (fun g => ((κ : ℝ) : ℂ)⁻¹ * relativeTransformSum er nP κ c E g) hdesc]
  funext q
  exact sum_integral_relativeChartInverse_coefficients r hA hT hG hK hchart nP hκ b c v E D hD
    hE hreg q.out

end Transform

section Closed

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {I : Type} [Fintype I] {P M U : I → GroupScheme (Spec (CommRingCat.of F))}
  [∀ i, IsAffine (P i).X.left] [∀ i, LocallyOfFiniteType (P i).X.hom]
  [∀ i, IsAffine (M i).X.left] [∀ i, LocallyOfFiniteType (M i).X.hom]
  {p : ∀ i, P i ⟶ G} {K : Subgroup (AdelicGroupPoints F G)}

omit [Fintype I] in
set_option synthInstance.maxHeartbeats 400000 in
/-- The Weyl-compatible families on the relative parameters form a closed subspace. -/
theorem isClosed_relativeSymmetricFamilySpace (hK : ∀ i, IsIwasawaCompact (p i) K) {N d : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (iU : ∀ i, U i ⟶ P i)
    (l : ∀ i, M i ⟶ P i) (μM : ∀ i, Measure (AdelicGroupPoints F (M i))) (n : I → ℕ)
    (e : ∀ i, (Fin (n i) → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (P i))
    (β : ∀ i, (Fin (n i) → ℝ) → ℝ) (m : I → ℕ) (nP : I → ℕ) {κ : ℝ≥0} (hκ : κ ≠ 0)
    (T : I → I → Type)
    (er : ∀ i, (Fin (m i) → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (p i))
    (τ : ∀ i i', T i i' → (Fin (m i) → ℝ) → (Fin (m i') → ℝ))
    (hτ : ∀ i i' t, MeasurePreserving (τ i i' t) volume volume)
    (Mop : ∀ i i', T i i' → (Fin (n i) → ℝ) →
      inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i) (e i)
          (β i) →L[ℂ]
        inducedHilbertSpace K (hK i').isCompact rho hsmooth hcalc (p i') (iU i') (l i')
          (μM i') (e i') (β i')) :
    IsClosed (relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ hκ T er τ
      hτ Mop : Set (relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ)) := by
  have hc : ∀ j, ((nP j : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞) ≠ 0 := fun j =>
    mul_ne_zero (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)) (ENNReal.coe_ne_zero.2 hκ)
  exact isClosed_setOf_forall_ae_intertwined
    (fun i (Φ : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ) => Φ i)
    (fun i => PiLp.continuous_apply 2 _ i) τ
    (fun i i' t y => Mop i i' t ((e i).symm (er i y : RealCharacterParameter F (P i))))
    (fun i i' t => tendsto_ae_smul_spectralMeasure (hτ i i' t) (hc i'))
    (fun i => ae_spectralMeasure_le_smul (m i) (hc i))

omit [Fintype I] in
set_option synthInstance.maxHeartbeats 400000 in
/-- The space of Weyl-compatible families on the relative parameters is complete. -/
theorem completeSpace_relativeSymmetricFamilySpace (hK : ∀ i, IsIwasawaCompact (p i) K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (iU : ∀ i, U i ⟶ P i)
    (l : ∀ i, M i ⟶ P i) (μM : ∀ i, Measure (AdelicGroupPoints F (M i))) (n : I → ℕ)
    (e : ∀ i, (Fin (n i) → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (P i))
    (β : ∀ i, (Fin (n i) → ℝ) → ℝ) (m : I → ℕ) (nP : I → ℕ) {κ : ℝ≥0} (hκ : κ ≠ 0)
    (T : I → I → Type)
    (er : ∀ i, (Fin (m i) → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (p i))
    (τ : ∀ i i', T i i' → (Fin (m i) → ℝ) → (Fin (m i') → ℝ))
    (hτ : ∀ i i' t, MeasurePreserving (τ i i' t) volume volume)
    (Mop : ∀ i i', T i i' → (Fin (n i) → ℝ) →
      inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i) (e i)
          (β i) →L[ℂ]
        inducedHilbertSpace K (hK i').isCompact rho hsmooth hcalc (p i') (iU i') (l i')
          (μM i') (e i') (β i')) :
    CompleteSpace (relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ hκ T er
      τ hτ Mop) := by
  have : ∀ i, CompleteSpace (inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i)
      (iU i) (l i) (μM i) (e i) (β i)) := fun i => by
    unfold inducedHilbertSpace
    infer_instance
  exact (isClosed_relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP hκ T er τ
    hτ Mop).completeSpace_coe

end Closed

/-- A continuous compactly supported function is square integrable for every finite multiple of
`spectralMeasure`. -/
theorem memLp_smul_spectralMeasure {n : ℕ} {c : ℝ≥0∞} (hc : c ≠ ⊤) {H : Type*}
    [NormedAddCommGroup H] {b : (Fin n → ℝ) → H} (hb : Continuous b) (hbc : HasCompactSupport b) :
    MemLp b 2 (c • spectralMeasure n) := by
  have h1 : IsFiniteMeasureOnCompacts (spectralMeasure n) := by
    unfold spectralMeasure
    refine IsFiniteMeasureOnCompacts.smul _ (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 ?_))
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have := IsFiniteMeasureOnCompacts.smul (spectralMeasure n) hc
  exact hb.memLp_of_hasCompactSupport hbc

set_option maxHeartbeats 1000000

section Gram

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {I : Type} [Fintype I] {P M U : I → GroupScheme (Spec (CommRingCat.of F))}
  {A : I → CommGroupScheme (Spec (CommRingCat.of F))}
  [∀ i, IsAffine (P i).X.left] [∀ i, LocallyOfFiniteType (P i).X.hom]
  [∀ i, IsAffine (M i).X.left] [∀ i, LocallyOfFiniteType (M i).X.hom]
  [∀ i, IsAffine (U i).X.left]
  {p : ∀ i, P i ⟶ G} [∀ i, IsClosedImmersion (p i).hom.hom.left]
  {iU : ∀ i, U i ⟶ P i} {l : ∀ i, M i ⟶ P i}
  [∀ i, IsClosedImmersion (iU i ≫ p i).hom.hom.left]
  {a : ∀ i, (A i).toGrp ⟶ M i} {r : ∀ i, ParabolicRootPresentation (p i) (l i) (a i)}
  [∀ i, Mono (r i).data.i.hom.hom.left] [∀ i, Fintype (relativeWeylGroup (r i).data.i)]
  [∀ i, Mono (CommGroupScheme.groupHom (r i).data.f).hom.hom.left]
  {π : ∀ i, P i ⟶ M i} {K : Subgroup (AdelicGroupPoints F G)} {N d : ℕ}
  {μM : ∀ i, Measure (AdelicGroupPoints F (M i))} [∀ i, (μM i).IsHaarMeasure]
  {n : I → ℕ} {e : ∀ i, (Fin (n i) → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (P i)}
  {β : ∀ i, (Fin (n i) → ℝ) → ℝ}
  {nG : ℕ} {eG : (Fin nG → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G} {κ : ℝ≥0}
  {m : I → ℕ} {er : ∀ i, (Fin (m i) → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (p i)}
  {T : I → I → Type} [∀ i i', Fintype (T i i')]
  {w : ∀ i i', T i i' → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)}
  {cw : ∀ i i', T i i' → (M i' ⟶ M i)}
  {τ : ∀ i i', T i i' → (Fin (m i) → ℝ) → (Fin (m i') → ℝ)}

set_option synthInstance.maxHeartbeats 400000 in
/-- **Gram identities of the relative transform.** For two smooth compactly supported
Weyl-compatible families `Φ₁`, `Φ₂` on the relative parameters, with coefficients `c₁`, `c₂` and
Eisenstein continuations `E₁`, `E₂`, the transforms `θ_k = relativeTransformSum er nP κ c_k E_k`
are square integrable on `[G]` and `∫_{[G]} conj θ₁ · θ₂ = ⟪Φ₁, Φ₂⟫`. -/
theorem relativeTransformSum_gram (hA : ∀ i, IsSplitTorus (A i).toGrp)
    (hT : ∀ i, IsSplitTorus (r i).data.T.toGrp) (hG : IsConnectedReductive G)
    (hU : ∀ i, LeviSubgroup.IsGeometricUnipotentRadical (iU i))
    (hiso : ∀ i, IsIso (subgroupMultiplication (l i) (iU i))) (hπ : ∀ i, l i ≫ π i = 𝟙 (M i))
    (hK : ∀ i, IsIwasawaCompact (p i) K) (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth)
    (hKmax : IsMaximalCompactSubgroup F G K) (hrho : IsClosedSubgroup rho)
    (hμ : ∀ i, IsIwasawaCompatibleMeasure K (hK i).isCompact (p i) (iU i) (l i) (μM i))
    (hβ : ∀ i, Continuous (β i) ∧ HasCompactSupport (β i) ∧ (∀ y, 0 ≤ β i y) ∧
      ∫ y, β i y = 1)
    (hκ : κ ≠ 0) (hsplit : IsSplitCentreChart hG eG κ)
    (hchart : ∀ i, IsRelativeParameterChart (p i) eG (er i) (e i))
    (hwc : ∀ i i' t, IsWeylConjugation (p i) (l i) (p i') (l i') (w i i' t) (cw i i' t))
    (hinj : ∀ i i', Function.Injective (fun t => weylParameter (l i) (cw i i' t) (π i')))
    (hsurj : ∀ i i', ∀ s ∈ weylParameterSet (p i) (l i) (p i') (l i') (π i'),
      ∃ t, weylParameter (l i) (cw i i' t) (π i') = s)
    (hτrel : ∀ i i' t y, (er i' (τ i i' t y) : RealCharacterParameter F (P i')) =
      realWeylParameter (l i) (cw i i' t) (π i') (er i y))
    (hτ : ∀ i i' t, MeasurePreserving (τ i i' t) volume volume)
    (Mop : ∀ i i', T i i' → (Fin (n i) → ℝ) →
      inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i) (e i)
          (β i) →L[ℂ]
        inducedHilbertSpace K (hK i').isCompact rho hsmooth hcalc (p i') (iU i') (l i')
          (μM i') (e i') (β i'))
    (hMop : ∀ i i' t, IsImaginaryIntertwiningOperator (hK i) (hK i') rho hsmooth hcalc (iU i)
      (l i) (a i) (r i) (hA i) (hT i) (iU i') (l i') (π i') (w i i' t) (cw i i' t) (μM i) (μM i')
      (e i) (e i') (β i) (β i') (Mop i i' t))
    (Φ₁ Φ₂ : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m
      (fun i => ∑ i', Fintype.card (T i i')) κ)
    (hm₁ : Φ₁ ∈ relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m
      (fun i => ∑ i', Fintype.card (T i i')) κ hκ T er τ hτ Mop)
    (hm₂ : Φ₂ ∈ relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m
      (fun i => ∑ i', Fintype.card (T i i')) κ hκ T er τ hτ Mop)
    {k₁ : I → ℕ} {v₁ : ∀ i, Fin (k₁ i) → AdelicGroupPoints F G → ℂ}
    {c₁ : ∀ i, Fin (k₁ i) → (Fin (m i) → ℝ) → ℂ}
    (hΦ₁ : IsRelativeSmoothCompactFamily hK rho hsmooth hcalc iU l μM n e β m
      (fun i => ∑ i', Fintype.card (T i i')) κ k₁ v₁ c₁ Φ₁)
    (E₁ : ∀ i, Fin (k₁ i) → ComplexCharacterParameter F (P i) → AdelicGroupPoints F G → ℂ)
    (D₁ : ∀ i, Set (ComplexCharacterParameter F (P i)))
    (hD₁ : ∀ i, Set.range (imaginaryParameter F (P i)) ⊆ D₁ i)
    (hE₁ : ∀ i j g, IsMeromorphicInCoordinatesOn (fun lam => E₁ i j lam g) (D₁ i))
    (hreg₁ : ∀ i j, ∃ R : ℝ, ∀ lam, (r i).IsRegularParameter (hA i) (hT i) R lam →
      E₁ i j lam = (hK i).eisensteinSeries (v₁ i j) lam)
    {k₂ : I → ℕ} {v₂ : ∀ i, Fin (k₂ i) → AdelicGroupPoints F G → ℂ}
    {c₂ : ∀ i, Fin (k₂ i) → (Fin (m i) → ℝ) → ℂ}
    (hΦ₂ : IsRelativeSmoothCompactFamily hK rho hsmooth hcalc iU l μM n e β m
      (fun i => ∑ i', Fintype.card (T i i')) κ k₂ v₂ c₂ Φ₂)
    (E₂ : ∀ i, Fin (k₂ i) → ComplexCharacterParameter F (P i) → AdelicGroupPoints F G → ℂ)
    (D₂ : ∀ i, Set (ComplexCharacterParameter F (P i)))
    (hD₂ : ∀ i, Set.range (imaginaryParameter F (P i)) ⊆ D₂ i)
    (hE₂ : ∀ i j g, IsMeromorphicInCoordinatesOn (fun lam => E₂ i j lam g) (D₂ i))
    (hreg₂ : ∀ i j, ∃ R : ℝ, ∀ lam, (r i).IsRegularParameter (hA i) (hT i) R lam →
      E₂ i j lam = (hK i).eisensteinSeries (v₂ i j) lam) :
    MemLp (fun y : CanonicalQuotient F G =>
        relativeTransformSum er (fun i => ∑ i', Fintype.card (T i i')) κ c₁ E₁
        y.out) 2 (canonicalMeasure F G) ∧
      ∫ y, (starRingEnd ℂ)
          (relativeTransformSum er (fun i => ∑ i', Fintype.card (T i i')) κ c₁ E₁ y.out) *
          relativeTransformSum er (fun i => ∑ i', Fintype.card (T i i')) κ c₂ E₂ y.out
          ∂(canonicalMeasure F G) =
        inner ℂ Φ₁ Φ₂ := by
  -- `obtain`, `cases` and `subst` are avoided: type checking their motives on this goal times out.
  have hbs : ContDiff ℝ (⊤ : ℕ∞) (spectralBump nG).1 := (spectralBump nG).2.1
  have hbc : HasCompactSupport (spectralBump nG).1 := (spectralBump nG).2.2.1
  have hb0 : (spectralBump nG).1 ≠ 0 := fun h =>
    one_ne_zero ((spectralBump nG).2.2.2.symm.trans (congrFun h 0))
  have hb : MemLp (spectralBump nG).1 2 (((κ : ℝ≥0∞))⁻¹ • spectralMeasure nG) :=
    memLp_smul_spectralMeasure (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 hκ)) hbs.continuous
      hbc
  have hwA : ∀ i i' t, MeasurePreserving
      (fun x => (e i').symm (realWeylParameter (l i) (cw i i' t) (π i') (e i x))) volume volume :=
    fun i i' t => relativeChart_weyl_measurePreserving (r i) (r i') hG (hchart i) (hchart i')
      (hπ i') (hwc i i' t) (hτrel i i' t) (hτ i i' t)
  have hAr := (spectralTransform F G I P M U A p iU l a r hA hT π hG hU hiso hπ K hK rho hsmooth
    hcalc hKmax hrho μM hμ n e β hβ T w cw hwc hinj hsurj hwA).2 Mop hMop
  have hformA := hAr.choose_spec.2.1
  have hmem₁ := relativeFamilyLift_mem_symmetricFamilySpace hK rho hsmooth hcalc iU μM β _ r hG
    hA hT hU hiso hπ hKmax hrho hchart hκ hwc hτrel hτ Mop hMop hb Φ₁ hm₁
  have hmem₂ := relativeFamilyLift_mem_symmetricFamilySpace hK rho hsmooth hcalc iU μM β _ r hG
    hA hT hU hiso hπ hKmax hrho hchart hκ hwc hτrel hτ Mop hMop hb Φ₂ hm₂
  have h₁ := (hformA ⟨_, hmem₁⟩ k₁ v₁ _ (relativeFamilyLift_isSmoothCompactFamily hK rho hsmooth
    hcalc iU μM β _ r hG hchart hκ hb hbs hbc Φ₁ hΦ₁) E₁ D₁ hD₁ hE₁ hreg₁).trans
    (Filter.EventuallyEq.of_eq (relativeArthurFormula_eq hK rho hsmooth hcalc iU _ r hA hT hG hU
      hchart hκ hbs hbc hb0 v₁ c₁ hΦ₁.1 hΦ₁.2.1 E₁ D₁ hD₁ hE₁ hreg₁))
  have h₂ := (hformA ⟨_, hmem₂⟩ k₂ v₂ _ (relativeFamilyLift_isSmoothCompactFamily hK rho hsmooth
    hcalc iU μM β _ r hG hchart hκ hb hbs hbc Φ₂ hΦ₂) E₂ D₂ hD₂ hE₂ hreg₂).trans
    (Filter.EventuallyEq.of_eq (relativeArthurFormula_eq hK rho hsmooth hcalc iU _ r hA hT hG hU
      hchart hκ hbs hbc hb0 v₂ c₂ hΦ₂.1 hΦ₂.2.1 E₂ D₂ hD₂ hE₂ hreg₂))
  have hi : ∀ x y, inner ℂ (hAr.choose x) (hAr.choose y) = inner ℂ x y :=
    LinearIsometry.inner_map_map (𝕜 := ℂ)
      (E := ↥(symmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β
        (fun i => ∑ i', Fintype.card (T i i')) T cw π hwA Mop))
      (E' := Lp ℂ 2 (LeftCosetSpace.discreteQuotientMeasure (rationalSubgroup F G)
        (isDiscrete_rationalSubgroup F G) Measure.haar)) hAr.choose
  exact gram_of_ambientProfileQuotientLift_of_eq hG eG hsplit hbs hbc hb0 rfl
    (f₁ := fun y => relativeTransformSum er _ κ c₁ E₁ y.out)
    (f₂ := fun y => relativeTransformSum er _ κ c₂ E₂ y.out) h₁ h₂
    ((hi ⟨_, hmem₁⟩ ⟨_, hmem₂⟩).trans
      (inner_relativeFamilyLift hK rho hsmooth hcalc iU μM β _ r hG hchart hκ hb Φ₁ Φ₂))

end Gram

end Langlands.Global
