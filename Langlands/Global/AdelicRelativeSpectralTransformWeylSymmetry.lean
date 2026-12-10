import Langlands.Global.AdelicRelativeSpectralTransformRescale
import Langlands.Global.AdelicRelativeSpectralTransformSum
import Langlands.Global.AdelicWeylFamilyCounting
import Langlands.Global.AdelicWeylSetAssociation

/-! # Weyl symmetry of the relative transform

For Weyl-compatible families in which every pair of parabolics is associate, the relative
transform `θ = ∑ i, n_i⁻¹ ∫ ∑ j, c i j(y) E_{ij}(i er_i(y)) dλ` of a smooth compactly supported
family agrees almost everywhere on `[G]` with the transform `|Ω(P i, P i)|⁻¹ ∫ ∑ j, c i j(y)
E_{ij}(i er_i(y)) dλ` of its `i`-th component alone, for every `i`. Hence
`∫_{[G]} conj θ₁ θ₂ = (n_i / |Ω(P i, P i)|) ⟪Φ₁ i, Φ₂ i⟫` for every `i`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal NNReal InnerProductSpace

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
  Langlands.Analysis.Meromorphic RestrictionSplitCentre

section Term

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- The integral `∫ ∑ j, c j(y) E_j(i er(y))(g) dλ`, `dλ = κ • spectralMeasure m`, of one
parabolic. -/
def relativeTransformTerm {P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine P.X.left]
    [LocallyOfFiniteType P.X.hom] {p : P ⟶ G} {m : ℕ}
    (er : (Fin m → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p) (κ : ℝ≥0) {k : ℕ}
    (c : Fin k → (Fin m → ℝ) → ℂ)
    (E : Fin k → ComplexCharacterParameter F P → AdelicGroupPoints F G → ℂ)
    (g : AdelicGroupPoints F G) : ℂ :=
  ∫ x, ∑ j, c j x * E j (imaginaryParameter F P (er x : RealCharacterParameter F P)) g
    ∂((κ : ℝ≥0∞) • spectralMeasure m)

theorem relativeTransformSum_eq_sum_term {I : Type} [Fintype I]
    {P : I → GroupScheme (Spec (CommRingCat.of F))} [∀ i, IsAffine (P i).X.left]
    [∀ i, LocallyOfFiniteType (P i).X.hom] {p : ∀ i, P i ⟶ G} {m : I → ℕ}
    (er : ∀ i, (Fin (m i) → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (p i)) (nP : I → ℕ)
    (κ : ℝ≥0) {k : I → ℕ} (c : ∀ i, Fin (k i) → (Fin (m i) → ℝ) → ℂ)
    (E : ∀ i, Fin (k i) → ComplexCharacterParameter F (P i) → AdelicGroupPoints F G → ℂ)
    (g : AdelicGroupPoints F G) :
    relativeTransformSum er nP κ c E g =
      ∑ i, ((nP i : ℂ))⁻¹ * relativeTransformTerm (er i) κ (c i) (E i) g := rfl

/-- The transform of a family on one parabolic. -/
theorem relativeTransformSum_unit {P : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom] {p : P ⟶ G} {m : ℕ}
    (er : (Fin m → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p) (N : ℕ) (κ : ℝ≥0) {k : ℕ}
    (c : Fin k → (Fin m → ℝ) → ℂ)
    (E : Fin k → ComplexCharacterParameter F P → AdelicGroupPoints F G → ℂ)
    (g : AdelicGroupPoints F G) :
    relativeTransformSum (I := Unit) (P := fun _ => P) (p := fun _ => p) (m := fun _ => m)
        (k := fun _ => k) (fun _ => er) (fun _ => ∑ _u : Unit, N) κ (fun _ => c) (fun _ => E) g =
      ((N : ℂ))⁻¹ * relativeTransformTerm er κ c E g := by
  simp only [relativeTransformSum, relativeTransformTerm, Finset.univ_unique,
    Finset.sum_singleton]

end Term

section Single

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {I : Type} [Fintype I] {P M U : I → GroupScheme (Spec (CommRingCat.of F))}
  [∀ i, IsAffine (P i).X.left] [∀ i, LocallyOfFiniteType (P i).X.hom]
  [∀ i, IsAffine (M i).X.left] [∀ i, LocallyOfFiniteType (M i).X.hom]
  [∀ i, IsAffine (U i).X.left]
  {p : ∀ i, P i ⟶ G} [∀ i, IsClosedImmersion (p i).hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)}
  {hK : ∀ i, IsIwasawaCompact (p i) K} {N d : ℕ}
  {rho : MatrixRepresentation G (Fin N)} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  {hcalc : AdelicDifferentialCommutator F G hsmooth} {iU : ∀ i, U i ⟶ P i}
  {l : ∀ i, M i ⟶ P i} {μM : ∀ i, Measure (AdelicGroupPoints F (M i))} {n : I → ℕ}
  {e : ∀ i, (Fin (n i) → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (P i)}
  {β : ∀ i, (Fin (n i) → ℝ) → ℝ} {m : I → ℕ} {nP : I → ℕ} {κ : ℝ≥0}

set_option synthInstance.maxHeartbeats 400000 in
/-- The family on the single parabolic `P i` with component `Φ_i`, for the rescaled measure
`(N⁻¹ κ) λ = c (n_i⁻¹ κ) λ` on its relative parameters. -/
def relativeSingleFamily (i : I) {Nc : ℕ} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hν : ((((∑ _u : Unit, Nc : ℕ) : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) • spectralMeasure (m i) =
      c • ((((nP i : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) • spectralMeasure (m i)))
    (Φ : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ) :
    relativeSpectralFamilySpace (I := Unit) (P := fun _ => P i) (M := fun _ => M i)
      (U := fun _ => U i) (p := fun _ => p i) (fun _ => hK i) rho hsmooth hcalc (fun _ => iU i)
      (fun _ => l i) (fun _ => μM i) (fun _ => n i) (fun _ => e i) (fun _ => β i) (fun _ => m i)
      (fun _ => ∑ _u : Unit, Nc) κ :=
  WithLp.toLp 2 fun _ => lpRescale hc hν (Φ i)

set_option synthInstance.maxHeartbeats 400000 in
theorem relativeSingleFamily_apply (i : I) {Nc : ℕ} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hν : ((((∑ _u : Unit, Nc : ℕ) : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) • spectralMeasure (m i) =
      c • ((((nP i : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) • spectralMeasure (m i)))
    (Φ : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ) (u : Unit) :
    relativeSingleFamily i hc hν Φ u = lpRescale hc hν (Φ i) := rfl

set_option synthInstance.maxHeartbeats 400000 in
theorem inner_relativeSingleFamily (i : I) {Nc : ℕ} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hν : ((((∑ _u : Unit, Nc : ℕ) : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) • spectralMeasure (m i) =
      c • ((((nP i : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) • spectralMeasure (m i)))
    (Φ Ψ : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ) :
    inner ℂ (relativeSingleFamily i hc hν Φ) (relativeSingleFamily i hc hν Ψ) =
      (c.toReal : ℂ) * inner ℂ (Φ i) (Ψ i) :=
  (PiLp.inner_apply _ _).trans ((Fintype.sum_unique _).trans (inner_lpRescale hc hν _ _))

set_option synthInstance.maxHeartbeats 400000 in
/-- The single-parabolic family of a Weyl-compatible family is Weyl-compatible for the Weyl
elements of `Ω(P i, P i)`. -/
theorem relativeSingleFamily_mem (hκ : κ ≠ 0) (T : I → I → Type)
    (er : ∀ i, (Fin (m i) → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (p i))
    (τ : ∀ i i', T i i' → (Fin (m i) → ℝ) → (Fin (m i') → ℝ))
    (hτ : ∀ i i' t, MeasurePreserving (τ i i' t) volume volume)
    (Mop : ∀ i i', T i i' → (Fin (n i) → ℝ) →
      inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i) (e i)
          (β i) →L[ℂ]
        inducedHilbertSpace K (hK i').isCompact rho hsmooth hcalc (p i') (iU i') (l i')
          (μM i') (e i') (β i'))
    (i : I) {Nc : ℕ} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hν : ((((∑ _u : Unit, Nc : ℕ) : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) • spectralMeasure (m i) =
      c • ((((nP i : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) • spectralMeasure (m i)))
    (Φ : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ)
    (hΦ : Φ ∈ relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ hκ T er τ
      hτ Mop) :
    relativeSingleFamily i hc hν Φ ∈ relativeSymmetricFamilySpace (I := Unit)
      (P := fun _ => P i) (M := fun _ => M i) (U := fun _ => U i) (p := fun _ => p i)
      (fun _ => hK i) rho hsmooth hcalc (fun _ => iU i) (fun _ => l i) (fun _ => μM i)
      (fun _ => n i) (fun _ => e i) (fun _ => β i) (fun _ => m i) (fun _ => ∑ _u : Unit, Nc) κ hκ
      (fun _ _ => T i i) (fun _ => er i) (fun _ _ => τ i i) (fun _ _ => hτ i i)
      (fun _ _ => Mop i i) := by
  intro u u' t
  have hc0 : ((((∑ _u : Unit, Nc : ℕ) : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) ≠ 0 :=
    mul_ne_zero (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)) (ENNReal.coe_ne_zero.2 hκ)
  have h1 := coeFn_lpRescale hc hν (Φ i)
  filter_upwards [hΦ i i t, (tendsto_ae_smul_spectralMeasure (hτ i i t) hc0).eventually h1,
    ae_spectralMeasure_le_smul (m i) hc0 h1] with y hy h1y h2y
  exact h1y.trans (hy.trans (congrArg (Mop i i t _) h2y.symm))

set_option synthInstance.maxHeartbeats 400000 in
/-- The single-parabolic family of a smooth compactly supported family is smooth compactly
supported, with the coefficients and vectors of the `i`-th component. -/
theorem relativeSingleFamily_isRelativeSmoothCompactFamily (i : I) {Nc : ℕ} {c : ℝ≥0∞}
    (hc : c ≠ ∞)
    (hν : ((((∑ _u : Unit, Nc : ℕ) : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) • spectralMeasure (m i) =
      c • ((((nP i : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) • spectralMeasure (m i)))
    {k : I → ℕ} {v : ∀ i, Fin (k i) → AdelicGroupPoints F G → ℂ}
    {c' : ∀ i, Fin (k i) → (Fin (m i) → ℝ) → ℂ}
    (Φ : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ)
    (hΦ : IsRelativeSmoothCompactFamily hK rho hsmooth hcalc iU l μM n e β m nP κ k v c' Φ) :
    IsRelativeSmoothCompactFamily (I := Unit) (P := fun _ => P i) (M := fun _ => M i)
      (U := fun _ => U i) (p := fun _ => p i) (fun _ => hK i) rho hsmooth hcalc (fun _ => iU i)
      (fun _ => l i) (fun _ => μM i) (fun _ => n i) (fun _ => e i) (fun _ => β i) (fun _ => m i)
      (fun _ => ∑ _u : Unit, Nc) κ (fun _ => k i) (fun _ => v i) (fun _ => c' i)
      (relativeSingleFamily i hc hν Φ) := by
  refine ⟨fun _ j => hΦ.1 i j, fun _ j => hΦ.2.1 i j, fun _ => ?_⟩
  filter_upwards [coeFn_lpRescale hc hν (Φ i), ae_le_of_eq_smul hν (hΦ.2.2 i)] with y hy hy'
  rw [relativeSingleFamily_apply, hy]
  exact hy'

end Single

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
/-- The Gram identities of `relativeTransformSum_gram` for the single-parabolic families of the
`i`-th components. -/
theorem relativeTransformSum_gram_unit
    (hA : ∀ i, IsSplitTorus (A i).toGrp)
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
      E₂ i j lam = (hK i).eisensteinSeries (v₂ i j) lam)
    (i : I) {c : ℝ≥0∞} (hcf : c ≠ ∞)
    (hν : ((((∑ _u : Unit, Fintype.card (T i i) : ℕ) : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) •
        spectralMeasure (m i) =
      c • (((((∑ i', Fintype.card (T i i') : ℕ) : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) • spectralMeasure (m i))) :
    MemLp (fun y : CanonicalQuotient F G =>
        relativeTransformSum (I := Unit) (P := fun _ => P i) (p := fun _ => p i)
          (m := fun _ => m i) (k := fun _ => k₁ i) (fun _ => er i)
          (fun _ => ∑ _u : Unit, Fintype.card (T i i)) κ (fun _ => c₁ i) (fun _ => E₁ i) y.out) 2
        (canonicalMeasure F G) ∧
      ∫ y, (starRingEnd ℂ)
          (relativeTransformSum (I := Unit) (P := fun _ => P i) (p := fun _ => p i)
          (m := fun _ => m i) (k := fun _ => k₁ i) (fun _ => er i)
          (fun _ => ∑ _u : Unit, Fintype.card (T i i)) κ (fun _ => c₁ i) (fun _ => E₁ i) y.out) *
          relativeTransformSum (I := Unit) (P := fun _ => P i) (p := fun _ => p i)
          (m := fun _ => m i) (k := fun _ => k₂ i) (fun _ => er i)
          (fun _ => ∑ _u : Unit, Fintype.card (T i i)) κ (fun _ => c₂ i) (fun _ => E₂ i) y.out
          ∂(canonicalMeasure F G) =
        inner ℂ (relativeSingleFamily (nP := fun i => ∑ i', Fintype.card (T i i')) i hcf hν Φ₁)
            (relativeSingleFamily (nP := fun i => ∑ i', Fintype.card (T i i')) i hcf hν Φ₂) :=
  relativeTransformSum_gram (I := Unit) (P := fun _ => P i) (M := fun _ => M i)
    (U := fun _ => U i) (A := fun _ => A i) (p := fun _ => p i) (iU := fun _ => iU i)
    (l := fun _ => l i) (a := fun _ => a i) (r := fun _ => r i) (π := fun _ => π i)
    (μM := fun _ => μM i) (n := fun _ => n i) (e := fun _ => e i) (β := fun _ => β i)
    (m := fun _ => m i) (er := fun _ => er i) (T := fun _ _ => T i i) (w := fun _ _ => w i i)
    (cw := fun _ _ => cw i i) (τ := fun _ _ => τ i i)
    (fun _ => hA i) (fun _ => hT i) hG (fun _ => hU i) (fun _ => hiso i) (fun _ => hπ i)
    (fun _ => hK i) rho hsmooth hcalc hKmax hrho (fun _ => hμ i) (fun _ => hβ i) hκ hsplit
    (fun _ => hchart i) (fun _ _ => hwc i i) (fun _ _ => hinj i i) (fun _ _ => hsurj i i)
    (fun _ _ => hτrel i i) (fun _ _ => hτ i i) (fun _ _ => Mop i i) (fun _ _ => hMop i i)
    (relativeSingleFamily (nP := fun i => ∑ i', Fintype.card (T i i')) i hcf hν Φ₁)
        (relativeSingleFamily (nP := fun i => ∑ i', Fintype.card (T i i')) i hcf hν Φ₂)
    (relativeSingleFamily_mem (nP := fun i => ∑ i', Fintype.card (T i i')) hκ T er τ hτ Mop i hcf hν
        Φ₁ hm₁)
    (relativeSingleFamily_mem (nP := fun i => ∑ i', Fintype.card (T i i')) hκ T er τ hτ Mop i hcf hν
        Φ₂ hm₂)
    (relativeSingleFamily_isRelativeSmoothCompactFamily (nP := fun i => ∑ i', Fintype.card (T i i'))
        i hcf hν Φ₁ hΦ₁)
    (fun _ => E₁ i) (fun _ => D₁ i) (fun _ => hD₁ i) (fun _ => hE₁ i) (fun _ => hreg₁ i)
    (relativeSingleFamily_isRelativeSmoothCompactFamily (nP := fun i => ∑ i', Fintype.card (T i i'))
        i hcf hν Φ₂ hΦ₂)
    (fun _ => E₂ i) (fun _ => D₂ i) (fun _ => hD₂ i) (fun _ => hE₂ i) (fun _ => hreg₂ i)

set_option synthInstance.maxHeartbeats 400000 in
/-- **Gram identities for one parabolic.** The transform `|Ω(P i, P i)|⁻¹ ∫ ∑ j, c i j(y)
E_{ij}(i er_i(y)) dλ` of the `i`-th component of a smooth compactly supported Weyl-compatible
family is square integrable on `[G]`, and the Gram identity of two of them is
`(n_i / |Ω(P i, P i)|) ⟪Φ₁ i, Φ₂ i⟫`. -/
theorem relativeTransformSum_gram_single
    (hA : ∀ i, IsSplitTorus (A i).toGrp)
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
      E₂ i j lam = (hK i).eisensteinSeries (v₂ i j) lam)
    (i : I) :
    MemLp (fun y : CanonicalQuotient F G =>
        ((Fintype.card (T i i) : ℂ))⁻¹ * relativeTransformTerm (er i) κ (c₁ i) (E₁ i) y.out) 2
        (canonicalMeasure F G) ∧
      ∫ y, (starRingEnd ℂ)
          (((Fintype.card (T i i) : ℂ))⁻¹ * relativeTransformTerm (er i) κ (c₁ i) (E₁ i) y.out) *
          (((Fintype.card (T i i) : ℂ))⁻¹ * relativeTransformTerm (er i) κ (c₂ i) (E₂ i) y.out)
          ∂(canonicalMeasure F G) =
        ((((∑ i', Fintype.card (T i i') : ℕ) : ℝ) / (Fintype.card (T i i) : ℝ) : ℝ) : ℂ) *
          inner ℂ (Φ₁ i) (Φ₂ i) := by
  have hne : Nonempty (T i i) := nonempty_self (p := p) (l := l) T cw hsurj i
  have hcard0 : Fintype.card (T i i) ≠ 0 := Fintype.card_ne_zero
  have hcard : (Fintype.card (T i i) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hcard0
  have hnP : ((∑ i', Fintype.card (T i i') : ℕ) : ℝ≥0∞) ≠ 0 := by
    have hle : Fintype.card (T i i) ≤ ∑ i', Fintype.card (T i i') :=
      Finset.single_le_sum (f := fun i' => Fintype.card (T i i')) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    exact_mod_cast (Nat.pos_of_ne_zero hcard0 |>.trans_le hle).ne'
  have hcf : ((∑ i', Fintype.card (T i i') : ℕ) : ℝ≥0∞) * ((Fintype.card (T i i) : ℝ≥0∞))⁻¹ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.2 hcard)
  have hν : ((((∑ _u : Unit, Fintype.card (T i i) : ℕ) : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) •
        spectralMeasure (m i) =
      (((∑ i', Fintype.card (T i i') : ℕ) : ℝ≥0∞) * ((Fintype.card (T i i) : ℝ≥0∞))⁻¹) •
        (((((∑ i', Fintype.card (T i i') : ℕ) : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) • spectralMeasure (m i)) :=
            by
    rw [smul_smul]
    congr 1
    simp only [Finset.univ_unique, Finset.sum_singleton]
    calc ((Fintype.card (T i i) : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)
        = (((∑ i', Fintype.card (T i i') : ℕ) : ℝ≥0∞) *
            (((∑ i', Fintype.card (T i i') : ℕ) : ℝ≥0∞))⁻¹) *
            (((Fintype.card (T i i) : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) := by
          rw [ENNReal.mul_inv_cancel hnP (ENNReal.natCast_ne_top _), one_mul]
      _ = _ := by ring
  have hg := relativeTransformSum_gram_unit hA hT hG hU hiso hπ hK rho hsmooth hcalc hKmax hrho
    hμ hβ hκ hsplit hchart hwc hinj hsurj hτrel hτ Mop hMop Φ₁ Φ₂ hm₁ hm₂ hΦ₁ E₁ D₁ hD₁ hE₁ hreg₁
    hΦ₂ E₂ D₂ hD₂ hE₂ hreg₂ i hcf hν
  have e₁ : ∀ g, relativeTransformSum (I := Unit) (P := fun _ => P i) (p := fun _ => p i)
      (m := fun _ => m i) (k := fun _ => k₁ i) (fun _ => er i)
      (fun _ => ∑ _u : Unit, Fintype.card (T i i)) κ (fun _ => c₁ i) (fun _ => E₁ i) g =
      ((Fintype.card (T i i) : ℂ))⁻¹ * relativeTransformTerm (er i) κ (c₁ i) (E₁ i) g :=
    fun g => relativeTransformSum_unit (er i) _ κ (c₁ i) (E₁ i) g
  have e₂ : ∀ g, relativeTransformSum (I := Unit) (P := fun _ => P i) (p := fun _ => p i)
      (m := fun _ => m i) (k := fun _ => k₂ i) (fun _ => er i)
      (fun _ => ∑ _u : Unit, Fintype.card (T i i)) κ (fun _ => c₂ i) (fun _ => E₂ i) g =
      ((Fintype.card (T i i) : ℂ))⁻¹ * relativeTransformTerm (er i) κ (c₂ i) (E₂ i) g :=
    fun g => relativeTransformSum_unit (er i) _ κ (c₂ i) (E₂ i) g
  refine ⟨?_, ?_⟩
  · simpa only [e₁] using hg.1
  · have h2 := hg.2
    simp only [e₁, e₂] at h2
    have hreal : (((∑ i', Fintype.card (T i i') : ℕ) : ℝ≥0∞) *
        ((Fintype.card (T i i) : ℝ≥0∞))⁻¹).toReal =
        ((∑ i', Fintype.card (T i i') : ℕ) : ℝ) / (Fintype.card (T i i) : ℝ) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
        div_eq_mul_inv]
    exact h2.trans ((inner_relativeSingleFamily (nP := fun i => ∑ i', Fintype.card (T i i'))
      i hcf hν Φ₁ Φ₂).trans
      (congrArg (fun x : ℝ => (x : ℂ) * inner ℂ (Φ₁ i) (Φ₂ i)) hreal))

set_option synthInstance.maxHeartbeats 400000 in
/-- **Weyl symmetry of the transform.** If every pair of parabolics is associate, the transform
of a smooth compactly supported Weyl-compatible family agrees almost everywhere on `[G]` with the
transform `|Ω(P i, P i)|⁻¹ ∫ ∑ j, c i j(y) E_{ij}(i er_i(y)) dλ` of its `i`-th component, for
every `i`. -/
theorem relativeTransformSum_ae_eq_single
    (hA : ∀ i, IsSplitTorus (A i).toGrp)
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
    (Φ : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m
      (fun i => ∑ i', Fintype.card (T i i')) κ)
    (hm : Φ ∈ relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m
      (fun i => ∑ i', Fintype.card (T i i')) κ hκ T er τ hτ Mop)
    {k : I → ℕ} {v : ∀ i, Fin (k i) → AdelicGroupPoints F G → ℂ}
    {c : ∀ i, Fin (k i) → (Fin (m i) → ℝ) → ℂ}
    (hΦ : IsRelativeSmoothCompactFamily hK rho hsmooth hcalc iU l μM n e β m
      (fun i => ∑ i', Fintype.card (T i i')) κ k v c Φ)
    (E : ∀ i, Fin (k i) → ComplexCharacterParameter F (P i) → AdelicGroupPoints F G → ℂ)
    (D : ∀ i, Set (ComplexCharacterParameter F (P i)))
    (hD : ∀ i, Set.range (imaginaryParameter F (P i)) ⊆ D i)
    (hE : ∀ i j g, IsMeromorphicInCoordinatesOn (fun lam => E i j lam g) (D i))
    (hreg : ∀ i j, ∃ R : ℝ, ∀ lam, (r i).IsRegularParameter (hA i) (hT i) R lam →
      E i j lam = (hK i).eisensteinSeries (v i j) lam)
    (hne : ∀ i i', Nonempty (T i i')) (i : I) :
    (fun y : CanonicalQuotient F G => relativeTransformSum er (fun i => ∑ i', Fintype.card (T i i'))
        κ c E y.out)
      =ᵐ[canonicalMeasure F G]
      fun y => ((Fintype.card (T i i) : ℂ))⁻¹ * relativeTransformTerm (er i) κ (c i) (E i) y.out :=
          by
  classical
  have hs := fun j => relativeTransformSum_gram_single hA hT hG hU hiso hπ hK rho hsmooth hcalc
      hKmax hrho hμ hβ hκ hsplit hchart hwc hinj hsurj hτrel hτ Mop hMop Φ Φ hm hm hΦ E D hD hE hreg
      hΦ E D
    hD hE hreg j
  have hf := relativeTransformSum_gram hA hT hG hU hiso hπ hK rho hsmooth hcalc hKmax hrho hμ hβ hκ
      hsplit hchart hwc hinj hsurj hτrel hτ Mop hMop Φ Φ hm hm hΦ E D hD hE hreg hΦ E D hD hE hreg
  have hcardpos : ∀ j, 0 < (Fintype.card (T j j) : ℝ) := fun j => by
    exact_mod_cast Fintype.card_pos_iff.2 (hne j j)
  have hnPpos : ∀ j, 0 < ((∑ i', Fintype.card (T j i') : ℕ) : ℝ) := fun j => by
    have hle : Fintype.card (T j j) ≤ ∑ i', Fintype.card (T j i') :=
      Finset.single_le_sum (f := fun i' => Fintype.card (T j i')) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    exact_mod_cast (Fintype.card_pos_iff.2 (hne j j)).trans_le hle
  have hq : ∀ j, 0 < (Fintype.card (T j j) : ℝ) / ((∑ i', Fintype.card (T j i') : ℕ) : ℝ) :=
    fun j => div_pos (hcardpos j) (hnPpos j)
  have hsum : ∑ j, (Fintype.card (T j j) : ℝ) / ((∑ i', Fintype.card (T j i') : ℕ) : ℝ) = 1 := by
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
      (sum_inv_card_mul_card_eq_one p l π T w cw hπ hwc hinj hsurj i (by
        exact_mod_cast (hnPpos i).ne'))
    rw [div_eq_inv_mul]
    congr 2
    exact (card_eq_card_of_weylConjugation hπ T w cw hwc hinj hsurj (hne i j).some j).trans
      (card_swap hπ T w cw hwc hinj hsurj i j)
  have key1 : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → a / b * (b / a) = 1 := fun a b ha hb => by
    field_simp
  have key2 : ∀ (C Nn : ℕ) (t : ℂ), (C : ℂ) ≠ 0 → (Nn : ℂ) ≠ 0 →
      (Nn : ℂ)⁻¹ * t = (((C : ℝ) / (Nn : ℝ) : ℝ) : ℂ) * ((C : ℂ)⁻¹ * t) := by
    intro C Nn t hC hN
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
    field_simp
  have key3 : ∀ (a b : ℝ) (z : ℂ), a ≠ 0 → b ≠ 0 →
      z = ((a / b : ℝ) : ℂ) * (((b / a : ℝ) : ℂ) * z) := by
    intro a b z ha hb
    rw [← mul_assoc, ← Complex.ofReal_mul, key1 a b ha hb, Complex.ofReal_one, one_mul]
  refine ae_eq_of_integral_mul_conj_sum_eq
    (fun j => (Fintype.card (T j j) : ℝ) / ((∑ i', Fintype.card (T j i') : ℕ) : ℝ)) hq hsum _
    hf.1 (fun j => (hs j).1) (fun y => ?_) ?_ i
  · exact (relativeTransformSum_eq_sum_term er _ κ c E y.out).trans
      (Finset.sum_congr rfl fun j _ => key2 _ _ _ (by exact_mod_cast (hcardpos j).ne')
        (by exact_mod_cast (hnPpos j).ne'))
  · exact (hf.2.trans (PiLp.inner_apply Φ Φ)).trans (Finset.sum_congr rfl fun j _ =>
      (key3 _ _ _ (hcardpos j).ne' (hnPpos j).ne').trans
        (congrArg (fun z => (((Fintype.card (T j j) : ℝ) /
          ((∑ i', Fintype.card (T j i') : ℕ) : ℝ) : ℝ) : ℂ) * z) (hs j).2.symm))

set_option synthInstance.maxHeartbeats 400000 in
/-- **Gram identities through one parabolic.** If every pair of parabolics is associate, the
Gram identity of the transforms of two smooth compactly supported Weyl-compatible families is
`∫_{[G]} conj θ₁ θ₂ = (n_i / |Ω(P i, P i)|) ⟪Φ₁ i, Φ₂ i⟫` for every `i`. -/
theorem integral_relativeTransformSum_eq_single
    (hA : ∀ i, IsSplitTorus (A i).toGrp)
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
      E₂ i j lam = (hK i).eisensteinSeries (v₂ i j) lam)
    (hne : ∀ i i', Nonempty (T i i')) (i : I) :
    ∫ y, (starRingEnd ℂ)
        (relativeTransformSum er (fun i => ∑ i', Fintype.card (T i i')) κ c₁ E₁ y.out) *
        relativeTransformSum er (fun i => ∑ i', Fintype.card (T i i')) κ c₂ E₂ y.out
            ∂(canonicalMeasure F G) =
      ((((∑ i', Fintype.card (T i i') : ℕ) : ℝ) / (Fintype.card (T i i) : ℝ) : ℝ) : ℂ) *
        inner ℂ (Φ₁ i) (Φ₂ i) := by
  have hA₁ := relativeTransformSum_ae_eq_single hA hT hG hU hiso hπ hK rho hsmooth hcalc hKmax hrho
      hμ hβ hκ hsplit hchart hwc hinj hsurj hτrel hτ Mop hMop Φ₁ hm₁ hΦ₁ E₁ D₁ hD₁ hE₁ hreg₁ hne i
  have hA₂ := relativeTransformSum_ae_eq_single hA hT hG hU hiso hπ hK rho hsmooth hcalc hKmax hrho
      hμ hβ hκ hsplit hchart hwc hinj hsurj hτrel hτ Mop hMop Φ₂ hm₂ hΦ₂ E₂ D₂ hD₂ hE₂ hreg₂ hne i
  refine Eq.trans (integral_congr_ae ?_) (relativeTransformSum_gram_single hA hT hG hU hiso hπ hK
      rho hsmooth hcalc hKmax hrho hμ hβ hκ hsplit hchart hwc hinj hsurj hτrel hτ Mop hMop Φ₁ Φ₂ hm₁
      hm₂
    hΦ₁ E₁ D₁ hD₁ hE₁ hreg₁ hΦ₂ E₂ D₂ hD₂ hE₂ hreg₂ i).2
  filter_upwards [hA₁, hA₂] with y h1 h2
  rw [h1, h2]

end Gram

end Langlands.Global
