import Langlands.Global.AdelicRelativeSpectralTransformScaleCharts

/-! # Transport of families on the relative parameters

Given maps `J_i : H_{P i} → H'_{P i}` between the Hilbert spaces of two choices of coordinates
and weights, and a rescaling `dλ' = c_i dλ` of the measures on the relative parameters, the map
`(F_i)_i ↦ (J_i ∘ F_i)_i` of families (`piLpTransport`) multiplies the `i`-th component of inner
products by `c_i s_i` when `J_i` multiplies inner products by `s_i`. It maps Weyl-compatible
families to Weyl-compatible families when the operators `M(w, λ)` of the two choices are
intertwined by the `J_i` at every parameter of `𝔞_{P i}^*`. If moreover each `J_i` is the
identity almost everywhere on representatives of the induced functions and the null sets of
the source induced measure are null for the target one, it maps smooth compactly supported
families to smooth compactly supported families with the same coefficients and vectors. A
continuous left inverse which maps smooth families to smooth families transports density of
the smooth families. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct ENNReal NNReal InnerProductSpace

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  Langlands.Analysis.Meromorphic

section PiTransport

variable {I : Type} [Fintype I] {X : I → Type*} [∀ i, MeasurableSpace (X i)]
  {μs νs : ∀ i, Measure (X i)} {H H' : I → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, NormedAddCommGroup (H' i)]
  [∀ i, InnerProductSpace ℂ (H' i)] {c : I → ℝ≥0∞}

/-- The componentwise transport `(F_i)_i ↦ (J_i ∘ F_i)_i` of families, for measures
`ν_i = c_i • μ_i`. -/
def piLpTransport (J : ∀ i, H i →L[ℂ] H' i) (hc : ∀ i, c i ≠ ∞) (hν : ∀ i, νs i = c i • μs i) :
    PiLp 2 (fun i => Lp (H i) 2 (μs i)) →L[ℂ] PiLp 2 (fun i => Lp (H' i) 2 (νs i)) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun i => Lp (H' i) 2 (νs i))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (lpTransport (J i) (hc i) (hν i)).comp
      (PiLp.proj 2 (𝕜 := ℂ) (fun i => Lp (H i) 2 (μs i)) i))

theorem piLpTransport_apply (J : ∀ i, H i →L[ℂ] H' i) (hc : ∀ i, c i ≠ ∞)
    (hν : ∀ i, νs i = c i • μs i) (Φ : PiLp 2 (fun i => Lp (H i) 2 (μs i))) (i : I) :
    piLpTransport J hc hν Φ i = lpTransport (J i) (hc i) (hν i) (Φ i) := rfl

/-- Inner products of transported families. -/
theorem inner_piLpTransport (J : ∀ i, H i →L[ℂ] H' i) {s : I → ℝ}
    (hJ : ∀ i x y, ⟪J i x, J i y⟫_ℂ = (s i : ℂ) * ⟪x, y⟫_ℂ) (hc : ∀ i, c i ≠ ∞)
    (hν : ∀ i, νs i = c i • μs i) (Φ Ψ : PiLp 2 (fun i => Lp (H i) 2 (μs i))) (i : I) :
    ⟪piLpTransport J hc hν Φ i, piLpTransport J hc hν Ψ i⟫_ℂ =
      (((c i).toReal * s i : ℝ) : ℂ) * ⟪Φ i, Ψ i⟫_ℂ := by
  rw [piLpTransport_apply, piLpTransport_apply, inner_lpTransport (J i) (hJ i)]

/-- Transporting back along left inverses `J'_i ∘ J_i = id` recovers the family. -/
theorem piLpTransport_leftInverse (J : ∀ i, H i →L[ℂ] H' i) (J' : ∀ i, H' i →L[ℂ] H i)
    (hJJ : ∀ i x, J' i (J i x) = x) {c' : I → ℝ≥0∞} (hc : ∀ i, c i ≠ ∞) (hc' : ∀ i, c' i ≠ ∞)
    (hν : ∀ i, νs i = c i • μs i) (hμ : ∀ i, μs i = c' i • νs i)
    (Φ : PiLp 2 (fun i => Lp (H i) 2 (μs i))) :
    piLpTransport J' hc' hμ (piLpTransport J hc hν Φ) = Φ := by
  refine PiLp.ext fun i => Lp.ext ?_
  rw [piLpTransport_apply]
  filter_upwards [coeFn_lpTransport (J' i) (hc' i) (hμ i) (piLpTransport J hc hν Φ i),
    ae_le_of_eq_smul (hμ i) (coeFn_lpTransport (J i) (hc i) (hν i) (Φ i))] with y h1 h2
  rw [h1, piLpTransport_apply, h2, hJJ]

end PiTransport

section Density

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup E']
  [InnerProductSpace ℂ E'] {V : Submodule ℂ E} {V' : Submodule ℂ E'}

/-- Density transported by a continuous linear left inverse: if `Dinv ∘ D = id`, `Dinv` maps
`S'` into `S` and the span of `S'` is dense, then the span of `S` is dense. -/
theorem topologicalClosure_span_eq_top_of_leftInverse (S : Set V) (S' : Set V')
    (Dinv : V' →L[ℂ] V) (D : V → V') (hDD : ∀ x, Dinv (D x) = x)
    (hS : ∀ x ∈ S', Dinv x ∈ S) (hd : (Submodule.span ℂ S').topologicalClosure = ⊤) :
    (Submodule.span ℂ S).topologicalClosure = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hmaps : Set.MapsTo Dinv (Submodule.span ℂ S' : Set V') (Submodule.span ℂ S : Set V) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span (hS z hz)
    | zero => rw [SetLike.mem_coe, map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [SetLike.mem_coe, map_add]; exact Submodule.add_mem _ ha hb
    | smul z a _ ha => rw [SetLike.mem_coe, map_smul]; exact Submodule.smul_mem _ z ha
  have hx : D x ∈ closure (Submodule.span ℂ S' : Set V') := by
    rw [← Submodule.topologicalClosure_coe, hd]
    exact Submodule.mem_top
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, ← hDD x]
  exact map_mem_closure Dinv.continuous hx hmaps

end Density

section Families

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
  {l : ∀ i, M i ⟶ P i} {μM : ∀ i, Measure (AdelicGroupPoints F (M i))} {n n' : I → ℕ}
  {e : ∀ i, (Fin (n i) → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (P i)}
  {β : ∀ i, (Fin (n i) → ℝ) → ℝ}
  {e' : ∀ i, (Fin (n' i) → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (P i)}
  {β' : ∀ i, (Fin (n' i) → ℝ) → ℝ} {m : I → ℕ} {nP : I → ℕ} {κ κ' : ℝ≥0} {c : I → ℝ≥0∞}

set_option synthInstance.maxHeartbeats 400000 in
/-- The transport `(F_i)_i ↦ (J_i ∘ F_i)_i` of families on the relative parameters, for maps `J_i`
between the Hilbert spaces of two choices of coordinates and weights and a rescaling
`(n_i⁻¹ κ') λ = c_i (n_i⁻¹ κ) λ` of the measures. -/
def relativeFamilyTransport
    (J : ∀ i, inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i)
        (μM i) (e i) (β i) →L[ℂ]
      inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i)
        (e' i) (β' i))
    (hc : ∀ i, c i ≠ ∞)
    (hν : ∀ i, (((nP i : ℝ≥0∞))⁻¹ * (κ' : ℝ≥0∞)) • spectralMeasure (m i) =
      c i • ((((nP i : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) • spectralMeasure (m i))) :
    relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ →L[ℂ]
      relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n' e' β' m nP κ' :=
  piLpTransport (X := fun i => Fin (m i) → ℝ)
    (μs := fun i => (((nP i : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) • spectralMeasure (m i))
    (νs := fun i => (((nP i : ℝ≥0∞))⁻¹ * (κ' : ℝ≥0∞)) • spectralMeasure (m i)) J hc hν

set_option synthInstance.maxHeartbeats 400000 in
theorem relativeFamilyTransport_apply
    (J : ∀ i, inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i)
        (μM i) (e i) (β i) →L[ℂ]
      inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i)
        (e' i) (β' i))
    (hc : ∀ i, c i ≠ ∞)
    (hν : ∀ i, (((nP i : ℝ≥0∞))⁻¹ * (κ' : ℝ≥0∞)) • spectralMeasure (m i) =
      c i • ((((nP i : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) • spectralMeasure (m i)))
    (Φ : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ) (i : I) :
    relativeFamilyTransport J hc hν Φ i = lpTransport (J i) (hc i) (hν i) (Φ i) := rfl

set_option synthInstance.maxHeartbeats 400000 in
/-- Transport of Weyl-compatible families: if `M'(w, λ) ∘ J_i = J_{i'} ∘ M(w, λ)` at every
parameter `v` of the full space `𝔞_{P i}^*` (each operator read in its own coordinates), the
transported family of a Weyl-compatible family is Weyl-compatible. The proof uses this
hypothesis only at the relative parameters `v = er_i(y)`. -/
theorem relativeFamilyTransport_mem_relativeSymmetricFamilySpace (hκ : κ ≠ 0) (hκ' : κ' ≠ 0)
    (T : I → I → Type)
    (er : ∀ i, (Fin (m i) → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (p i))
    (τ : ∀ i i', T i i' → (Fin (m i) → ℝ) → (Fin (m i') → ℝ))
    (hτ : ∀ i i' t, MeasurePreserving (τ i i' t) volume volume)
    (Mop : ∀ i i', T i i' → (Fin (n i) → ℝ) →
      inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i) (e i)
          (β i) →L[ℂ]
        inducedHilbertSpace K (hK i').isCompact rho hsmooth hcalc (p i') (iU i') (l i')
          (μM i') (e i') (β i'))
    (Mop' : ∀ i i', T i i' → (Fin (n' i) → ℝ) →
      inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i) (e' i)
          (β' i) →L[ℂ]
        inducedHilbertSpace K (hK i').isCompact rho hsmooth hcalc (p i') (iU i') (l i')
          (μM i') (e' i') (β' i'))
    (J : ∀ i, inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i)
        (μM i) (e i) (β i) →L[ℂ]
      inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i)
        (e' i) (β' i))
    (hrel : ∀ i i' t (v : RealCharacterParameter F (P i)) h,
      Mop' i i' t ((e' i).symm v) (J i h) = J i' (Mop i i' t ((e i).symm v) h))
    (hc : ∀ i, c i ≠ ∞)
    (hν : ∀ i, (((nP i : ℝ≥0∞))⁻¹ * (κ' : ℝ≥0∞)) • spectralMeasure (m i) =
      c i • ((((nP i : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) • spectralMeasure (m i)))
    (Φ : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ)
    (hΦ : Φ ∈ relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ hκ T er τ
      hτ Mop) :
    relativeFamilyTransport J hc hν Φ ∈ relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l
      μM n' e' β' m nP κ' hκ' T er τ hτ Mop' := by
  intro i i' t
  have hc0 : ∀ j, ((nP j : ℝ≥0∞))⁻¹ * (κ' : ℝ≥0∞) ≠ 0 := fun j =>
    mul_ne_zero (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)) (ENNReal.coe_ne_zero.2 hκ')
  have h1 := coeFn_lpTransport (J i') (hc i') (hν i') (Φ i')
  have h2 := coeFn_lpTransport (J i) (hc i) (hν i) (Φ i)
  filter_upwards [hΦ i i' t, (tendsto_ae_smul_spectralMeasure (hτ i i' t) (hc0 i')).eventually h1,
    ae_spectralMeasure_le_smul (m i) (hc0 i) h2] with y hy h1y h2y
  exact h1y.trans ((congrArg (J i') hy).trans ((hrel i i' t _ _).symm.trans
    (congrArg (Mop' i i' t _) h2y.symm)))

set_option synthInstance.maxHeartbeats 400000 in
/-- Transport of smooth compactly supported families: the transported family of a smooth
compactly supported family is smooth compactly supported with the same coefficients and vectors,
when each `J_i` is the identity almost everywhere on representatives (`hJ`) and the null sets of
the source induced measure are null for the target one (`hle`). -/
theorem relativeFamilyTransport_isRelativeSmoothCompactFamily
    (J : ∀ i, inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i)
        (μM i) (e i) (β i) →L[ℂ]
      inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i)
        (e' i) (β' i))
    (hJ : ∀ i h, ⇑(J i h : Lp ℂ 2 (inducedL2Measure K (hK i).isCompact (l i) (μM i) (e' i) (β' i)))
      =ᵐ[inducedL2Measure K (hK i).isCompact (l i) (μM i) (e' i) (β' i)]
        ⇑(h : Lp ℂ 2 (inducedL2Measure K (hK i).isCompact (l i) (μM i) (e i) (β i))))
    (hle : ∀ i, ae (inducedL2Measure K (hK i).isCompact (l i) (μM i) (e' i) (β' i)) ≤
      ae (inducedL2Measure K (hK i).isCompact (l i) (μM i) (e i) (β i)))
    (hc : ∀ i, c i ≠ ∞)
    (hν : ∀ i, (((nP i : ℝ≥0∞))⁻¹ * (κ' : ℝ≥0∞)) • spectralMeasure (m i) =
      c i • ((((nP i : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) • spectralMeasure (m i)))
    {k : I → ℕ} {v : ∀ i, Fin (k i) → AdelicGroupPoints F G → ℂ}
    {c' : ∀ i, Fin (k i) → (Fin (m i) → ℝ) → ℂ}
    (Φ : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ)
    (hΦ : IsRelativeSmoothCompactFamily hK rho hsmooth hcalc iU l μM n e β m nP κ k v c' Φ) :
    IsRelativeSmoothCompactFamily hK rho hsmooth hcalc iU l μM n' e' β' m nP κ' k v c'
      (relativeFamilyTransport J hc hν Φ) := by
  refine ⟨hΦ.1, hΦ.2.1, fun i => ?_⟩
  filter_upwards [coeFn_lpTransport (J i) (hc i) (hν i) (Φ i),
    ae_le_of_eq_smul (hν i) (hΦ.2.2 i)] with y hy hy'
  rw [relativeFamilyTransport_apply, hy]
  exact (hJ i _).trans (hle i hy')

set_option synthInstance.maxHeartbeats 400000 in
/-- Inner products of the components of transported families, for maps `J_i` multiplying inner
products by `s_i`. -/
theorem inner_relativeFamilyTransport
    (J : ∀ i, inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i)
        (μM i) (e i) (β i) →L[ℂ]
      inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i)
        (e' i) (β' i))
    {s : I → ℝ} (hJ : ∀ i x y, ⟪J i x, J i y⟫_ℂ = (s i : ℂ) * ⟪x, y⟫_ℂ)
    (hc : ∀ i, c i ≠ ∞)
    (hν : ∀ i, (((nP i : ℝ≥0∞))⁻¹ * (κ' : ℝ≥0∞)) • spectralMeasure (m i) =
      c i • ((((nP i : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) • spectralMeasure (m i)))
    (Φ Ψ : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ) (i : I) :
    ⟪relativeFamilyTransport J hc hν Φ i, relativeFamilyTransport J hc hν Ψ i⟫_ℂ =
      (((c i).toReal * s i : ℝ) : ℂ) * ⟪Φ i, Ψ i⟫_ℂ :=
  inner_piLpTransport J hJ hc hν Φ Ψ i

set_option synthInstance.maxHeartbeats 400000 in
/-- Transporting back along left inverses `J'_i ∘ J_i = id` recovers the family. -/
theorem relativeFamilyTransport_leftInverse
    (J : ∀ i, inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i)
        (μM i) (e i) (β i) →L[ℂ]
      inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i)
        (e' i) (β' i))
    (J' : ∀ i, inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i)
        (μM i) (e' i) (β' i) →L[ℂ]
      inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i)
        (e i) (β i))
    (hJJ : ∀ i x, J' i (J i x) = x) {c' : I → ℝ≥0∞}
    (hc : ∀ i, c i ≠ ∞)
    (hν : ∀ i, (((nP i : ℝ≥0∞))⁻¹ * (κ' : ℝ≥0∞)) • spectralMeasure (m i) =
      c i • ((((nP i : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) • spectralMeasure (m i)))
    (hc' : ∀ i, c' i ≠ ∞)
    (hν' : ∀ i, (((nP i : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) • spectralMeasure (m i) =
      c' i • ((((nP i : ℝ≥0∞))⁻¹ * (κ' : ℝ≥0∞)) • spectralMeasure (m i)))
    (Φ : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ) :
    relativeFamilyTransport J' hc' hν' (relativeFamilyTransport J hc hν Φ) = Φ :=
  piLpTransport_leftInverse J J' hJJ hc hc' hν hν' Φ

end Families

end Langlands.Global
