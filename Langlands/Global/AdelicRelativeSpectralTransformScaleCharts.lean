import Langlands.Global.AdelicRelativeSpectralChartExistenceProof
import Langlands.Global.AdelicRelativeSpectralTransformRescale

/-! # Rescaled coordinates for the spectral transform on `[G]`

For coordinates `(er, e)` of `(𝔞_M^G)^*` and `𝔞_P^*` and `eG` of `𝔞_G^*`, the linear isomorphism
`Θ(y, z) = e⁻¹(er y + p^*(eG z))` multiplies Lebesgue measure by a positive constant, so
`a⁻¹ Θ` preserves Lebesgue measure for some `a > 0` (`exists_measurePreserving_inv_smul`) and
the coordinates `x ↦ e(a x)` (`smulChart`) are adapted to `(eG, er)`. Replacing `(e, β)` by `(x ↦ e(a x), a^{-n} β(a⁻¹ ·))`
multiplies the measure `inducedL2Measure` by `a^{-n}` (`inducedL2Measure_smul`); the identity on
functions then maps `H_P` for the old data onto `H_P` for the new data, multiplying inner products
by `a^{-n}` (`inducedHilbertRescale`), and transports the operators `M(w, λ)`
(`IsImaginaryIntertwiningOperator.transport`). -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct ENNReal NNReal InnerProductSpace

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  Langlands.Analysis.Meromorphic

section Haar

/-- A linear isomorphism `Θ : ℝ^m × ℝ^{nG} ≃ ℝ^n` becomes volume preserving after division by a
suitable `a > 0`: `Θ` multiplies Lebesgue measure by a constant `c > 0` (uniqueness of Haar
measure), and `a = c^{-1/n}` (for `n = 0` both spaces are points and `a = 1`). -/
theorem exists_measurePreserving_inv_smul {m nG n : ℕ}
    (Θ : ((Fin m → ℝ) × (Fin nG → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ)) :
    ∃ a : ℝ, 0 < a ∧ MeasurePreserving (fun x => a⁻¹ • Θ x) volume volume := by
  have hdim : m + nG = n := by
    have h := Θ.finrank_eq
    simpa [Module.finrank_prod, Module.finrank_fin_fun] using h
  rcases Nat.eq_zero_or_pos n with hn | hn
  · refine ⟨1, one_pos, ?_⟩
    have hm : m = 0 := by omega
    have hg : nG = 0 := by omega
    subst hn hm hg
    have h := (measurePreserving_spectralCoordinateProduct_volume 0 0)
    convert h using 1
  · let Θc := Θ.toContinuousLinearEquiv
    have hmeas : Measurable Θc := Θc.continuous.measurable
    have : (volume : Measure ((Fin m → ℝ) × (Fin nG → ℝ))).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]
      infer_instance
    have : (Measure.map Θc volume).IsAddHaarMeasure := Θc.isAddHaarMeasure_map volume
    have hcpos : 0 < Measure.addHaarScalarFactor (Measure.map Θc volume) volume :=
      Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
    have hmap : Measure.map Θc volume =
        Measure.addHaarScalarFactor (Measure.map Θc volume) volume • volume :=
      Measure.isAddLeftInvariant_eq_smul _ _
    set c := Measure.addHaarScalarFactor (Measure.map Θc volume) volume with hcdef
    have hc0 : (0 : ℝ) < c := hcpos
    set a : ℝ := ((c : ℝ)⁻¹) ^ ((n : ℝ)⁻¹) with ha
    have hapos : 0 < a := Real.rpow_pos_of_pos (inv_pos.2 hc0) _
    have han : a ^ n = (c : ℝ)⁻¹ := Real.rpow_inv_natCast_pow (inv_nonneg.2 hc0.le) hn.ne'
    refine ⟨a, hapos, ?_⟩
    have hsm : Measurable fun y : Fin n → ℝ => a⁻¹ • y := measurable_const_smul _
    refine ⟨hsm.comp hmeas, ?_⟩
    have h1 : (fun x => a⁻¹ • Θ x) = (fun y => a⁻¹ • y) ∘ Θc := rfl
    rw [h1, ← Measure.map_map hsm hmeas, hmap, Measure.map_smul,
      Measure.map_addHaar_smul _ (inv_ne_zero hapos.ne'), Module.finrank_fin_fun, inv_pow,
      inv_inv, han, ENNReal.smul_def, smul_smul, abs_of_pos (inv_pos.2 hc0),
      ENNReal.ofReal_inv_of_pos hc0, ENNReal.ofReal_coe_nnreal,
      ENNReal.mul_inv_cancel (by exact_mod_cast hcpos.ne') ENNReal.coe_ne_top, one_smul]
    exact hsm.aemeasurable

end Haar

section Coordinates

variable {F : Type} [Field F] [NumberField F] {P : GroupScheme (Spec (CommRingCat.of F))}

/-- The coordinates `x ↦ e(a x)` of `X^*(P) ⊗ ℝ`. -/
abbrev smulChart {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) {a : ℝ}
    (ha : a ≠ 0) : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P :=
  (LinearEquiv.smulOfNeZero ℝ (Fin n → ℝ) a ha).trans e

theorem smulChart_apply {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) {a : ℝ}
    (ha : a ≠ 0) (x : Fin n → ℝ) : smulChart e ha x = e (a • x) := rfl

theorem smulChart_symm_apply {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) {a : ℝ}
    (ha : a ≠ 0) (v : RealCharacterParameter F P) : (smulChart e ha).symm v = a⁻¹ • e.symm v := by
  rw [LinearEquiv.symm_apply_eq, smulChart_apply, smul_inv_smul₀ ha, LinearEquiv.apply_symm_apply]

/-- The dual coordinates of `x ↦ e(a x)` are `a` times those of `e`. -/
theorem parameterCoordinates_smulChart {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P)
    {a : ℝ} (ha : a ≠ 0) (H : RealCharacterDual F P) :
    parameterCoordinates F P (smulChart e ha) H = a • parameterCoordinates F P e H := by
  funext j
  simp only [parameterCoordinates, smulChart_apply, map_smul, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul]

/-- The weight `x ↦ a^{-n} β(a⁻¹ x)`. -/
def scaledWeight {n : ℕ} (β : (Fin n → ℝ) → ℝ) (a : ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => (a ^ n)⁻¹ * β (a⁻¹ • x)

/-- The rescaled weight is again a continuous compactly supported probability density. -/
theorem scaledWeight_spec {n : ℕ} {β : (Fin n → ℝ) → ℝ}
    (hβ : Continuous β ∧ HasCompactSupport β ∧ (∀ y, 0 ≤ β y) ∧ ∫ y, β y = 1) {a : ℝ}
    (ha : 0 < a) :
    Continuous (scaledWeight β a) ∧ HasCompactSupport (scaledWeight β a) ∧
      (∀ y, 0 ≤ scaledWeight β a y) ∧ ∫ y, scaledWeight β a y = 1 := by
  refine ⟨continuous_const.mul (hβ.1.comp (continuous_const_smul _)), ?_,
    fun y => mul_nonneg (inv_nonneg.2 (pow_nonneg ha.le n)) (hβ.2.2.1 _), ?_⟩
  · exact (hβ.2.1.comp_homeomorph (Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne'))).mul_left
  · unfold scaledWeight
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume β ha.le,
        Module.finrank_fin_fun,
      hβ.2.2.2, smul_eq_mul, mul_one, inv_mul_cancel₀ (pow_ne_zero n ha.ne')]

end Coordinates

section Induced

variable {F : Type} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]

/-- Rescaled coordinates and weight multiply `inducedL2Measure` by `a^{-n}`. -/
theorem inducedL2Measure_smul (K : Subgroup (AdelicGroupPoints F G))
    (hKc : IsCompact (K : Set (AdelicGroupPoints F G))) (l : M ⟶ P)
    (μM : Measure (AdelicGroupPoints F M)) {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) (β : (Fin n → ℝ) → ℝ) {a : ℝ}
    (ha : 0 < a) :
    inducedL2Measure K hKc l μM (smulChart e ha.ne') (scaledWeight β a) =
      ENNReal.ofReal (a ^ n)⁻¹ • inducedL2Measure K hKc l μM e β := by
  unfold inducedL2Measure
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, parameterCoordinates_smulChart, scaledWeight,
    inv_smul_smul₀ ha.ne']
  rw [mul_assoc, ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg ha.le n))]

variable [IsAffineHom G.X.hom] [IsAffine U.X.left]
  (K : Subgroup (AdelicGroupPoints F G)) (hKc : IsCompact (K : Set (AdelicGroupPoints F G)))
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth) (p : P ⟶ G) (iU : U ⟶ P) (l : M ⟶ P)
  (μM : Measure (AdelicGroupPoints F M)) {n n' : ℕ}
  {e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P} {β : (Fin n → ℝ) → ℝ}
  {e' : (Fin n' → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P} {β' : (Fin n' → ℝ) → ℝ}
  {c : ℝ≥0∞}

/-- For `μ' = c • μ` the identity on functions maps `H_P` for `μ` into `H_P` for `μ'`. -/
theorem lpRescale_mem_inducedHilbertSpace (hc : c ≠ ∞)
    (hμ : inducedL2Measure K hKc l μM e' β' = c • inducedL2Measure K hKc l μM e β)
    (x : Lp ℂ 2 (inducedL2Measure K hKc l μM e β))
    (hx : x ∈ inducedHilbertSpace K hKc rho hsmooth hcalc p iU l μM e β) :
    lpRescale hc hμ x ∈ inducedHilbertSpace K hKc rho hsmooth hcalc p iU l μM e' β' := by
  have hmaps : Set.MapsTo (lpRescale (E := ℂ) hc hμ)
      (Submodule.span ℂ {f : Lp ℂ 2 (inducedL2Measure K hKc l μM e β) |
        ∃ φ, IsSquareIntegrableInducedForm K hKc rho hsmooth hcalc p iU l φ ∧
          f =ᵐ[inducedL2Measure K hKc l μM e β] inducedRestriction K p l φ} : Set _)
      (Submodule.span ℂ {f : Lp ℂ 2 (inducedL2Measure K hKc l μM e' β') |
        ∃ φ, IsSquareIntegrableInducedForm K hKc rho hsmooth hcalc p iU l φ ∧
          f =ᵐ[inducedL2Measure K hKc l μM e' β'] inducedRestriction K p l φ} : Set _) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem f hf =>
      refine hf.elim fun φ hφ => ?_
      exact Submodule.subset_span
        ⟨φ, hφ.1, (coeFn_lpRescale hc hμ f).trans (ae_le_of_eq_smul hμ hφ.2)⟩
    | zero => rw [SetLike.mem_coe, map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [SetLike.mem_coe, map_add]; exact Submodule.add_mem _ ha hb
    | smul z a _ ha => rw [SetLike.mem_coe, map_smul]; exact Submodule.smul_mem _ z ha
  unfold inducedHilbertSpace at hx ⊢
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx ⊢
  exact map_mem_closure (lpRescale hc hμ).continuous hx hmaps

/-- The identity on functions `H_P → H_P'` for measures `μ' = c • μ`. -/
def inducedHilbertRescale (hc : c ≠ ∞)
    (hμ : inducedL2Measure K hKc l μM e' β' = c • inducedL2Measure K hKc l μM e β) :
    inducedHilbertSpace K hKc rho hsmooth hcalc p iU l μM e β →L[ℂ]
      inducedHilbertSpace K hKc rho hsmooth hcalc p iU l μM e' β' :=
  ((lpRescale hc hμ).comp (inducedHilbertSpace K hKc rho hsmooth hcalc p iU l μM e β).subtypeL
    ).codRestrict _ fun x => lpRescale_mem_inducedHilbertSpace K hKc rho hsmooth hcalc p iU l μM
      hc hμ x x.2

theorem coe_inducedHilbertRescale (hc : c ≠ ∞)
    (hμ : inducedL2Measure K hKc l μM e' β' = c • inducedL2Measure K hKc l μM e β)
    (x : inducedHilbertSpace K hKc rho hsmooth hcalc p iU l μM e β) :
    ((inducedHilbertRescale K hKc rho hsmooth hcalc p iU l μM hc hμ x :
        inducedHilbertSpace K hKc rho hsmooth hcalc p iU l μM e' β') :
      Lp ℂ 2 (inducedL2Measure K hKc l μM e' β')) =
      lpRescale hc hμ (x : Lp ℂ 2 (inducedL2Measure K hKc l μM e β)) := rfl

theorem coeFn_inducedHilbertRescale (hc : c ≠ ∞)
    (hμ : inducedL2Measure K hKc l μM e' β' = c • inducedL2Measure K hKc l μM e β)
    (x : inducedHilbertSpace K hKc rho hsmooth hcalc p iU l μM e β) :
    ⇑((inducedHilbertRescale K hKc rho hsmooth hcalc p iU l μM hc hμ x :
        inducedHilbertSpace K hKc rho hsmooth hcalc p iU l μM e' β') :
      Lp ℂ 2 (inducedL2Measure K hKc l μM e' β')) =ᵐ[inducedL2Measure K hKc l μM e' β']
      ⇑(x : Lp ℂ 2 (inducedL2Measure K hKc l μM e β)) :=
  coeFn_lpRescale hc hμ _

theorem inner_inducedHilbertRescale (hc : c ≠ ∞)
    (hμ : inducedL2Measure K hKc l μM e' β' = c • inducedL2Measure K hKc l μM e β)
    (x y : inducedHilbertSpace K hKc rho hsmooth hcalc p iU l μM e β) :
    ⟪inducedHilbertRescale K hKc rho hsmooth hcalc p iU l μM hc hμ x,
      inducedHilbertRescale K hKc rho hsmooth hcalc p iU l μM hc hμ y⟫_ℂ =
      (c.toReal : ℂ) * ⟪x, y⟫_ℂ :=
  inner_lpRescale hc hμ _ _

/-- Rescaling back and forth is the identity. -/
theorem inducedHilbertRescale_inv {c' : ℝ≥0∞} (hc : c ≠ ∞) (hc' : c' ≠ ∞)
    (hμ : inducedL2Measure K hKc l μM e' β' = c • inducedL2Measure K hKc l μM e β)
    (hμ' : inducedL2Measure K hKc l μM e β = c' • inducedL2Measure K hKc l μM e' β')
    (x : inducedHilbertSpace K hKc rho hsmooth hcalc p iU l μM e β) :
    inducedHilbertRescale K hKc rho hsmooth hcalc p iU l μM hc' hμ'
      (inducedHilbertRescale K hKc rho hsmooth hcalc p iU l μM hc hμ x) = x := by
  refine Subtype.ext (Lp.ext ?_)
  exact (coeFn_inducedHilbertRescale K hKc rho hsmooth hcalc p iU l μM hc' hμ' _).trans
    (ae_le_of_eq_smul hμ' (coeFn_inducedHilbertRescale K hKc rho hsmooth hcalc p iU l μM hc hμ x))

end Induced

section Intertwining

variable {F : Type} [Field F] [NumberField F]
  {G P M U P' M' U' : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffine U.X.left]
  [IsAffine P'.X.left] [LocallyOfFiniteType P'.X.hom]
  [IsAffine M'.X.left] [LocallyOfFiniteType M'.X.hom] [IsAffine U'.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {p' : P' ⟶ G}
  [IsClosedImmersion p'.hom.hom.left] {K : Subgroup (AdelicGroupPoints F G)}
  {hK : IsIwasawaCompact p K} {hK' : IsIwasawaCompact p' K} {N d : ℕ}
  {rho : MatrixRepresentation G (Fin N)} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  {hcalc : AdelicDifferentialCommutator F G hsmooth} {iU : U ⟶ P} {l : M ⟶ P}
  [IsClosedImmersion (iU ≫ p).hom.hom.left] {a : A.toGrp ⟶ M}
  {r : ParabolicRootPresentation p l a}
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  {hA : IsSplitTorus A.toGrp} {hT : IsSplitTorus r.data.T.toGrp} {iU' : U' ⟶ P'}
  {l' : M' ⟶ P'} [IsClosedImmersion (iU' ≫ p').hom.hom.left] {π' : P' ⟶ M'}
  {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {cw : M' ⟶ M}
  {μM : Measure (AdelicGroupPoints F M)} {μM' : Measure (AdelicGroupPoints F M')}
  {n n' n₁ n₁' : ℕ} {e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P}
  {e' : (Fin n' → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P'} {β : (Fin n → ℝ) → ℝ}
  {β' : (Fin n' → ℝ) → ℝ}
  {e₁ : (Fin n₁ → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P}
  {e₁' : (Fin n₁' → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P'} {β₁ : (Fin n₁ → ℝ) → ℝ}
  {β₁' : (Fin n₁' → ℝ) → ℝ}

/-- Operators `M(w, λ)` transported along maps `J₁ : H_P(e₁, β₁) → H_P(e, β)` and
`J₂ : H_{P'}(e', β') → H_{P'}(e₁', β₁')` that are the identity on functions, with the parameter
`x` of the new coordinates read as `g x` in the old ones (`e₁ x = e (g x)`), are again
operators `M(w, λ)`. -/
theorem IsImaginaryIntertwiningOperator.transport
    {Mop : (Fin n → ℝ) →
      inducedHilbertSpace K hK.isCompact rho hsmooth hcalc p iU l μM e β →L[ℂ]
        inducedHilbertSpace K hK'.isCompact rho hsmooth hcalc p' iU' l' μM' e' β'}
    (hMop : IsImaginaryIntertwiningOperator hK hK' rho hsmooth hcalc iU l a r hA hT iU' l' π' w
      cw μM μM' e e' β β' Mop)
    (J₁ : inducedHilbertSpace K hK.isCompact rho hsmooth hcalc p iU l μM e₁ β₁ →L[ℂ]
      inducedHilbertSpace K hK.isCompact rho hsmooth hcalc p iU l μM e β)
    (hJ₁ : ∀ h, ⇑(J₁ h : Lp ℂ 2 (inducedL2Measure K hK.isCompact l μM e β))
      =ᵐ[inducedL2Measure K hK.isCompact l μM e β]
        ⇑(h : Lp ℂ 2 (inducedL2Measure K hK.isCompact l μM e₁ β₁)))
    (hle₁ : ae (inducedL2Measure K hK.isCompact l μM e β) ≤
      ae (inducedL2Measure K hK.isCompact l μM e₁ β₁))
    (J₂ : inducedHilbertSpace K hK'.isCompact rho hsmooth hcalc p' iU' l' μM' e' β' →L[ℂ]
      inducedHilbertSpace K hK'.isCompact rho hsmooth hcalc p' iU' l' μM' e₁' β₁')
    (hJ₂ : ∀ h, ⇑(J₂ h : Lp ℂ 2 (inducedL2Measure K hK'.isCompact l' μM' e₁' β₁'))
      =ᵐ[inducedL2Measure K hK'.isCompact l' μM' e₁' β₁']
        ⇑(h : Lp ℂ 2 (inducedL2Measure K hK'.isCompact l' μM' e' β')))
    (hle₂ : ae (inducedL2Measure K hK'.isCompact l' μM' e₁' β₁') ≤
      ae (inducedL2Measure K hK'.isCompact l' μM' e' β'))
    (g : (Fin n₁ → ℝ) → (Fin n → ℝ)) (hg : ∀ x, e₁ x = e (g x)) :
    IsImaginaryIntertwiningOperator hK hK' rho hsmooth hcalc iU l a r hA hT iU' l' π' w
      cw μM μM' e₁ e₁' β₁ β₁' (fun x => J₂.comp ((Mop (g x)).comp J₁)) := by
  intro v hv k ψ coeff DM hψ hDM hcoeff hreg h hh x
  have h1 : ⇑(J₁ h : Lp ℂ 2 (inducedL2Measure K hK.isCompact l μM e β))
      =ᵐ[inducedL2Measure K hK.isCompact l μM e β] inducedRestriction K p l v :=
    (hJ₁ h).trans (hle₁ hh)
  have h2 := hMop v hv k ψ coeff DM hψ hDM hcoeff hreg (J₁ h) h1 (g x)
  rw [hg x]
  exact (hJ₂ _).trans (hle₂ h2)

end Intertwining

end Langlands.Global
