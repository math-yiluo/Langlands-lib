import Langlands.BaseChange.CyclicInductionCompositeConstantTermMatching
import Langlands.BaseChange.NormalizedParabolicConstantTermUnit
import Langlands.BaseChange.CyclicProductNormCoordinates

/-! # Unit tests as matching tests at composite places -/

noncomputable section

open MeasureTheory

namespace Langlands.BaseChange

open GeneralLinear JacquetLanglands TraceFormula HarmonicAnalysis TwistedVanDijk

universe u v w

section Integral

variable {R : Type u} [CommRing R] (O : Subring R)

/-- Reindexing preserves the integral subgroup. -/
theorem reindex_mem_integralSubgroup_iff {ι κ : Type v} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (g : Matrix.GeneralLinearGroup ι R) :
    GeneralLinear.reindex e g ∈ GeneralLinearGroup.integralSubgroup κ O ↔
      g ∈ GeneralLinearGroup.integralSubgroup ι O := by
  simp only [GeneralLinearGroup.mem_integralSubgroup, ← map_inv]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · simpa [GeneralLinear.reindex] using h₁ (e i) (e j)
    · simpa [GeneralLinear.reindex] using h₂ (e i) (e j)
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · simpa [GeneralLinear.reindex] using h₁ (e.symm i) (e.symm j)
    · simpa [GeneralLinear.reindex] using h₂ (e.symm i) (e.symm j)

/-- Conjugation by an element of a subgroup preserves membership. -/
theorem conj_mem_iff_of_mem {G : Type*} [Group G] (K : Subgroup G) {x : G} (hx : x ∈ K)
    (g : G) : x * g * x⁻¹ ∈ K ↔ g ∈ K := by
  rw [K.mul_mem_cancel_right (K.inv_mem hx), K.mul_mem_cancel_left hx]

end Integral

section Coordinates

variable {F : Type u} [Field F] {E : Type v} [CommRing E] [Algebra F E]
  {E' : Type w} [Field E'] [Algebra F E'] [TopologicalSpace E] [TopologicalSpace E']
  {m p : ℕ} (hm : 0 < m)

local notation "B" => cyclicInductionSplitBlockShape m (p + 1) hm

theorem compositeBlockEquiv_eq_cyclicProductGLCoordinates (c : E ≃ₐ[F] (Fin (p + 1) → E'))
    (hc : Continuous c) (hi : Continuous c.symm) :
    (⇑(compositeBlockEquiv hm c) : GeneralLinear m E → (B).Levi E') =
      ⇑(cyclicProductGLCoordinates (n := m) c hc hi) := by
  funext γ
  funext k
  apply Units.ext
  apply Matrix.ext
  intro a b
  rw [compositeBlockEquiv_apply_apply]
  exact (cyclicProductGLCoordinates_apply_apply c hc hi γ k a b).symm

theorem continuous_compositeBlockEquiv (c : E ≃ₐ[F] (Fin (p + 1) → E'))
    (hc : Continuous c) (hi : Continuous c.symm) :
    Continuous (compositeBlockEquiv hm c) := by
  rw [compositeBlockEquiv_eq_cyclicProductGLCoordinates hm c hc hi]
  exact (cyclicProductGLCoordinates (n := m) c hc hi).continuous

theorem continuous_compositeBlockEquiv_symm (c : E ≃ₐ[F] (Fin (p + 1) → E'))
    (hc : Continuous c) (hi : Continuous c.symm) :
    Continuous (compositeBlockEquiv hm c).symm := by
  have h : (⇑(compositeBlockEquiv hm c).symm : (B).Levi E' → GeneralLinear m E) =
      ⇑(cyclicProductGLCoordinates (n := m) c hc hi).symm := by
    funext y
    apply (compositeBlockEquiv hm c).injective
    rw [MulEquiv.apply_symm_apply, compositeBlockEquiv_eq_cyclicProductGLCoordinates hm c hc hi]
    exact ((cyclicProductGLCoordinates (n := m) c hc hi).apply_symm_apply y).symm
  rw [h]
  exact (cyclicProductGLCoordinates (n := m) c hc hi).symm.continuous

end Coordinates

section Composite

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type v} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra F E]
  {E' : Type w} [Field E'] [ValuativeRel E'] [TopologicalSpace E']
  [IsNonarchimedeanLocalField E'] [Algebra F E'] [IsModuleTopology F E'] [FiniteDimensional F E']
  {m p q : ℕ} (hm : 0 < m)

local notation "B" => cyclicInductionSplitBlockShape m (p + 1) hm

set_option maxHeartbeats 1600000 in
/-- Composite unit matching. In the setting of `areWeightedTransferMatching_compositeConstantTerm`
with the weight `κ ∘ det` and a conjugator `x ∈ GL_{m(p+1)q}(𝒪_F)`: if the unit of
`GL_{m(p+1)q}(F)` matches the unit of `GL_{m(p+1)}(E')` for the Haar measures giving the integral
points volume one, then the unit of `GL_{m(p+1)q}(F)` matches the indicator of the points of
`GL_m(E)` whose block coordinates are integral, for any Haar measures giving these two sets volume
one. -/
theorem areWeightedTransferMatching_compositeUnit
    [MeasurableSpace (GeneralLinear (m * ((p + 1) * q)) F)]
    [BorelSpace (GeneralLinear (m * ((p + 1) * q)) F)]
    [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
    [MeasurableSpace (GeneralLinear (m * (p + 1) * q) F)]
    [BorelSpace (GeneralLinear (m * (p + 1) * q) F)]
    [MeasurableSpace (GeneralLinear (m * (p + 1)) E')]
    [BorelSpace (GeneralLinear (m * (p + 1)) E')]
    [MeasurableSpace ((B).Levi E')] [BorelSpace ((B).Levi E')]
    {σ : E ≃ₐ[F] E} {τ : E' ≃ₐ[F] E'} (hσ : IsCyclicAlgebra σ ((p + 1) * q))
    (hτ : IsCyclicAlgebra τ q) (c : E ≃ₐ[F] (Fin (p + 1) → E')) (hc : Continuous c)
    (hi : Continuous c.symm)
    (hshift : ∀ (x : E) (j : Fin p), c (σ x) j.castSucc = c x j.succ)
    (hwrap : ∀ x : E, c (σ x) (Fin.last p) = τ (c x 0))
    (b : Module.Basis (Fin ((p + 1) * q)) F E) (b' : Module.Basis (Fin q) F E')
    (κ : Fˣ →* Circle) (hκ : ∀ a : Fˣ, (∃ y : E', Algebra.norm F y = a) → κ a = 1)
    (e₀ : E) (hEig : σ e₀ = (-1) ^ (m * ((p + 1) * q - 1)) * e₀)
    (x : GeneralLinear (m * ((p + 1) * q)) F)
    (hxK : x ∈ standardMaximalCompact F (m * ((p + 1) * q)))
    (hx : ∀ γ : GeneralLinear m E, algebraRestrictionEmbedding b m γ =
      x * GeneralLinear.reindex (finCongr (Nat.mul_assoc m (p + 1) q))
        (algebraRestrictionEmbedding b' (m * (p + 1))
          ((B).leviEmbedding E' (compositeBlockEquiv hm c γ))) * x⁻¹)
    (hFL : ∀ (μG' : Measure (GeneralLinear (m * (p + 1) * q) F))
      (μH' : Measure (GeneralLinear (m * (p + 1)) E')), μG'.IsHaarMeasure → μH'.IsHaarMeasure →
      μG' (standardMaximalCompact F (m * (p + 1) * q)) = 1 →
      μH' (standardMaximalCompact E' (m * (p + 1))) = 1 →
      AreWeightedTransferMatching (algebraRestrictionEmbedding b' (m * (p + 1)))
        (κ.comp GeneralLinear.determinant)
        (algebraInductionTransferFactor (LocalField.residueNormalizedAbsoluteValue F).toMonoidHom
          b' κ τ (c e₀ 0)) μG' μH'
        ((standardMaximalCompact F (m * (p + 1) * q) :
          Set (GeneralLinear (m * (p + 1) * q) F)).indicator 1)
        ((standardMaximalCompact E' (m * (p + 1)) :
          Set (GeneralLinear (m * (p + 1)) E')).indicator 1))
    (μG : Measure (GeneralLinear (m * ((p + 1) * q)) F)) [μG.IsHaarMeasure]
    (hμG : μG (standardMaximalCompact F (m * ((p + 1) * q))) = 1)
    (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure]
    (hμH : μH (compositeBlockEquiv hm c ⁻¹' (leviIntegralCompacts E' (B) : Set ((B).Levi E'))) =
      1) :
    AreWeightedTransferMatching (algebraRestrictionEmbedding b m)
      (κ.comp GeneralLinear.determinant)
      (algebraInductionTransferFactor (LocalField.residueNormalizedAbsoluteValue F).toMonoidHom
        b κ σ e₀) μG μH
      ((standardMaximalCompact F (m * ((p + 1) * q)) :
        Set (GeneralLinear (m * ((p + 1) * q)) F)).indicator 1)
      ((compositeBlockEquiv hm c ⁻¹' (leviIntegralCompacts E' (B) : Set ((B).Levi E'))).indicator
        1) := by
  classical
  let e := finCongr (Nat.mul_assoc m (p + 1) q)
  let KG := standardMaximalCompact F (m * ((p + 1) * q))
  let K' := standardMaximalCompact F (m * (p + 1) * q)
  -- the conjugation-reindexing isomorphism
  let cx : GeneralLinear (m * ((p + 1) * q)) F ≃ₜ* GeneralLinear (m * ((p + 1) * q)) F :=
    { toFun := fun g => x * g * x⁻¹
      invFun := fun g => x⁻¹ * g * x
      left_inv := fun g => by group
      right_inv := fun g => by group
      map_mul' := fun g h => by group
      continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
      continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
  let Ψ := (GeneralLinear.reindexContinuous (R := F) e).trans cx
  have hΨ : ∀ g, Ψ g = x * GeneralLinear.reindex e g * x⁻¹ := fun g => rfl
  have hΨK : ∀ g, Ψ g ∈ KG ↔ g ∈ K' := by
    intro g
    rw [hΨ, conj_mem_iff_of_mem KG hxK]
    exact reindex_mem_integralSubgroup_iff _ e g
  -- the transported measure on `GL_{m(p+1)q}(F)`
  have hΨm : Measurable (⇑Ψ) := Ψ.continuous.measurable
  have hΨsm : Measurable (⇑Ψ.symm) := Ψ.symm.continuous.measurable
  let μG' := μG.map Ψ.symm
  have hμ : μG = μG'.map fun g => x * GeneralLinear.reindex e g * x⁻¹ := by
    have hfun : (fun g => x * GeneralLinear.reindex e g * x⁻¹) = ⇑Ψ := funext fun g => rfl
    rw [hfun]
    show μG = (μG.map ⇑Ψ.symm).map ⇑Ψ
    rw [Measure.map_map hΨm hΨsm]
    have hid : (⇑Ψ ∘ ⇑Ψ.symm) = id := funext fun g => Ψ.apply_symm_apply g
    rw [hid, Measure.map_id]
  have hμG'K : μG' K' = 1 := by
    have hpre : ⇑Ψ.symm ⁻¹' (K' : Set (GeneralLinear (m * (p + 1) * q) F)) = KG := by
      ext g
      simp only [Set.mem_preimage, SetLike.mem_coe]
      rw [← hΨK, Ψ.apply_symm_apply]
    show (μG.map ⇑Ψ.symm) K' = 1
    rw [Measure.map_apply hΨsm (isOpen_standardMaximalCompact F _).measurableSet, hpre]
    exact hμG
  -- the Levi measure
  let eH := compositeBlockEquiv hm c
  have heH : Continuous eH := continuous_compositeBlockEquiv hm c hc hi
  have heH' : Continuous eH.symm := continuous_compositeBlockEquiv_symm hm c hc hi
  have hHaarH : (μH.map eH).IsHaarMeasure := eH.isHaarMeasure_map μH heH heH'
  have hμHmap : μH.map eH = orbitalDescentLeviHaar E' (B) := by
    refine ((Measure.haarMeasure_eq_iff (leviIntegralCompacts E' (B)) (μH.map eH)).mpr ?_).symm
    rw [Measure.map_apply heH.measurable
      (leviIntegralCompacts E' (B)).isCompact.isClosed.measurableSet]
    exact hμH
  -- the measure on `GL_{m(p+1)}(E')`
  let C : TopologicalSpace.PositiveCompacts (GeneralLinear (m * (p + 1)) E') :=
    ⟨⟨integralGL E' (m * (p + 1)), isCompact_integralGL (m * (p + 1))⟩, by
      rw [(isOpen_integralGL (E := E') (m * (p + 1))).interior_eq]
      exact ⟨1, (integralGL E' (m * (p + 1))).one_mem⟩⟩
  let μH' := Measure.haarMeasure C
  have hK : μH' (integralGL E' (m * (p + 1))) = 1 := Measure.haarMeasure_self
  -- the unit test on `GL_{m(p+1)}(E')`
  let f' : SchwartzBruhat (GeneralLinear (m * (p + 1)) E') :=
    ⟨(integralGL E' (m * (p + 1)) : Set (GeneralLinear (m * (p + 1)) E')).indicator 1,
      ((LocallyConstant.const _ (1 : ℂ)).indicator
        ⟨(isCompact_integralGL (E := E') (m * (p + 1))).isClosed,
          isOpen_integralGL (E := E') (m * (p + 1))⟩).isLocallyConstant,
      HasCompactSupport.intro (isCompact_integralGL (E := E') (m * (p + 1)))
        (fun _ hx => Set.indicator_of_notMem hx _)⟩
  have hf' : ⇑f' = (standardMaximalCompact E' (m * (p + 1)) :
      Set (GeneralLinear (m * (p + 1)) E')).indicator 1 := rfl
  have hmatch := hFL μG' μH' inferInstance inferInstance hμG'K hK
  have hω : ∀ g, (κ.comp GeneralLinear.determinant) g =
      (κ.comp GeneralLinear.determinant) (x * GeneralLinear.reindex e g * x⁻¹) := by
    intro g
    simp only [MonoidHom.comp_apply, map_mul, map_inv]
    rw [mul_comm (κ (GeneralLinear.determinant x)), mul_inv_cancel_right]
    congr 1
    apply Units.ext
    simp [GeneralLinear.reindex, Matrix.GeneralLinearGroup.val_det_apply]
  have hφ : ∀ g, (K' : Set (GeneralLinear (m * (p + 1) * q) F)).indicator
        (1 : GeneralLinear (m * (p + 1) * q) F → ℂ) g =
      (KG : Set (GeneralLinear (m * ((p + 1) * q)) F)).indicator
        (1 : GeneralLinear (m * ((p + 1) * q)) F → ℂ) (x * GeneralLinear.reindex e g * x⁻¹) := by
    intro g
    have h := hΨK g
    rw [hΨ] at h
    by_cases hg : g ∈ K'
    · rw [Set.indicator_of_mem (show g ∈ (K' : Set _) from hg),
        Set.indicator_of_mem (show x * GeneralLinear.reindex e g * x⁻¹ ∈ (KG : Set _) from
          h.mpr hg)]
      rfl
    · rw [Set.indicator_of_notMem (show g ∉ (K' : Set _) from hg),
        Set.indicator_of_notMem (show x * GeneralLinear.reindex e g * x⁻¹ ∉ (KG : Set _) from
          fun h' => hg (h.mp h'))]
  have hres := areWeightedTransferMatching_compositeConstantTerm hm hσ hτ c hc hi hshift hwrap b
    b' κ hκ e₀ hEig x hx (κ.comp GeneralLinear.determinant) (κ.comp GeneralLinear.determinant)
    hω μG μG' hμ μH hμHmap μH' hK _ _ hφ f' (hf' ▸ hmatch)
  have hunit := normalizedParabolicConstantTerm_unit E' (B) f' hf'
  have hcomp : (⇑(normalizedParabolicConstantTerm E' (B) f') ∘ ⇑(compositeBlockEquiv hm c)) =
      (compositeBlockEquiv hm c ⁻¹' (leviIntegralCompacts E' (B) : Set ((B).Levi E'))).indicator
        1 := by
    rw [hunit]
    funext γ
    simp only [Function.comp_apply, Set.indicator_apply, Set.mem_preimage, Pi.one_apply]
  rw [← hcomp]
  exact hres

end Composite

section Statement

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

/-- Composite unit matching (Henniart–Herb §7.8). Let `E'/F` be a cyclic extension of
nonarchimedean local fields of degree `q` and `E ≅ E'^(p+1)` a cyclic `F`-algebra, with
coordinates compatible with the generators, and let `x ∈ GL_{m(p+1)q}(𝒪_F)` conjugate the
reindexed restriction of the block diagonal embedding to the restriction embedding of `GL_m(E)`. If the
unit of `GL_{m(p+1)q}(F)` matches the unit of `GL_{m(p+1)}(E')` for the weight `κ ∘ det`, the
cyclic induction factor of `E'/F` and every pair of Haar measures giving the integral points
volume one, then the unit of `GL_{m(p+1)q}(F)` matches the indicator of the elements of
`GL_m(E)` whose block coordinates lie in `GL_m(𝒪_{E'})^(p+1)`, for the cyclic induction factor
of `E/F` and every pair of Haar measures giving these two sets volume one. -/
def CyclicInductionCompositeUnitMatchingStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (E : Type v) [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra F E]
    (E' : Type w) [Field E'] [ValuativeRel E'] [TopologicalSpace E']
    [IsNonarchimedeanLocalField E'] [Algebra F E'] [IsModuleTopology F E']
    [FiniteDimensional F E'] (m p q : ℕ) (hm : 0 < m)
    [MeasurableSpace (GeneralLinear (m * ((p + 1) * q)) F)]
    [BorelSpace (GeneralLinear (m * ((p + 1) * q)) F)]
    [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
    [MeasurableSpace (GeneralLinear (m * (p + 1) * q) F)]
    [BorelSpace (GeneralLinear (m * (p + 1) * q) F)]
    [MeasurableSpace (GeneralLinear (m * (p + 1)) E')]
    [BorelSpace (GeneralLinear (m * (p + 1)) E')]
    [MeasurableSpace ((cyclicInductionSplitBlockShape m (p + 1) hm).Levi E')]
    [BorelSpace ((cyclicInductionSplitBlockShape m (p + 1) hm).Levi E')]
    (σ : E ≃ₐ[F] E) (τ : E' ≃ₐ[F] E'), IsCyclicAlgebra σ ((p + 1) * q) →
    IsCyclicAlgebra τ q →
    ∀ c : E ≃ₐ[F] (Fin (p + 1) → E'), Continuous c → Continuous c.symm →
    (∀ (x : E) (j : Fin p), c (σ x) j.castSucc = c x j.succ) →
    (∀ x : E, c (σ x) (Fin.last p) = τ (c x 0)) →
    ∀ (b : Module.Basis (Fin ((p + 1) * q)) F E) (b' : Module.Basis (Fin q) F E')
      (κ : Fˣ →* Circle), (∀ a : Fˣ, (∃ y : E', Algebra.norm F y = a) → κ a = 1) →
    ∀ e₀ : E, σ e₀ = (-1) ^ (m * ((p + 1) * q - 1)) * e₀ →
    ∀ x : GeneralLinear (m * ((p + 1) * q)) F,
    x ∈ standardMaximalCompact F (m * ((p + 1) * q)) →
    (∀ γ : GeneralLinear m E, algebraRestrictionEmbedding b m γ =
      x * GeneralLinear.reindex (finCongr (Nat.mul_assoc m (p + 1) q))
        (algebraRestrictionEmbedding b' (m * (p + 1))
          ((cyclicInductionSplitBlockShape m (p + 1) hm).leviEmbedding E'
            (compositeBlockEquiv hm c γ))) * x⁻¹) →
    (∀ (μG' : Measure (GeneralLinear (m * (p + 1) * q) F))
      (μH' : Measure (GeneralLinear (m * (p + 1)) E')), μG'.IsHaarMeasure → μH'.IsHaarMeasure →
      μG' (standardMaximalCompact F (m * (p + 1) * q)) = 1 →
      μH' (standardMaximalCompact E' (m * (p + 1))) = 1 →
      AreWeightedTransferMatching (algebraRestrictionEmbedding b' (m * (p + 1)))
        (κ.comp GeneralLinear.determinant)
        (algebraInductionTransferFactor (LocalField.residueNormalizedAbsoluteValue F).toMonoidHom
          b' κ τ (c e₀ 0)) μG' μH'
        ((standardMaximalCompact F (m * (p + 1) * q) :
          Set (GeneralLinear (m * (p + 1) * q) F)).indicator 1)
        ((standardMaximalCompact E' (m * (p + 1)) :
          Set (GeneralLinear (m * (p + 1)) E')).indicator 1)) →
    ∀ (μG : Measure (GeneralLinear (m * ((p + 1) * q)) F)), μG.IsHaarMeasure →
    μG (standardMaximalCompact F (m * ((p + 1) * q))) = 1 →
    ∀ (μH : Measure (GeneralLinear m E)), μH.IsHaarMeasure →
    μH (compositeBlockEquiv hm c ⁻¹'
      (leviIntegralCompacts E' (cyclicInductionSplitBlockShape m (p + 1) hm) :
        Set ((cyclicInductionSplitBlockShape m (p + 1) hm).Levi E'))) = 1 →
    AreWeightedTransferMatching (algebraRestrictionEmbedding b m)
      (κ.comp GeneralLinear.determinant)
      (algebraInductionTransferFactor (LocalField.residueNormalizedAbsoluteValue F).toMonoidHom
        b κ σ e₀) μG μH
      ((standardMaximalCompact F (m * ((p + 1) * q)) :
        Set (GeneralLinear (m * ((p + 1) * q)) F)).indicator 1)
      ((compositeBlockEquiv hm c ⁻¹'
        (leviIntegralCompacts E' (cyclicInductionSplitBlockShape m (p + 1) hm) :
          Set ((cyclicInductionSplitBlockShape m (p + 1) hm).Levi E'))).indicator 1)

/-- Proof of `CyclicInductionCompositeUnitMatchingStatement` by
`areWeightedTransferMatching_compositeUnit`. -/
theorem cyclicInductionCompositeUnitMatching :
    CyclicInductionCompositeUnitMatchingStatement.{u, v, w} := by
  intro F _ _ _ _ E _ _ _ _ E' _ _ _ _ _ _ _ m p q hm _ _ _ _ _ _ _ _ _ _ σ τ hσ hτ c hc hi
    hshift hwrap b b' κ hκ e₀ hEig x hxK hx hFL μG _ hμG μH _ hμH
  exact areWeightedTransferMatching_compositeUnit hm hσ hτ c hc hi hshift hwrap b b' κ hκ e₀ hEig
    x hxK hx hFL μG hμG μH hμH

end Statement

end Langlands.BaseChange
