import Langlands.Covering.KazhdanPatterson.KPTraceCutProjection

/-! # Integrating a test along a split factor -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Filter Analysis Analysis.OperatorIdeals
open scoped NNReal

variable {G P M E : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  [LocallyCompactSpace P] [SecondCountableTopology P] [MeasurableSpace P] [BorelSpace P]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
  [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (e : G ≃ₜ* P × M) (η : Measure G) [η.IsHaarMeasure] (α : Measure P) [α.IsHaarMeasure]
  {μ : Measure M} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {Γ : Subgroup M} [DiscreteTopology Γ] {s : KPTraceCentralTest Γ}
  {π : Representation ℂ M E} {T : E →L[ℂ] E}

/-- The test on the second factor obtained by integrating out the first. -/
def kpTraceSplitAverage (k : G → ℂ) (m : M) : ℂ := ∫ p, k (e.symm (p, m)) ∂α

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
private theorem exists_integral_operator {ρ : Representation ℂ G E}
    (hn : ∀ g x, ‖ρ g x‖ = ‖x‖) (hc : ∀ x, Continuous fun g => ρ g x)
    {k : G → ℂ} (hk : Continuous k) (hK : HasCompactSupport k) :
    ∃ B : E →L[ℂ] E, ∀ x, B x = ∫ g, k g • ρ g x ∂η := by
  let R : G →* (E →L[ℂ] E) := {
    toFun := fun g => (⟨ρ g, hn g⟩ : E →ₗᵢ[ℂ] E).toContinuousLinearMap
    map_one' := by ext1 x; change ρ 1 x = x; rw [map_one]; rfl
    map_mul' := by
      intro g h
      ext1 x
      change ρ (g * h) x = ρ g (ρ h x)
      rw [map_mul]; rfl }
  exact ⟨integratedIsometricAction η R hn (fun x => (hc x).aestronglyMeasurable) k
    (hk.integrable_of_hasCompactSupport hK), fun x => rfl⟩

omit [T2Space G] [T2Space P] [T2Space M] in
/-- Compare the two integrated actions with the exact Haar scalar. -/
theorem kpTraceSplitAverage_integral (μ : Measure M) [μ.IsHaarMeasure] (k : G → ℂ)
    (hk : Continuous k) (hK : HasCompactSupport k) (F : M → E) (hF : Continuous F) :
    (∫ m, kpTraceSplitAverage e α k m • F m ∂μ) =
      Measure.haarScalarFactor ((α.prod μ).map e.symm) η •
        ∫ g, k g • F (e g).2 ∂η := by
  have := e.symm.isHaarMeasure_map (α.prod μ)
  let L (g : G) := k g • F (e g).2
  have hi : Integrable (fun p : P × M => k (e.symm p) • F p.2) (α.prod μ) :=
    ((hk.comp e.symm.continuous).smul (hF.comp continuous_snd)).integrable_of_hasCompactSupport
      (hK.comp_homeomorph e.symm.toHomeomorph).smul_right
  have he : (∫ g, L g ∂(α.prod μ).map e.symm) = ∫ p, L (e.symm p) ∂α.prod μ :=
    integral_map_equiv e.symm.toHomeomorph.toMeasurableEquiv L
  rw [Measure.isMulLeftInvariant_eq_smul ((α.prod μ).map e.symm) η, integral_smul_nnreal_measure] at he
  refine Eq.trans ?_ he.symm
  simp only [L, ContinuousMulEquiv.apply_symm_apply]
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae (Eventually.of_forall fun m => ?_)
  exact (integral_smul_const _ _).symm

omit [T2Space G] [T2Space P] in
theorem KPTraceCentralTest.RealizesCut.traceClass_of_split (hT : s.RealizesCut μ π T)
    (hn : ∀ g x, ‖π g x‖ = ‖x‖) (hc : ∀ x, Continuous fun g => π g x)
    {k : G → ℂ} (hk : Continuous k) (hK : HasCompactSupport k)
    (hs : s.f = kpTraceSplitAverage e α k)
    (ht : ∀ B : E →L[ℂ] E, (∀ x, B x = ∫ g, k g • π (e g).2 x ∂η) → IsTraceClass B) :
    IsTraceClass T := by
  let ρ := π.comp ((MonoidHom.snd P M).comp e.toMonoidHom)
  obtain ⟨B,hB⟩ := exists_integral_operator η (ρ := ρ) (fun g => hn (e g).2)
    (fun x => (hc x).comp e.continuous.snd) hk hK
  let c := Measure.haarScalarFactor ((α.prod μ).map e.symm) η
  refine hT.traceClass hn hc (A := ((c : ℝ) : ℂ) • B) ?_ (isTraceClass_smul _ _ (ht B hB))
  intro x
  rw [smul_apply, hB, hs, kpTraceSplitAverage_integral e η α μ k hk hK _ (hc x),
    NNReal.smul_def, Complex.coe_smul]
  rfl

omit [MeasurableSpace G] [MeasurableSpace P] [MeasurableSpace M] [BorelSpace G] [BorelSpace P] [BorelSpace M] [SecondCountableTopology P]
  [SecondCountableTopology M] [T2Space G] in
/-- A quotient splits topologically when a second homomorphism has a section
whose range is exactly the kernel of the quotient map. -/
theorem exists_kpTraceSplitEquiv (δ : G →* P) (q : G →* M) (j : P →* G)
    (hδ : Continuous δ) (hq : Continuous q) (hs : Function.Surjective q)
    (hj : ∀ t, δ (j t) = t) (hk : q.ker = j.range) :
    ∃ d : G ≃ₜ* P × M, ∀ g, d g = (δ g, q g) := by
  let d := δ.prod q
  have hqj (t) : q (j t) = 1 := by
    change j t ∈ q.ker
    rw [hk]
    exact ⟨t, rfl⟩
  have hb : Function.Bijective d := by
    constructor
    · apply (injective_iff_map_eq_one d).mpr
      intro g hg
      have hg' : g ∈ q.ker := congrArg Prod.snd hg
      rw [hk] at hg'
      obtain ⟨t, rfl⟩ := hg'
      have ht : δ (j t) = 1 := congrArg Prod.fst hg
      rw [hj] at ht
      rw [ht, map_one]
    · rintro ⟨t, m⟩
      obtain ⟨g, rfl⟩ := hs m
      refine ⟨j (t * (δ g)⁻¹) * g, ?_⟩
      change (δ _, q _) = _
      rw [map_mul, hj, inv_mul_cancel_right, map_mul, hqj, one_mul]
  have hc : Continuous d := hδ.prodMk hq
  have ho := d.isOpenMap_of_sigmaCompact hb.2 hc
  have hm := ho.isQuotientMap hc hb.2
  exact ⟨(MulEquiv.ofBijective d hb).toContinuousMulEquiv (fun _ => hm.isOpen_preimage), fun _ => rfl⟩

omit [α.IsHaarMeasure] [MeasurableSpace G] [MeasurableSpace M] [BorelSpace G] [BorelSpace M] [T2Space G] [T2Space M] [T2Space P]
  [SecondCountableTopology G] [SecondCountableTopology M] [SecondCountableTopology P]
  [LocallyCompactSpace G] [LocallyCompactSpace M] [LocallyCompactSpace P]
  [IsTopologicalGroup G] [IsTopologicalGroup M] in
theorem kpTraceSplitAverage_apply [α.IsMulRightInvariant] (j : P →* G)
    (hj : ∀ t, e (j t) = (t, 1)) (k : G → ℂ) (g : G) :
    kpTraceSplitAverage e α k (e g).2 = ∫ t, k (j t * g) ∂α := by
  unfold kpTraceSplitAverage
  rw [← integral_mul_right_eq_self (μ := α) (fun t => k (e.symm (t, (e g).2))) (e g).1]
  refine integral_congr_ae (Eventually.of_forall fun t => congrArg k ?_)
  apply e.injective
  rw [ContinuousMulEquiv.apply_symm_apply, map_mul, hj]
  exact Prod.ext rfl (one_mul (e g).2).symm

end Langlands.KazhdanPatterson
