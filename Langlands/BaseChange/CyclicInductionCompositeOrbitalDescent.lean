import Langlands.BaseChange.CyclicInductionCompositeTransferFactor
import Langlands.BaseChange.KappaOrbitalDescent
import Langlands.BaseChange.WeightedOrbitalEquiv
import Langlands.Analysis.Local.QuotientMeasureExistence

/-! # Matching through an intermediate group and a Levi descent -/

noncomputable section

open MeasureTheory

namespace Langlands.BaseChange

open GeneralLinear JacquetLanglands QuotientIntegration TraceFormula WeightedOrbitalEquiv
open Langlands.GeneralLinear (BlockShape)

universe u v w

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

private theorem exists_compatible_of_isClosed {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) (hH : IsClosed (H : Set G))
    (μG : Measure G) (μH : Measure H)
    [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    [μH.IsHaarMeasure] [μH.IsMulRightInvariant] : CompatibleMeasureExists H μG μH := by
  let _ : LocallyCompactSpace H := hH.locallyCompactSpace
  let _ : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology ↥(H : Set G))
  have : μG.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μG
  have : μH.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μH
  exact compatibleMeasureExists H hH μG μH

local notation "C[" x "]" => twistedCentralizer (MonoidHom.id _) x

section LeviDescent

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  {E : Type v} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
  {E' : Type w} [Field E'] [TopologicalSpace E'] [IsTopologicalRing E']
  {m d n k : ℕ} (B : BlockShape n)
  [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
  [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
  [MeasurableSpace (GeneralLinear (n * k) F)] [BorelSpace (GeneralLinear (n * k) F)]
  [MeasurableSpace (GeneralLinear n E')] [BorelSpace (GeneralLinear n E')]
  [MeasurableSpace (B.Levi E')] [BorelSpace (B.Levi E')]

set_option maxHeartbeats 1600000 in
/-- Matching through an intermediate group. Let `ι : H → G` and `ι' : H' → G'` be embeddings,
`eH : H ≃ M'` an identification with the Levi `M'` of a block shape of `H' = GL_n(E')`, and
`eG : G' ≃ G` with `eG ∘ ι' ∘ lev ∘ eH = ι`. Suppose that `φ ∘ eG` and `f'` match for `ι'`,
the weight `ω ∘ eG` and the factor `Δ'`, and that `f'` and `ψ` satisfy the Levi descent
identity `r(z) O^{H'}(lev z, f') = O^{M'}(z, ψ)` at the regular `z`. If
`Δ(γ) = Δ'(lev (eH γ)) r(eH γ)` at the regular points, then `φ` and `ψ ∘ eH` match for `ι`,
`ω` and `Δ`. -/
theorem areWeightedTransferMatching_of_leviDescent
    [T2Space (GeneralLinear n E')] [LocallyCompactSpace (GeneralLinear n E')]
    [SecondCountableTopology (GeneralLinear n E')]
    (eH : GeneralLinear m E ≃ₜ* B.Levi E') (eG : GeneralLinear (n * k) F ≃ₜ* GeneralLinear (m * d) F)
    (ι : GeneralLinear m E →* GeneralLinear (m * d) F)
    (ι' : GeneralLinear n E' →* GeneralLinear (n * k) F) (hι' : Continuous ι')
    (hcomm : ∀ γ, eG (ι' (B.leviEmbedding E' (eH γ))) = ι γ)
    (hreg : ∀ γ, IsRegularSemisimple (ι γ) →
      IsRegularSemisimple (B.leviEmbedding E' (eH γ)) ∧
        IsRegularSemisimple (ι' (B.leviEmbedding E' (eH γ))))
    (ω : GeneralLinear (m * d) F →* Circle) (Δ : GeneralLinear m E → ℂ)
    (Δ' : GeneralLinear n E' → ℂ) (r : B.Levi E' → ℂ)
    (hΔ : ∀ γ, IsRegularSemisimple (ι γ) →
      Δ γ = Δ' (B.leviEmbedding E' (eH γ)) * r (eH γ))
    (μG : Measure (GeneralLinear (m * d) F)) (μH : Measure (GeneralLinear m E))
    (μH' : Measure (GeneralLinear n E')) [μH'.IsHaarMeasure] [μH'.IsMulRightInvariant]
    (φ : GeneralLinear (m * d) F → ℂ) (f' : GeneralLinear n E' → ℂ) (ψ : B.Levi E' → ℂ)
    (hmatch : AreWeightedTransferMatching ι' (ω.comp eG.toMonoidHom) Δ' (μG.map eG.symm) μH'
      (φ ∘ eG) f')
    (hdesc : ∀ z : B.Levi E', IsRegularSemisimple (B.leviEmbedding E' z) →
      ∀ (μA : Measure C[z]) [μA.IsHaarMeasure] [μA.IsMulRightInvariant]
        (μZ : Measure (glCentralizer (B.leviEmbedding E' z)))
        [μZ.IsHaarMeasure] [μZ.IsMulRightInvariant]
        (νA : Measure (LeftQuotient C[z]))
        (νZ : Measure (LeftQuotient (glCentralizer (B.leviEmbedding E' z)))),
      IsCompatible _ (μH.map eH) μA νA → IsCompatible _ μH' μZ νZ →
      μA.map (fun x : C[z] => B.leviEmbedding E' x.val) = μZ.map Subtype.val →
      r z * orbitalIntegral (B.leviEmbedding E' z) νZ f' = orbitalIntegral z νA ψ) :
    AreWeightedTransferMatching ι ω Δ μG μH φ (ψ ∘ eH) := by
  classical
  intro γ hγ μTH _ _ μTG _ _ νH νG hνH hνG hCent
  obtain ⟨hz, hz'⟩ := hreg γ hγ
  -- The Levi side: transport the measures of `H` along `eH`.
  let eTH := centralizerEquiv eH γ
  let μA := μTH.map eTH
  let νA := νH.map (quotientEquiv eH γ)
  let : μA.IsHaarMeasure := eTH.isHaarMeasure_map μTH
  let : μA.IsMulRightInvariant := isMulRightInvariant_map eTH μTH
  have hνA : IsCompatible C[eH γ] (μH.map eH) μA νA := isCompatible_map eH γ μH μTH νH hνH
  -- The intermediate group: the centralizer of the block diagonal element lies in the Levi.
  have hC := glCentralizer_le_leviSubgroup_of_isRegularSemisimple B (eH γ) hz
  let eL := leviCentralizerEquiv B (eH γ) hC
  let μZ := μA.map eL
  let : μZ.IsHaarMeasure := eL.isHaarMeasure_map μA
  let : μZ.IsMulRightInvariant := isMulRightInvariant_map eL μA
  have hClosed : IsClosed (glCentralizer (B.leviEmbedding E' (eH γ)) :
      Set (GeneralLinear n E')) := by
    rw [glCentralizer_eq_centralizer]
    exact Set.isClosed_centralizer _
  obtain ⟨νZ, hνZ⟩ := exists_compatible_of_isClosed _ hClosed μH' μZ
  have hAZ : μA.map (fun x : C[eH γ] => B.leviEmbedding E' x.val) = μZ.map Subtype.val := by
    change _ = Measure.map Subtype.val (Measure.map eL μA)
    rw [Measure.map_map measurable_subtype_coe (map_continuous eL).measurable]
    rfl
  have hD := hdesc (eH γ) hz μA μZ νA νZ hνA hνZ hAZ
  -- The ambient side: transport the measures of `G` along `eG.symm`.
  let δ := ι γ
  let eTG := centralizerEquiv eG.symm δ
  let μTG' := μTG.map eTG
  let νG' := νG.map (quotientEquiv eG.symm δ)
  let : μTG'.IsHaarMeasure := eTG.isHaarMeasure_map μTG
  let : μTG'.IsMulRightInvariant := isMulRightInvariant_map eTG μTG
  have hνG' : IsCompatible C[eG.symm δ] (μG.map eG.symm) μTG' νG' :=
    isCompatible_map eG.symm δ μG μTG νG hνG
  have hδ : eG.symm δ = ι' (B.leviEmbedding E' (eH γ)) := by
    rw [show δ = ι γ from rfl, ← hcomm γ, ContinuousMulEquiv.symm_apply_apply]
  have hιc : Continuous ι := by
    have h : (⇑ι : GeneralLinear m E → GeneralLinear (m * d) F) =
        fun t => eG (ι' (B.leviEmbedding E' (eH t))) := funext fun t => (hcomm t).symm
    rw [h]
    exact eG.continuous.comp (hι'.comp (((B).leviEmbeddingContinuous E').continuous.comp
      eH.continuous))
  have hμ : μZ.map (fun t : C[B.leviEmbedding E' (eH γ)] => ι' t.val) =
      μTG'.map Subtype.val := by
    have hDiff := congrArg (Measure.map eG.symm) hCent
    change Measure.map eG.symm (Measure.map (ι ∘ Subtype.val) μTH) =
      Measure.map eG.symm (Measure.map Subtype.val μTG) at hDiff
    rw [Measure.map_map (map_continuous eG.symm).measurable (hιc.measurable.comp measurable_subtype_coe),
      Measure.map_map (map_continuous eG.symm).measurable measurable_subtype_coe] at hDiff
    change Measure.map (ι' ∘ Subtype.val) (Measure.map eL (Measure.map eTH μTH)) =
      Measure.map Subtype.val (Measure.map eTG μTG)
    rw [Measure.map_map (hι'.measurable.comp measurable_subtype_coe) (map_continuous eL).measurable,
      Measure.map_map ((hι'.measurable.comp measurable_subtype_coe).comp (map_continuous eL).measurable)
        (map_continuous eTH).measurable,
      Measure.map_map measurable_subtype_coe (map_continuous eTG).measurable]
    convert hDiff using 2
    · funext t
      simp only [Function.comp_apply, eTH, eL, centralizerEquiv,
        twistedCentralizerEquiv_apply_coe, leviCentralizerEquiv_apply_val]
      rw [← hcomm t.val, ContinuousMulEquiv.symm_apply_apply]
    · funext t
      simp only [Function.comp_apply, eTG, centralizerEquiv, twistedCentralizerEquiv_apply_coe]
  -- The matching on the intermediate group, at the representative `eG.symm δ`.
  have hAt (y : GeneralLinear (n * k) F) (hy : y = ι' (B.leviEmbedding E' (eH γ)))
      (η : Measure C[y]) [η.IsHaarMeasure] [η.IsMulRightInvariant]
      (ξ : Measure (LeftQuotient C[y]))
      (hξ : IsCompatible C[y] (μG.map eG.symm) η ξ)
      (hη : μZ.map (fun t : C[B.leviEmbedding E' (eH γ)] => ι' t.val) = η.map Subtype.val) :
      Δ' (B.leviEmbedding E' (eH γ)) *
          (if h : ∀ c ∈ glCentralizer y, (ω.comp eG.toMonoidHom) c = 1 then
            weightedOrbitalIntegral (ω.comp eG.toMonoidHom) y h ξ (φ ∘ eG) else 0) =
        orbitalIntegral (B.leviEmbedding E' (eH γ)) νZ f' := by
    subst y
    exact hmatch _ hz' μZ η νZ ξ hνZ hξ hη
  have hEq := hAt (eG.symm δ) hδ μTG' νG' hνG' hμ
  -- Transport the weighted orbital integral back to `G`.
  have hωe : (ω.comp eG.toMonoidHom).comp (eG.symm : GeneralLinear (m * d) F →*
      GeneralLinear (n * k) F) = ω := by
    ext g
    change (ω (eG (eG.symm g)) : ℂ) = ω g
    rw [ContinuousMulEquiv.apply_symm_apply]
  have hφe : (φ ∘ eG) ∘ eG.symm = φ := by
    funext g
    simp
  have hTriv : (∀ c ∈ glCentralizer (eG.symm δ), (ω.comp eG.toMonoidHom) c = 1) ↔
      ∀ c ∈ glCentralizer δ, ω c = 1 := by
    constructor
    · intro h c hc
      have := comp_eq_one_of_mem_centralizer eG.symm δ _ h c hc
      rwa [hωe] at this
    · intro h c hc
      obtain ⟨t, ht⟩ := eTG.surjective ⟨c, hc⟩
      have ht' : eG.symm t.val = c := congrArg Subtype.val ht
      rw [← ht']
      change ω (eG (eG.symm t.val)) = 1
      rw [ContinuousMulEquiv.apply_symm_apply]
      exact h t.val t.property
  have hW : (if h : ∀ c ∈ glCentralizer (eG.symm δ), (ω.comp eG.toMonoidHom) c = 1 then
        weightedOrbitalIntegral (ω.comp eG.toMonoidHom) (eG.symm δ) h νG' (φ ∘ eG) else 0) =
      if h : ∀ c ∈ glCentralizer δ, ω c = 1 then weightedOrbitalIntegral ω δ h νG φ else 0 := by
    by_cases h : ∀ c ∈ glCentralizer (eG.symm δ), (ω.comp eG.toMonoidHom) c = 1
    · rw [dite_eq_left h, dite_eq_left (hTriv.mp h),
        (integrable_and_weightedOrbitalIntegral_map eG.symm δ _ h νG (φ ∘ eG)).2]
      have key : ∀ (ω₁ : GeneralLinear (m * d) F →* Circle) (hω : ω₁ = ω)
          (h₁ : ∀ c ∈ glCentralizer δ, ω₁ c = 1) (f₁ : GeneralLinear (m * d) F → ℂ)
          (hf : f₁ = φ),
          weightedOrbitalIntegral ω₁ δ h₁ νG f₁ = weightedOrbitalIntegral ω δ (hTriv.mp h) νG φ := by
        intro ω₁ hω h₁ f₁ hf
        subst hω hf
        rfl
      exact key _ hωe _ _ hφe
    · rw [dite_eq_right h, dite_eq_right (fun h' => h (hTriv.mpr h'))]
  have hHO : orbitalIntegral (eH γ) νA ψ = orbitalIntegral γ νH (ψ ∘ eH) :=
    (integrable_and_twistedOrbitalIntegral_map_equiv eH (MonoidHom.id _) (MonoidHom.id _)
      (fun _ => rfl) γ νH ψ).2
  rw [hW] at hEq
  rw [hΔ γ hγ, ← hHO, ← hD, ← hEq]
  ring

end LeviDescent

section Composite

variable {F : Type u} [Field F] {E : Type v} [CommRing E] [TopologicalSpace E] [Algebra F E]
  {E' : Type w} [Field E'] [TopologicalSpace E'] [Algebra F E'] {m p q : ℕ} (hm : 0 < m)

/-- The block coordinates `GL_m(E) ≃ GL_m(E')^p` of `compositeBlockEquiv` as an isomorphism of
topological groups, when the algebra coordinates `c : E ≃ E'^p` are bicontinuous. -/
def compositeBlockContinuousEquiv (c : E ≃ₐ[F] (Fin p → E')) (hc : Continuous c)
    (hi : Continuous c.symm) :
    GeneralLinear m E ≃ₜ* (cyclicInductionSplitBlockShape m p hm).Levi E' :=
  let eMatrix : Matrix (Fin m) (Fin m) E ≃ₜ* Matrix (Fin m) (Fin m) (Fin p → E') :=
    { toMulEquiv := c.toRingEquiv.mapMatrix.toMulEquiv
      continuous_toFun := continuous_id.matrix_map hc
      continuous_invFun := continuous_id.matrix_map hi }
  let ePi : Matrix (Fin m) (Fin m) (Fin p → E') ≃ₜ*
      (Fin p → Matrix (Fin m) (Fin m) E') :=
    { toMulEquiv := Matrix.piRingEquiv.toMulEquiv
      continuous_toFun := continuous_pi fun i => continuous_pi fun j =>
        continuous_pi fun k => (continuous_apply i).comp
          ((continuous_apply k).comp (continuous_apply j))
      continuous_invFun := continuous_pi fun j => continuous_pi fun k =>
        continuous_pi fun i => (continuous_apply k).comp
          ((continuous_apply j).comp (continuous_apply i)) }
  (Units.mapContinuousMulEquiv (eMatrix.trans ePi)).trans ContinuousMulEquiv.piUnits

theorem compositeBlockContinuousEquiv_apply (c : E ≃ₐ[F] (Fin p → E')) (hc : Continuous c)
    (hi : Continuous c.symm) (γ : GeneralLinear m E) :
    compositeBlockContinuousEquiv hm c hc hi γ = compositeBlockEquiv hm c γ := by
  funext i
  apply Units.ext
  rfl

variable [TopologicalSpace F] [IsTopologicalRing F]

/-- Reindexing `GL_N(F) ≃ GL_l(F)` along `N = l` followed by conjugation by `x`, as an
isomorphism of topological groups. -/
def conjReindexContinuous {N l : ℕ} (h : N = l) (x : GeneralLinear l F) :
    GeneralLinear N F ≃ₜ* GeneralLinear l F where
  toMulEquiv := (GeneralLinear.reindex (finCongr h)).trans (MulAut.conj x)
  continuous_toFun := by
    change Continuous fun g => x * GeneralLinear.reindex (finCongr h) g * x⁻¹
    exact (continuous_const.mul (GeneralLinear.reindexContinuous (R := F) (finCongr h)).continuous).mul
      continuous_const
  continuous_invFun := by
    change Continuous fun g => (GeneralLinear.reindex (finCongr h)).symm (x⁻¹ * g * x)
    exact (GeneralLinear.reindexContinuous (R := F) (finCongr h)).symm.continuous.comp
      ((continuous_const.mul continuous_id).mul continuous_const)

theorem conjReindexContinuous_apply {N l : ℕ} (h : N = l) (x : GeneralLinear l F)
    (g : GeneralLinear N F) :
    conjReindexContinuous h x g = x * GeneralLinear.reindex (finCongr h) g * x⁻¹ :=
  rfl

variable [IsTopologicalRing E] [IsTopologicalRing E']

local notation "B" => cyclicInductionSplitBlockShape m (p + 1) hm

set_option maxHeartbeats 1600000 in
/-- Composite orbital descent. Let `E ≅ E'^(p+1)` through coordinates `c`, compatible with the
generators `σ` of `E` and `τ` of `E'`, and let `x` conjugate the reindexed restriction of
the block diagonal element of `GL_{m(p+1)}(E')` to the restriction of the element of `GL_m(E)`.
If the test `φ'(g) = φ(x g x⁻¹)` on `GL_{m(p+1)q}(F)` matches `f'` on `GL_{m(p+1)}(E')` for the
weight `ω'(g) = ω(x g x⁻¹)` and the cyclic induction factor of `E'/F`, and `f'` and `ψ` satisfy
the Levi descent identity with the factor `√|N relDisc|`, then `φ` and `ψ ∘ c` match for the
cyclic induction factor of `E/F`. -/
theorem areWeightedTransferMatching_composite [Module.Finite F E']
    [MeasurableSpace (GeneralLinear (m * ((p + 1) * q)) F)]
    [BorelSpace (GeneralLinear (m * ((p + 1) * q)) F)]
    [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
    [MeasurableSpace (GeneralLinear (m * (p + 1) * q) F)]
    [BorelSpace (GeneralLinear (m * (p + 1) * q) F)]
    [MeasurableSpace (GeneralLinear (m * (p + 1)) E')]
    [BorelSpace (GeneralLinear (m * (p + 1)) E')]
    [MeasurableSpace ((B).Levi E')] [BorelSpace ((B).Levi E')]
    [T2Space (GeneralLinear (m * (p + 1)) E')]
    [LocallyCompactSpace (GeneralLinear (m * (p + 1)) E')]
    [SecondCountableTopology (GeneralLinear (m * (p + 1)) E')]
    {σ : E ≃ₐ[F] E} {τ : E' ≃ₐ[F] E'} (hσ : IsCyclicAlgebra σ ((p + 1) * q))
    (hτ : IsCyclicAlgebra τ q) (c : E ≃ₐ[F] (Fin (p + 1) → E')) (hc : Continuous c)
    (hi : Continuous c.symm)
    (hshift : ∀ (x : E) (j : Fin p), c (σ x) j.castSucc = c x j.succ)
    (hwrap : ∀ x : E, c (σ x) (Fin.last p) = τ (c x 0))
    (aF : F →* ℝ) (ha : ∀ t : F, 0 ≤ aF t) (b : Module.Basis (Fin ((p + 1) * q)) F E)
    (b' : Module.Basis (Fin q) F E')
    (hb' : Continuous (algebraRestrictionEmbedding b' (m * (p + 1))))
    (κ : Fˣ →* Circle) (hκ : ∀ a : Fˣ, (∃ y : E', Algebra.norm F y = a) → κ a = 1)
    (e₀ : E) (hEig : σ e₀ = (-1) ^ (m * ((p + 1) * q - 1)) * e₀)
    (x : GeneralLinear (m * ((p + 1) * q)) F)
    (hx : ∀ γ : GeneralLinear m E, algebraRestrictionEmbedding b m γ =
      x * GeneralLinear.reindex (finCongr (Nat.mul_assoc m (p + 1) q))
        (algebraRestrictionEmbedding b' (m * (p + 1))
          ((B).leviEmbedding E' (compositeBlockEquiv hm c γ))) * x⁻¹)
    (ω : GeneralLinear (m * ((p + 1) * q)) F →* Circle)
    (ω' : GeneralLinear (m * (p + 1) * q) F →* Circle)
    (hω : ∀ g, ω' g = ω (x * GeneralLinear.reindex (finCongr (Nat.mul_assoc m (p + 1) q)) g * x⁻¹))
    (μG : Measure (GeneralLinear (m * ((p + 1) * q)) F))
    (μG' : Measure (GeneralLinear (m * (p + 1) * q) F))
    (hμ : μG = μG'.map fun g =>
      x * GeneralLinear.reindex (finCongr (Nat.mul_assoc m (p + 1) q)) g * x⁻¹)
    (μH : Measure (GeneralLinear m E)) (μH' : Measure (GeneralLinear (m * (p + 1)) E'))
    [μH'.IsHaarMeasure] [μH'.IsMulRightInvariant]
    (φ : GeneralLinear (m * ((p + 1) * q)) F → ℂ) (φ' : GeneralLinear (m * (p + 1) * q) F → ℂ)
    (hφ : ∀ g, φ' g = φ (x * GeneralLinear.reindex (finCongr (Nat.mul_assoc m (p + 1) q)) g * x⁻¹))
    (f' : GeneralLinear (m * (p + 1)) E' → ℂ) (ψ : (B).Levi E' → ℂ)
    (hmatch : AreWeightedTransferMatching (algebraRestrictionEmbedding b' (m * (p + 1))) ω'
      (algebraInductionTransferFactor aF b' κ τ (c e₀ 0)) μG' μH' φ' f')
    (hdesc : ∀ z : (B).Levi E', IsRegularSemisimple ((B).leviEmbedding E' z) →
      ∀ (μA : Measure C[z]) [μA.IsHaarMeasure] [μA.IsMulRightInvariant]
        (μZ : Measure (glCentralizer ((B).leviEmbedding E' z)))
        [μZ.IsHaarMeasure] [μZ.IsMulRightInvariant]
        (νA : Measure (LeftQuotient C[z]))
        (νZ : Measure (LeftQuotient (glCentralizer ((B).leviEmbedding E' z)))),
      IsCompatible _ (μH.map (compositeBlockEquiv hm c)) μA νA → IsCompatible _ μH' μZ νZ →
      μA.map (fun x : C[z] => (B).leviEmbedding E' x.val) = μZ.map Subtype.val →
      (Real.sqrt (aF (Algebra.norm F (relativeParabolicDiscriminant (B) E' z))) : ℂ) *
          orbitalIntegral ((B).leviEmbedding E' z) νZ f' = orbitalIntegral z νA ψ) :
    AreWeightedTransferMatching (algebraRestrictionEmbedding b m) ω
      (algebraInductionTransferFactor aF b κ σ e₀) μG μH φ (ψ ∘ compositeBlockEquiv hm c) := by
  have h : m * (p + 1) * q = m * ((p + 1) * q) := Nat.mul_assoc _ _ _
  let eH := compositeBlockContinuousEquiv hm c hc hi
  let eG := conjReindexContinuous (F := F) h x
  have heH : (⇑eH : GeneralLinear m E → (B).Levi E') = ⇑(compositeBlockEquiv hm c) :=
    funext (compositeBlockContinuousEquiv_apply hm c hc hi)
  have hψ : ψ ∘ compositeBlockEquiv hm c = ψ ∘ eH := by rw [heH]
  rw [hψ]
  refine areWeightedTransferMatching_of_leviDescent (B) eH eG (algebraRestrictionEmbedding b m)
    (algebraRestrictionEmbedding b' (m * (p + 1))) hb' ?_ ?_ ω
    (algebraInductionTransferFactor aF b κ σ e₀) (algebraInductionTransferFactor aF b' κ τ (c e₀ 0))
    (fun z => (Real.sqrt (aF (Algebra.norm F (relativeParabolicDiscriminant (B) E' z))) : ℂ))
    ?_ μG μH μH' φ f' ψ ?_ ?_
  · intro γ
    rw [conjReindexContinuous_apply, compositeBlockContinuousEquiv_apply, hx γ]
  · intro γ hγ
    rw [compositeBlockContinuousEquiv_apply]
    obtain ⟨h₁, h₂⟩ := isRegularSemisimple_compositeLevi hm hτ c b b' h γ hγ
    exact ⟨h₂, h₁⟩
  · intro γ hγ
    rw [compositeBlockContinuousEquiv_apply]
    exact algebraInductionTransferFactor_composite hm hσ hτ c hshift hwrap aF ha b b' κ hκ e₀
      hEig γ hγ
  · have hωe : ω.comp eG.toMonoidHom = ω' := by
      ext g
      rw [hω g]
      rfl
    have hμe : μG.map eG.symm = μG' := by
      have hμ' : μG = μG'.map eG := hμ
      rw [hμ', Measure.map_map (map_continuous eG.symm).measurable (map_continuous eG).measurable]
      have hid : (⇑eG.symm ∘ ⇑eG) = id := funext fun g => eG.symm_apply_apply g
      rw [hid, Measure.map_id]
    have hφe : φ ∘ eG = φ' := funext fun g => (hφ g).symm
    rw [hωe, hμe, hφe]
    exact hmatch
  · intro z hz μA _ _ μZ _ _ νA νZ hA hZ hAZ
    rw [heH] at hA
    exact hdesc z hz μA μZ νA νZ hA hZ hAZ

end Composite

/-- Composite orbital descent (Henniart–Herb §7.8). For an algebra `E ≅ E'^(p+1)` over a cyclic
field extension `E'/F` of degree `q`, with coordinates compatible with the generators and a
conjugator `x` from the reindexed restriction of the block diagonal embedding to the restriction
embedding of `GL_m(E)`, a test matching `f'` on `GL_{m(p+1)}(E')` after pullback by this conjugacy, with
`f'` and `ψ` related by the Levi descent identity with the factor `√|N relDisc|`, matches
`ψ ∘ c` on `GL_m(E)` for the cyclic induction factor of `E/F`. -/
def CyclicInductionCompositeOrbitalDescentStatement : Prop :=
  ∀ (F : Type u) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    (E : Type v) [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra F E]
    (E' : Type w) [Field E'] [TopologicalSpace E'] [IsTopologicalRing E'] [Algebra F E']
    [Module.Finite F E'] (m p q : ℕ) (hm : 0 < m)
    [MeasurableSpace (GeneralLinear (m * ((p + 1) * q)) F)]
    [BorelSpace (GeneralLinear (m * ((p + 1) * q)) F)]
    [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
    [MeasurableSpace (GeneralLinear (m * (p + 1) * q) F)]
    [BorelSpace (GeneralLinear (m * (p + 1) * q) F)]
    [MeasurableSpace (GeneralLinear (m * (p + 1)) E')]
    [BorelSpace (GeneralLinear (m * (p + 1)) E')]
    [MeasurableSpace ((cyclicInductionSplitBlockShape m (p + 1) hm).Levi E')]
    [BorelSpace ((cyclicInductionSplitBlockShape m (p + 1) hm).Levi E')]
    [T2Space (GeneralLinear (m * (p + 1)) E')]
    [LocallyCompactSpace (GeneralLinear (m * (p + 1)) E')]
    [SecondCountableTopology (GeneralLinear (m * (p + 1)) E')]
    (σ : E ≃ₐ[F] E) (τ : E' ≃ₐ[F] E'), IsCyclicAlgebra σ ((p + 1) * q) →
    IsCyclicAlgebra τ q →
    ∀ c : E ≃ₐ[F] (Fin (p + 1) → E'), Continuous c → Continuous c.symm →
    (∀ (x : E) (j : Fin p), c (σ x) j.castSucc = c x j.succ) →
    (∀ x : E, c (σ x) (Fin.last p) = τ (c x 0)) →
    ∀ (aF : F →* ℝ), (∀ t : F, 0 ≤ aF t) →
    ∀ (b : Module.Basis (Fin ((p + 1) * q)) F E) (b' : Module.Basis (Fin q) F E'),
    Continuous (algebraRestrictionEmbedding b' (m * (p + 1))) →
    ∀ κ : Fˣ →* Circle, (∀ a : Fˣ, (∃ y : E', Algebra.norm F y = a) → κ a = 1) →
    ∀ e₀ : E, σ e₀ = (-1) ^ (m * ((p + 1) * q - 1)) * e₀ →
    ∀ x : GeneralLinear (m * ((p + 1) * q)) F,
    (∀ γ : GeneralLinear m E, algebraRestrictionEmbedding b m γ =
      x * GeneralLinear.reindex (finCongr (Nat.mul_assoc m (p + 1) q))
        (algebraRestrictionEmbedding b' (m * (p + 1))
          ((cyclicInductionSplitBlockShape m (p + 1) hm).leviEmbedding E'
            (compositeBlockEquiv hm c γ))) * x⁻¹) →
    ∀ (ω : GeneralLinear (m * ((p + 1) * q)) F →* Circle)
      (ω' : GeneralLinear (m * (p + 1) * q) F →* Circle),
    (∀ g, ω' g =
      ω (x * GeneralLinear.reindex (finCongr (Nat.mul_assoc m (p + 1) q)) g * x⁻¹)) →
    ∀ (μG : Measure (GeneralLinear (m * ((p + 1) * q)) F))
      (μG' : Measure (GeneralLinear (m * (p + 1) * q) F)),
    μG = μG'.map (fun g =>
      x * GeneralLinear.reindex (finCongr (Nat.mul_assoc m (p + 1) q)) g * x⁻¹) →
    ∀ (μH : Measure (GeneralLinear m E)) (μH' : Measure (GeneralLinear (m * (p + 1)) E')),
    μH'.IsHaarMeasure → μH'.IsMulRightInvariant →
    ∀ (φ : GeneralLinear (m * ((p + 1) * q)) F → ℂ)
      (φ' : GeneralLinear (m * (p + 1) * q) F → ℂ),
    (∀ g, φ' g =
      φ (x * GeneralLinear.reindex (finCongr (Nat.mul_assoc m (p + 1) q)) g * x⁻¹)) →
    ∀ (f' : GeneralLinear (m * (p + 1)) E' → ℂ)
      (ψ : (cyclicInductionSplitBlockShape m (p + 1) hm).Levi E' → ℂ),
    AreWeightedTransferMatching (algebraRestrictionEmbedding b' (m * (p + 1))) ω'
      (algebraInductionTransferFactor aF b' κ τ (c e₀ 0)) μG' μH' φ' f' →
    (∀ z : (cyclicInductionSplitBlockShape m (p + 1) hm).Levi E',
      IsRegularSemisimple ((cyclicInductionSplitBlockShape m (p + 1) hm).leviEmbedding E' z) →
      ∀ (μA : Measure C[z]) [μA.IsHaarMeasure] [μA.IsMulRightInvariant]
        (μZ : Measure (glCentralizer
          ((cyclicInductionSplitBlockShape m (p + 1) hm).leviEmbedding E' z)))
        [μZ.IsHaarMeasure] [μZ.IsMulRightInvariant]
        (νA : Measure (LeftQuotient C[z]))
        (νZ : Measure (LeftQuotient (glCentralizer
          ((cyclicInductionSplitBlockShape m (p + 1) hm).leviEmbedding E' z)))),
      IsCompatible _ (μH.map (compositeBlockEquiv hm c)) μA νA → IsCompatible _ μH' μZ νZ →
      μA.map (fun x : C[z] =>
          (cyclicInductionSplitBlockShape m (p + 1) hm).leviEmbedding E' x.val) =
        μZ.map Subtype.val →
      (Real.sqrt (aF (Algebra.norm F (relativeParabolicDiscriminant
          (cyclicInductionSplitBlockShape m (p + 1) hm) E' z))) : ℂ) *
          orbitalIntegral ((cyclicInductionSplitBlockShape m (p + 1) hm).leviEmbedding E' z)
            νZ f' = orbitalIntegral z νA ψ) →
    AreWeightedTransferMatching (algebraRestrictionEmbedding b m) ω
      (algebraInductionTransferFactor aF b κ σ e₀) μG μH φ (ψ ∘ compositeBlockEquiv hm c)

/-- Proof of `CyclicInductionCompositeOrbitalDescentStatement` by
`areWeightedTransferMatching_composite`. -/
theorem cyclicInductionCompositeOrbitalDescent :
    CyclicInductionCompositeOrbitalDescentStatement.{u, v, w} := by
  intro F _ _ _ E _ _ _ _ E' _ _ _ _ _ m p q hm _ _ _ _ _ _ _ _ _ _ _ _ _ σ τ hσ hτ c hc hi
    hshift hwrap aF ha b b' hb' κ hκ e₀ hEig x hx ω ω' hω μG μG' hμ μH μH' _ _ φ φ' hφ f' ψ
    hmatch hdesc
  exact areWeightedTransferMatching_composite hm hσ hτ c hc hi hshift hwrap aF ha b b' hb' κ hκ
    e₀ hEig x hx ω ω' hω μG μG' hμ μH μH' φ φ' hφ f' ψ hmatch hdesc

end Langlands.BaseChange
