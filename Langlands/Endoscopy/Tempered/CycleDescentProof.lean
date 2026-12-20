import Langlands.BaseChange.ExactNormTwistedMatching
import Langlands.Endoscopy.Tempered.CycleDescentStatement
import Langlands.Endoscopy.Tempered.CycleExtensionStatement

/-!
# Proof of simple descent for twisted cyclic products

This file proves `CycleDescentStatement`.
-/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open MeasureTheory _root_.Topology HarmonicAnalysis BaseChange TraceFormula QuotientIntegration

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v w t u'

namespace CycleDescent

section Algebra

variable {G : Type u} [Group G]

/-! ### Twisted conjugacy as an equivalence relation -/

theorem twistedConjugate_refl {F : Type*} [FunLike F G G] [MonoidHomClass F G G] (θ : F)
    (δ : G) : IsTwistedConjugate ⊤ θ δ δ :=
  ⟨1, Subgroup.mem_top _, by simp⟩

theorem twistedConjugate_symm {F : Type*} [FunLike F G G] [MonoidHomClass F G G] {θ : F}
    {δ δ' : G} (h : IsTwistedConjugate ⊤ θ δ δ') : IsTwistedConjugate ⊤ θ δ' δ := by
  obtain ⟨x, -, rfl⟩ := h
  refine ⟨x⁻¹, Subgroup.mem_top _, ?_⟩
  simp [map_inv, mul_assoc]

theorem twistedConjugate_trans {F : Type*} [FunLike F G G] [MonoidHomClass F G G] {θ : F}
    {δ δ' δ'' : G} (h : IsTwistedConjugate ⊤ θ δ δ') (h' : IsTwistedConjugate ⊤ θ δ' δ'') :
    IsTwistedConjugate ⊤ θ δ δ'' := by
  obtain ⟨x, -, rfl⟩ := h
  obtain ⟨y, -, rfl⟩ := h'
  refine ⟨x * y, Subgroup.mem_top _, ?_⟩
  simp [map_mul, mul_assoc]

/-! ### Index reversal and the conventions of KMSW -/

theorem rev_finRotate_symm (m : ℕ) (i : Fin (m + 1)) :
    Fin.rev ((finRotate (m + 1)).symm i) = finRotate (m + 1) (Fin.rev i) := by
  obtain ⟨j, rfl⟩ := (finRotate (m + 1)).surjective i
  rw [Equiv.symm_apply_apply]
  apply Fin.ext
  have hj := j.isLt
  simp only [coe_finRotate, Fin.val_rev, Fin.ext_iff, Fin.val_last]
  split_ifs <;> omega

theorem kmswShift_rev (θ : G →* G) (m : ℕ) (x : Fin (m + 1) → G) :
    kmswShift θ m (fun i => x (Fin.rev i)) = fun i => cycleShift θ m x (Fin.rev i) := by
  funext i
  change (if i = 0 then θ (x (Fin.rev ((finRotate (m + 1)).symm i)))
    else x (Fin.rev ((finRotate (m + 1)).symm i))) = _
  rw [cycleShift_apply, rev_finRotate_symm]
  by_cases hi : i = 0
  · subst hi
    simp [Fin.rev_zero]
  · have : Fin.rev i ≠ Fin.last m := by
      intro h
      apply hi
      rw [← Fin.rev_rev i, h, Fin.rev_last]
    simp [hi, this]

theorem kmswProduct_rev {m : ℕ} (x : Fin (m + 1) → G) :
    kmswProduct (fun i => x (Fin.rev i)) = (List.ofFn x).prod := by
  simp [kmswProduct, Fin.rev_rev]

/-! ### The ordered product and twisted conjugation -/

/-- Telescoping of consecutive conjugates. -/
theorem consecutiveProduct {k : ℕ} (d : Fin k → G) (x : Fin (k + 1) → G) :
    (List.ofFn (fun i : Fin k ↦ (x i.castSucc)⁻¹ * d i * x i.succ)).prod =
      (x 0)⁻¹ * (List.ofFn d).prod * x (Fin.last k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
      have h := ih (Fin.tail d) (Fin.tail x)
      simp only [Fin.tail, Fin.succ_last] at h
      have hindices (i : Fin k) : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
      simp_rw [hindices]
      rw [h]
      change (x 0)⁻¹ * d 0 * x (Fin.succ 0) *
          ((x (Fin.succ 0))⁻¹ * (List.ofFn (Fin.tail d)).prod * x (Fin.last (k + 1))) =
        (x 0)⁻¹ * (d 0 * (List.ofFn (Fin.tail d)).prod) * x (Fin.last (k + 1))
      group

theorem ofFn_prod_succ_last {m : ℕ} (x : Fin (m + 1) → G) :
    (List.ofFn x).prod = (List.ofFn fun i : Fin m => x i.castSucc).prod * x (Fin.last m) := by
  rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]

theorem ofFn_prod_twistedConj (θ : G →* G) (m : ℕ) (x δ : Fin (m + 1) → G) :
    (List.ofFn (twistedConj (cycleShift θ m) x δ)).prod =
      twistedConj θ (x 0) (List.ofFn δ).prod := by
  rw [ofFn_prod_succ_last, ofFn_prod_succ_last δ]
  have hc (i : Fin m) : twistedConj (cycleShift θ m) x δ i.castSucc =
      (x i.castSucc)⁻¹ * δ i.castSucc * x i.succ := by
    simp [twistedConj_apply, cycleShift_castSucc]
  simp_rw [hc]
  rw [consecutiveProduct (fun i => δ i.castSucc) x]
  simp only [twistedConj_apply, Pi.mul_apply, Pi.inv_apply, cycleShift_last]
  group

theorem ofFn_prod_snoc_one {m : ℕ} (g : G) :
    (List.ofFn (Fin.snoc (1 : Fin m → G) g : Fin (m + 1) → G)).prod = g := by
  rw [ofFn_prod_succ_last]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Every element is conjugate to `(1, …, 1, g)` with `g` its ordered product, by an element
with first coordinate `1`. -/
theorem twistedConjugate_snoc (θ : G →* G) (m : ℕ) (δ : Fin (m + 1) → G) :
    IsTwistedConjugate ⊤ (cycleShift θ m) δ
      (Fin.snoc (1 : Fin m → G) (List.ofFn δ).prod : Fin (m + 1) → G) := by
  let x : Fin (m + 1) → G := fun k => ((List.ofFn δ).take k).prod⁻¹
  have hx0 : x 0 = 1 := by simp [x]
  have hlen : (List.ofFn δ).length = m + 1 := List.length_ofFn
  have hstep (k : ℕ) (hk : k < m + 1) :
      ((List.ofFn δ).take (k + 1)).prod = ((List.ofFn δ).take k).prod * δ ⟨k, hk⟩ := by
    rw [List.prod_take_succ _ _ (by rw [hlen]; exact hk), List.getElem_ofFn]
  refine ⟨x, Subgroup.mem_top _, ?_⟩
  funext i
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    simp only [Pi.mul_apply, Pi.inv_apply, cycleShift_last, hx0, map_one, mul_one, x, inv_inv]
    rw [Fin.val_last]
    rw [show δ (Fin.last m) = δ ⟨m, Nat.lt_succ_self m⟩ from rfl, ← hstep m (Nat.lt_succ_self m),
      List.take_of_length_le (by rw [hlen])]
  | cast i =>
    rw [Fin.snoc_castSucc]
    simp only [Pi.mul_apply, Pi.inv_apply, cycleShift_castSucc, x, inv_inv, Pi.one_apply]
    rw [Fin.val_succ, hstep i (by omega), Fin.val_castSucc]
    exact mul_inv_cancel _

theorem twistedConjugate_iff (θ : G →* G) (m : ℕ) (δ δ' : Fin (m + 1) → G) :
    IsTwistedConjugate ⊤ (cycleShift θ m) δ δ' ↔
      IsTwistedConjugate ⊤ θ (List.ofFn δ).prod (List.ofFn δ').prod := by
  constructor
  · rintro ⟨x, -, rfl⟩
    refine ⟨x 0, Subgroup.mem_top _, ?_⟩
    rw [← twistedConj_apply, ← ofFn_prod_twistedConj, twistedConj_apply]
  · rintro ⟨y, -, hy⟩
    refine twistedConjugate_trans (twistedConjugate_snoc θ m δ) (twistedConjugate_trans ?_
      (twistedConjugate_symm (twistedConjugate_snoc θ m δ')))
    refine ⟨fun _ => y, Subgroup.mem_top _, ?_⟩
    rw [← hy]
    funext i
    induction i using Fin.lastCases with
    | last => simp [Fin.snoc_last, cycleShift_last]
    | cast i => simp [Fin.snoc_castSucc, cycleShift_castSucc]

theorem ofFn_prod_map {H : Type*} [Group H] (ι : G →* H) {m : ℕ} (δ : Fin (m + 1) → G) :
    (List.ofFn fun i => ι (δ i)).prod = ι (List.ofFn δ).prod := by
  rw [map_list_prod, List.map_ofFn]
  rfl

theorem kmswProduct_twistedConj (θ : G →* G) (m : ℕ) (h g : Fin (m + 1) → G) :
    kmswProduct (h * g * kmswShift θ m h⁻¹) =
      h (Fin.last m) * kmswProduct g * θ (h (Fin.last m))⁻¹ := by
  let h' : Fin (m + 1) → G := fun i => h (Fin.rev i)
  let g' : Fin (m + 1) → G := fun i => g (Fin.rev i)
  have hh : h⁻¹ = fun i => h'⁻¹ (Fin.rev i) := by
    funext i
    simp [h', Fin.rev_rev]
  have hshift : kmswShift θ m h⁻¹ = fun i => cycleShift θ m h'⁻¹ (Fin.rev i) := by
    rw [hh, kmswShift_rev]
  have hrev : (h * g * kmswShift θ m h⁻¹) =
      fun i => twistedConj (cycleShift θ m) h'⁻¹ g' (Fin.rev i) := by
    rw [hshift]
    funext i
    simp [twistedConj_apply, h', g', Fin.rev_rev]
  rw [hrev, kmswProduct_rev, ofFn_prod_twistedConj]
  have hg : kmswProduct g = (List.ofFn g').prod := by
    rw [← kmswProduct_rev]
    simp [g', Fin.rev_rev]
  rw [hg]
  simp [twistedConj_apply, h', Fin.rev_zero, map_inv]

theorem classSystem (θ : G →* G) (m : ℕ) {I : Type v} {R R' : I → Type w} (N : I → G → Prop)
    (rep : ∀ γ, R γ → G) (rep' : ∀ γ, R' γ → Fin (m + 1) → G) (e : ∀ γ, R' γ ≃ R γ)
    (hrep : ∀ γ r, (List.ofFn (rep' γ r)).prod = rep γ (e γ r))
    (hN : IsClassSystem θ N rep) :
    IsClassSystem (cycleShift θ m) (fun γ δ => N γ (List.ofFn δ).prod) rep' := by
  intro γ
  refine ⟨fun δ => ?_, fun r r' hrr' => ?_⟩
  · show N γ (List.ofFn δ).prod ↔ _
    rw [(hN γ).1]
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨(e γ).symm r, ?_⟩
      rw [twistedConjugate_iff, hrep, Equiv.apply_symm_apply]
      exact hr
    · rintro ⟨r', hr'⟩
      refine ⟨e γ r', ?_⟩
      rw [twistedConjugate_iff, hrep] at hr'
      exact hr'
  · rw [twistedConjugate_iff, hrep, hrep] at hrr'
    exact (e γ).injective ((hN γ).2 _ _ hrr')

end Algebra

/-! ### Linearity of matching -/

section Linear

theorem twistedOrbitFunction_add {G : Type u} [Group G] (θ : G →* G) (δ : G) (f₁ f₂ : G → ℂ) :
    twistedOrbitFunction θ δ (f₁ + f₂) =
      twistedOrbitFunction θ δ f₁ + twistedOrbitFunction θ δ f₂ := by
  funext q
  induction q using Quotient.inductionOn with
  | h x => rfl

theorem twistedOrbitFunction_smul {G : Type u} [Group G] (θ : G →* G) (δ : G) (c : ℂ)
    (f : G → ℂ) :
    twistedOrbitFunction θ δ (c • f) = c • twistedOrbitFunction θ δ f := by
  funext q
  induction q using Quotient.inductionOn with
  | h x => rfl

theorem twistedOrbitFunction_zero {G : Type u} [Group G] (θ : G →* G) (δ : G) :
    twistedOrbitFunction θ δ (0 : G → ℂ) = 0 := by
  funext q
  induction q using Quotient.inductionOn with
  | h x => rfl

namespace TwistedTransferDatum

variable {G : Type u} [Group G] [TopologicalSpace G] [MeasurableSpace G]

variable {θ : G →* G} {I : Type v} {T : Type t} [AddCommGroup T] [Module ℂ T]

theorem matches_zero (D : TwistedTransferDatum.{u, v, w} G θ I) (SO : I → T →ₗ[ℂ] ℂ) :
    D.Matches SO 0 0 := by
  intro γ
  rw [map_zero]
  symm
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [twistedOrbitalIntegral, twistedOrbitFunction_zero]
  simp

theorem matches_add (D : TwistedTransferDatum.{u, v, w} G θ I) (SO : I → T →ₗ[ℂ] ℂ)
    {f₁ f₂ : G → ℂ} {h₁ h₂ : T}
    (hi₁ : ∀ γ r, Integrable (twistedOrbitFunction θ (D.rep γ r) f₁)
      (D.quotientMeasure (D.rep γ r)))
    (hi₂ : ∀ γ r, Integrable (twistedOrbitFunction θ (D.rep γ r) f₂)
      (D.quotientMeasure (D.rep γ r)))
    (H₁ : D.Matches SO f₁ h₁) (H₂ : D.Matches SO f₂ h₂) :
    D.Matches SO (f₁ + f₂) (h₁ + h₂) := by
  intro γ
  rw [map_add, H₁ γ, H₂ γ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [twistedOrbitalIntegral, twistedOrbitalIntegral, twistedOrbitalIntegral,
    twistedOrbitFunction_add, integral_add' (hi₁ γ r) (hi₂ γ r), mul_add]

theorem matches_smul (D : TwistedTransferDatum.{u, v, w} G θ I) (SO : I → T →ₗ[ℂ] ℂ)
    (c : ℂ) {f : G → ℂ} {h : T} (H : D.Matches SO f h) :
    D.Matches SO (c • f) (c • h) := by
  intro γ
  rw [map_smul, H γ, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [twistedOrbitalIntegral, twistedOrbitalIntegral, twistedOrbitFunction_smul]
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
  ring

end TwistedTransferDatum

end Linear

/-! ### Measures and orbital integrals on the cyclic product -/

section Analysis

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] in
theorem continuous_cycleShift (θ : G →* G) (hθ : Continuous θ) (m : ℕ) :
    Continuous (cycleShift θ m) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i = Fin.last m
  · have h : (fun g => cycleShift θ m g i) = fun g => θ (g (finRotate (m + 1) i)) :=
      funext fun g => by simp [cycleShift_apply, hi]
    rw [h]
    exact hθ.comp (continuous_apply _)
  · have h : (fun g => cycleShift θ m g i) = fun g => g (finRotate (m + 1) i) :=
      funext fun g => by simp [cycleShift_apply, hi]
    rw [h]
    exact continuous_apply _

omit [T2Space G] [LocallyCompactSpace G] in
/-- Transport of a right-invariant Haar measure along `cycleCentralizerEquiv`. -/
theorem centralizerMeasure_map (θ : G →* G) (m : ℕ) (δ : Fin (m + 1) → G)
    (μZ : Measure (twistedCentralizer θ (List.ofFn δ).prod)) [μZ.IsHaarMeasure]
    [μZ.IsMulRightInvariant] :
    (μZ.map (cycleCentralizerEquiv θ m δ).symm).IsHaarMeasure ∧
      (μZ.map (cycleCentralizerEquiv θ m δ).symm).IsMulRightInvariant ∧
      MeasurePreserving (cycleCentralizerEquiv θ m δ)
        (μZ.map (cycleCentralizerEquiv θ m δ).symm) μZ := by
  set e := cycleCentralizerEquiv θ m δ
  have he : Measurable e := e.continuous.measurable
  have hes : Measurable e.symm := e.symm.continuous.measurable
  refine ⟨e.symm.isHaarMeasure_map μZ, ⟨fun g => ?_⟩, ⟨he, ?_⟩⟩
  · have hcomp : (fun x => x * g) ∘ e.symm = e.symm ∘ (fun x => x * e g) := by
      funext x
      simp [map_mul]
    rw [Measure.map_map (measurable_mul_const g) hes, hcomp,
      ← Measure.map_map hes (measurable_mul_const (e g)), map_mul_right_eq_self]
  · have hcomp : e ∘ e.symm = id := funext fun x => e.apply_symm_apply x
    rw [Measure.map_map he hes, hcomp, Measure.map_id]

/-- The orbital integral of a pure tensor on the cyclic product is the orbital integral of the
ordered convolution of its factors (`cyclicProductConvolutionOrbitalIntegral_eq`,
`integral_splitProductFiber`). -/
theorem orbitalIntegral_piTensor (θ : G →* G) (hθ : Continuous θ) (m : ℕ)
    (δ : Fin (m + 1) → G) {μ : Measure G} [μ.IsHaarMeasure]
    {μC : Measure (twistedCentralizer (cycleShift θ m) δ)}
    {νC : Measure (LeftQuotient (twistedCentralizer (cycleShift θ m) δ))}
    {μZ : Measure (twistedCentralizer θ (List.ofFn δ).prod)}
    {νZ : Measure (LeftQuotient (twistedCentralizer θ (List.ofFn δ).prod))}
    (hC : IsCentralizerNormalized (cycleShift θ m) δ (Measure.pi fun _ => μ) μC νC)
    (hZ : IsCentralizerNormalized θ (List.ofFn δ).prod μ μZ νZ)
    (he : MeasurePreserving (cycleCentralizerEquiv θ m δ) μC μZ)
    (hOrbit : IsClosedEmbedding (twistedOrbitFunction θ (List.ofFn δ).prod id))
    (ψ : Fin (m + 1) → SchwartzBruhat G) :
    twistedOrbitalIntegral (cycleShift θ m) δ νC ⇑(SchwartzBruhat.piTensor ψ) =
      twistedOrbitalIntegral θ (List.ofFn δ).prod νZ ⇑(convolutionProduct μ ψ) := by
  obtain ⟨hCH, hCR, hνC⟩ := hC
  obtain ⟨hZH, hZR, hνZ⟩ := hZ
  let κ := ContinuousMulEquiv.refl (Fin (m + 1) → G)
  have hshift : ∀ (x : Fin (m + 1) → G) (i : Fin m),
      κ (cycleShift θ m x) i.castSucc = κ x i.succ := fun x i => cycleShift_castSucc θ m x i
  have hwrap : ∀ x : Fin (m + 1) → G, κ (cycleShift θ m x) (Fin.last m) = θ (κ x 0) :=
    fun x => cycleShift_last θ m x
  have hκ : MeasurePreserving κ (Measure.pi fun _ : Fin (m + 1) => μ)
      (Measure.pi fun _ : Fin (m + 1) => μ) := MeasurePreserving.id _
  have he' : MeasurePreserving (cyclicProductCentralizerEquiv κ (cycleShift θ m) θ hshift hwrap δ)
      μC μZ := he
  -- Give the two instances at the ordered product explicitly since the chart is the identity.
  have h := @cyclicProductConvolutionOrbitalIntegral_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    κ (cycleShift θ m) θ hshift hwrap δ (continuous_cycleShift θ hθ m) hθ
    μ _ _ hκ μC _ _ μZ hZH hZR νC νZ hνC hνZ he' hOrbit
    (fun i => ⇑(ψ i)) (fun i => (ψ i).continuous) (fun i => (ψ i).hasCompactSupport)
  have hconv : splitFiberConvolution μ (fun i => ⇑(ψ i)) = ⇑(convolutionProduct μ ψ) :=
    funext fun y => integral_splitProductFiber μ ψ y
  rw [hconv] at h
  exact h

end Analysis

/-! ### Descent of matching -/

section Descent

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- Descent of matching for pure tensors and their spans, and existence of matching tests. -/
theorem analyticDescent (μ : Measure G) [μ.IsHaarMeasure] (θ : G →* G) (hθ : Continuous θ)
    (m : ℕ) {I : Type v} {T : Type t} [AddCommGroup T] [Module ℂ T] (SO : I → T →ₗ[ℂ] ℂ)
    (D : TwistedTransferDatum.{u, v, w} G θ I)
    (D' : TwistedTransferDatum.{u, v, w} (Fin (m + 1) → G) (cycleShift θ m) I)
    (e : ∀ γ, D'.Rep γ ≃ D.Rep γ) (ΔK : I → (Fin (m + 1) → G) → ℂ)
    (hD : D.IsNormalized μ)
    (hOrbit : ∀ γ r, IsClosedEmbedding (twistedOrbitFunction θ (D.rep γ r) id))
    (hD' : D'.IsNormalized (Measure.pi fun _ : Fin (m + 1) => μ))
    (hrep : ∀ γ r, (List.ofFn (D'.rep γ r)).prod = D.rep γ (e γ r))
    (hcent : ∀ γ r, MeasurePreserving (cycleCentralizerEquiv θ m (D'.rep γ r))
      (D'.centralizerMeasure (D'.rep γ r)) (D.centralizerMeasure (List.ofFn (D'.rep γ r)).prod))
    (hfac : ∀ γ x, D'.factor γ x = ΔK γ (fun i => x (Fin.rev i)))
    (hΔ : ∀ γ r, ΔK γ (fun i => D'.rep γ r (Fin.rev i)) =
      D.factor γ (kmswProduct fun i => D'.rep γ r (Fin.rev i))) :
    (∀ (ψ : Fin (m + 1) → SchwartzBruhat G) (h : T),
        D.Matches SO ⇑(convolutionProduct μ ψ) h →
        D'.Matches SO ⇑(SchwartzBruhat.piTensor ψ) h) ∧
      (∀ (S : T →ₗ[ℂ] ℂ) (f : SchwartzBruhat (Fin (m + 1) → G)) (z : ℂ),
        (f, z) ∈ Submodule.span ℂ {p : SchwartzBruhat (Fin (m + 1) → G) × ℂ |
          ∃ ψ : Fin (m + 1) → SchwartzBruhat G, p.1 = SchwartzBruhat.piTensor ψ ∧
            ∃ h, D.Matches SO ⇑(convolutionProduct μ ψ) h ∧ S h = p.2} →
        ∃ h, D'.Matches SO ⇑f h ∧ S h = z) ∧
      ((∀ φ : SchwartzBruhat G, ∃ h, D.Matches SO ⇑φ h) →
        ∀ f : SchwartzBruhat (Fin (m + 1) → G), ∃ h, D'.Matches SO ⇑f h) := by
  have hZ : ∀ γ r, IsCentralizerNormalized θ (List.ofFn (D'.rep γ r)).prod μ
      (D.centralizerMeasure (List.ofFn (D'.rep γ r)).prod)
      (D.quotientMeasure (List.ofFn (D'.rep γ r)).prod) := by
    intro γ r
    rw [hrep γ r]
    exact hD γ (e γ r)
  have hO : ∀ γ r,
      IsClosedEmbedding (twistedOrbitFunction θ (List.ofFn (D'.rep γ r)).prod id) := by
    intro γ r
    rw [hrep γ r]
    exact hOrbit γ (e γ r)
  have hint : ∀ (f : SchwartzBruhat (Fin (m + 1) → G)) γ r,
      Integrable (twistedOrbitFunction (cycleShift θ m) (D'.rep γ r) ⇑f)
        (D'.quotientMeasure (D'.rep γ r)) := by
    intro f γ r
    obtain ⟨_, _, hν⟩ := hD' γ r
    let := hν.regular
    have hEmb := isClosedEmbedding_twistedOrbitFunction_cyclicProduct
      (ContinuousMulEquiv.refl (Fin (m + 1) → G)) (cycleShift θ m) θ
      (cycleShift_castSucc θ m) (cycleShift_last θ m) (D'.rep γ r) (hO γ r)
    exact integrable_twistedOrbitFunction_of_isClosedEmbedding (cycleShift θ m) (D'.rep γ r)
      hEmb _ ⇑f f.continuous f.hasCompactSupport
  have hpure : ∀ (ψ : Fin (m + 1) → SchwartzBruhat G) (h : T),
      D.Matches SO ⇑(convolutionProduct μ ψ) h →
        D'.Matches SO ⇑(SchwartzBruhat.piTensor ψ) h := by
    intro ψ h hM γ
    rw [hM γ]
    symm
    refine Fintype.sum_equiv (e γ) _ _ fun r => ?_
    rw [orbitalIntegral_piTensor θ hθ m (D'.rep γ r) (hD' γ r) (hZ γ r) (hcent γ r) (hO γ r) ψ,
      hfac, hΔ, kmswProduct_rev, hrep γ r]
  have hadd : ∀ {f₁ f₂ : SchwartzBruhat (Fin (m + 1) → G)} {h₁ h₂ : T},
      D'.Matches SO ⇑f₁ h₁ → D'.Matches SO ⇑f₂ h₂ → D'.Matches SO ⇑(f₁ + f₂) (h₁ + h₂) :=
    fun H₁ H₂ => TwistedTransferDatum.matches_add D' SO (hint _) (hint _) H₁ H₂
  have hsmul : ∀ (c : ℂ) {f : SchwartzBruhat (Fin (m + 1) → G)} {h : T},
      D'.Matches SO ⇑f h → D'.Matches SO ⇑(c • f) (c • h) :=
    fun c _ _ H => TwistedTransferDatum.matches_smul D' SO c H
  refine ⟨hpure, ?_, ?_⟩
  · intro S f z hfz
    suffices hall : ∀ p ∈ Submodule.span ℂ {p : SchwartzBruhat (Fin (m + 1) → G) × ℂ |
        ∃ ψ : Fin (m + 1) → SchwartzBruhat G, p.1 = SchwartzBruhat.piTensor ψ ∧
          ∃ h, D.Matches SO ⇑(convolutionProduct μ ψ) h ∧ S h = p.2},
        ∃ h, D'.Matches SO ⇑p.1 h ∧ S h = p.2 from hall _ hfz
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨ψ, hp1, h, hM, hS⟩ := hp
      refine ⟨h, ?_, hS⟩
      rw [hp1]
      exact hpure ψ h hM
    | zero => exact ⟨0, TwistedTransferDatum.matches_zero D' SO, map_zero S⟩
    | add p q _ _ hp hq =>
      obtain ⟨h₁, H₁, hS₁⟩ := hp
      obtain ⟨h₂, H₂, hS₂⟩ := hq
      exact ⟨h₁ + h₂, hadd H₁ H₂, by rw [map_add, hS₁, hS₂]; rfl⟩
    | smul c p _ hp =>
      obtain ⟨h, H, hS⟩ := hp
      exact ⟨c • h, hsmul c H, by rw [map_smul, hS]; rfl⟩
  · intro hex f
    have hf : f ∈ Submodule.span ℂ
        (Set.range (SchwartzBruhat.piTensor (X := fun _ : Fin (m + 1) => G))) := by
      rw [SchwartzBruhat.span_piTensor]
      trivial
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨ψ, rfl⟩ := hg
      obtain ⟨h, hM⟩ := hex (convolutionProduct μ ψ)
      exact ⟨h, hpure ψ h hM⟩
    | zero => exact ⟨0, TwistedTransferDatum.matches_zero D' SO⟩
    | add g₁ g₂ _ _ h₁ h₂ =>
      obtain ⟨k₁, H₁⟩ := h₁
      obtain ⟨k₂, H₂⟩ := h₂
      exact ⟨k₁ + k₂, hadd H₁ H₂⟩
    | smul c g _ hg =>
      obtain ⟨k, H⟩ := hg
      exact ⟨c • k, hsmul c H⟩

/-- A single matching test realizes the prescribed stable evaluation in `CycleMatch`. -/
theorem cycleMatch_realization [TotallyDisconnectedSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (θ : G →* G) (hθ : Continuous θ) (m : ℕ) {I : Type v} {T : Type t} [AddCommGroup T]
    [Module ℂ T] (SO : I → T →ₗ[ℂ] ℂ)
    (D : TwistedTransferDatum.{u, v, w} G θ I)
    (D' : TwistedTransferDatum.{u, v, w} (Fin (m + 1) → G) (cycleShift θ m) I)
    (e : ∀ γ, D'.Rep γ ≃ D.Rep γ) (ΔK : I → (Fin (m + 1) → G) → ℂ)
    (hD : D.IsNormalized μ)
    (hOrbit : ∀ γ r, IsClosedEmbedding (twistedOrbitFunction θ (D.rep γ r) id))
    (hD' : D'.IsNormalized (Measure.pi fun _ : Fin (m + 1) => μ))
    (hrep : ∀ γ r, (List.ofFn (D'.rep γ r)).prod = D.rep γ (e γ r))
    (hcent : ∀ γ r, MeasurePreserving (cycleCentralizerEquiv θ m (D'.rep γ r))
      (D'.centralizerMeasure (D'.rep γ r)) (D.centralizerMeasure (List.ofFn (D'.rep γ r)).prod))
    (hfac : ∀ γ x, D'.factor γ x = ΔK γ (fun i => x (Fin.rev i)))
    (hΔ : ∀ γ r, ΔK γ (fun i => D'.rep γ r (Fin.rev i)) =
      D.factor γ (kmswProduct fun i => D'.rep γ r (Fin.rev i)))
    (S : T →ₗ[ℂ] ℂ) (f : SchwartzBruhat (Fin (m + 1) → G)) (z : ℂ)
    (hf : CycleMatch μ m (fun φ y => ∃ h, D.Matches SO ⇑φ h ∧ S h = y) f z) :
    ∃ h, D'.Matches SO ⇑f h ∧ S h = z :=
  (analyticDescent μ θ hθ m SO D D' e ΔK hD hOrbit hD' hrep hcent hfac hΔ).2.1 S f z hf

end Descent

end CycleDescent

open CycleDescent in
/-- **Simple descent for twisted cyclic products** (`CycleDescentStatement`). -/
theorem cycleDescent : CycleDescentStatement.{u, v, w, t, u'} := by
  refine ⟨?_, ?_⟩
  · intro G _ θ m
    refine ⟨kmswShift_rev θ m, kmswProduct_rev, kmswProduct_twistedConj θ m,
      ofFn_prod_twistedConj θ m, ofFn_prod_snoc_one, twistedConjugate_snoc θ m,
      twistedConjugate_iff θ m, ?_, ?_⟩
    · intro Gbar _ ι θbar _ δ δ'
      rw [twistedConjugate_iff θbar m, ofFn_prod_map ι δ, ofFn_prod_map ι δ']
    · intro I R R' N rep rep' e hrep hN
      exact classSystem θ m N rep rep' e hrep hN
  · intro G _ _ _ _ _ _ _ _ μ _ θ hθ m
    refine ⟨fun δ μZ _ _ => centralizerMeasure_map θ m δ μZ, ?_⟩
    intro I T _ _ SO D D' e ΔK hD hOrbit hD' hrep hcent hfac hΔ
    exact analyticDescent μ θ hθ m SO D D' e ΔK hD hOrbit hD' hrep hcent hfac hΔ

end Langlands.Endoscopy.Tempered
