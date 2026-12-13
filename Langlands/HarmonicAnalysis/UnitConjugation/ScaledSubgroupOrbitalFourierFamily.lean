import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupFourierBoundReduction
import Langlands.HarmonicAnalysis.UnitConjugation.ScaledOrbitalFourierFamily

/-! # Uniform expansions for normalized dilates of subgroup orbitals -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function MeasureTheory QuotientIntegration Set
open FourierRegularityReduction

universe u v w

private theorem exists_uniform_dual_expansion {V : Type v} [AddCommGroup V] [Module ℂ V]
    {I : Type w} (T : I → Module.Dual ℂ V)
    [FiniteDimensional ℂ (Submodule.span ℂ (range T))]
    (hT : ∀ f : V, ∃ M : ℝ, ∀ i, ‖T i f‖ ≤ M) :
    ∃ (n : ℕ) (j : Fin n → I) (a : I → Fin n → ℂ) (M : ℝ),
      0 ≤ M ∧ (∀ i k, ‖a i k‖ ≤ M) ∧
      ∀ i f, T i f = ∑ k, a i k * T (j k) f := by
  classical
  obtain ⟨L, hL, hS, hIndep⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (range T)
  choose j hj using hL
  let W := Submodule.span ℂ (range L)
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (finite_range L)
  let b := Module.Basis.span hIndep
  have hEval : Surjective W.subtype.flip := LinearMap.flip_surjective_iff₁.mpr W.injective_subtype
  choose f hf using fun k => hEval (b.coord k)
  choose C hC using fun k => hT (f k)
  let t (i : I) : W := ⟨T i, by
    change T i ∈ Submodule.span ℂ (range L)
    rw [hS]
    exact Submodule.subset_span (mem_range_self i)⟩
  refine ⟨_, j, fun i k => T i (f k), ∑ k, |C k|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun i k => (hC k i).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun k _ => abs_nonneg (C k)) (Finset.mem_univ k))), ?_⟩
  intro i g
  have hCoeff (k : _) : b.repr (t i) k = T i (f k) :=
    (DFunLike.congr_fun (hf k) (t i)).symm
  let eval := Module.Dual.eval ℂ V g ∘ₗ W.subtype
  calc
    T i g = eval (t i) := rfl
    _ = eval (∑ k, b.repr (t i) k • b k) := congrArg eval (b.sum_repr (t i)).symm
    _ = ∑ k, T i (f k) * T (j k) g := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul, hCoeff, smul_eq_mul]
      change T i (f k) * (b k).val g = T i (f k) * T (j k) g
      rw [show (b k).val = L k from Module.Basis.coe_span_apply hIndep k, ← hj k]

/-- A pointwise bounded family with common compact support up to conjugacy
and common subgroup invariance has uniformly bounded Fourier coordinates on compact sets. -/
def SubgroupUniformCompactFourierExpansion : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (A : Type v) [Ring A] [Algebra F A]
    [FiniteDimensional F A] [IsSemisimpleRing A] [TopologicalSpace A] [IsModuleTopology F A]
    [MeasurableSpace A] [BorelSpace A]
    (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A)
    (hs : B.IsSymm) (hn : B.Nondegenerate) (μ : AdditiveHaarMeasure A)
    (Γ : Subgroup Aˣ), IsOpen (Γ : Set Aˣ) → Γ.FiniteIndex → commutator Aˣ ≤ Γ →
    ∀ (ω K : Set A), IsCompact ω → IsCompact K →
    ∀ {I : Type w} (T : I → Distribution A),
      (letI := IsModuleTopology.isTopologicalRing F A; ∀ i, T i ∈ subgroupInvariantSupportedIn Γ ω) →
      (∀ f : SchwartzBruhat A, ∃ M : ℝ, ∀ i, ‖T i f‖ ≤ M) →
      ∃ (n : ℕ) (j : Fin n → I) (a : I → Fin n → ℂ) (M : ℝ),
        0 ≤ M ∧ (∀ i k, ‖a i k‖ ≤ M) ∧
        ∀ i (f : SchwartzBruhat A), support (f : A → ℂ) ⊆ K →
          distributionFourier ψ hs hn μ (T i) f =
            ∑ k, a i k * distributionFourier ψ hs hn μ (T (j k)) f

theorem exists_uniform_subgroup_fourier_expansion : SubgroupUniformCompactFourierExpansion.{u, v, w} := by
  intro F _ _ _ _ _ A _ _ _ _ _ _ _ _ ψ B hs hn μ Γ hΓ hfin hcomm ω K hω hK I T hSupp hT
  let := IsModuleTopology.isTopologicalRing F A
  let e := isSelfDualBicharacter_pairingCharacter ψ hs hn
  let L := e.annihilator K
  let R := restrictToLatticeTests L
  let W := (subgroupInvariantSupportedIn Γ ω).map R
  have : FiniteDimensional ℂ W := subgroupCompactHoweFiniteness F A Γ hΓ hfin hcomm ω hω L (e.isOpen_annihilator hK)
  let S := Submodule.span ℂ (range fun i => R (T i))
  have hSW : S ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_map_of_mem (hSupp i)
  have : FiniteDimensional ℂ S := Submodule.finiteDimensional_of_le hSW
  obtain ⟨n, j, a, M, hM, ha, hEq⟩ := exists_uniform_dual_expansion
    (V := ↥(latticeInvariantTests L)) (fun i => R (T i)) (fun f => hT f.val)
  refine ⟨n, j, a, M, hM, ha, fun i f hf => ?_⟩
  let g := pairingFourierSB ψ hs hn μ f
  have hg : g ∈ latticeInvariantTests L := by
    intro t ht x
    change (∫ y, pairingCharacter ψ B (x + t) y * f y ∂μ.measure) =
      ∫ y, pairingCharacter ψ B x y * f y ∂μ.measure
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : f y = 0
    · simp [hy]
    · have hty := (e.mem_annihilator.mp ht) y (hf hy)
      rw [e.map_add_left, e.symm t y, hty, mul_one]
  exact hEq i ⟨g, hg⟩

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A]

private theorem cellCentralizer_dilate (s : Fˣ) (x : A) :
    conjugationCentralizer ((s : F) • x) = conjugationCentralizer x := by
  ext g
  simp only [mem_conjugationCentralizer_iff, mul_smul_comm, smul_mul_assoc]
  exact (smul_right_injective A (Units.ne_zero s)).eq_iff

private theorem cellCartanPoint_dilate (x : A)
    (hC : ∀ a b : Subalgebra.centralizer F ({x} : Set A), a * b = b * a)
    (s : Fˣ) (q : LeftQuotient (conjugationCentralizer x)) :
    cartanOrbitalPoint F x hC
      (q, (s : F) • ⟨x, (IdempotentCentralizer.mem_centralizer_singleton_iff F).2 rfl⟩) =
      (s : F) • cartanOrbitalPoint F x hC
        (q, ⟨x, (IdempotentCentralizer.mem_centralizer_singleton_iff F).2 rfl⟩) := by
  induction q using Quotient.inductionOn with
  | h g =>
    change cartanOrbitalPoint F x hC (leftQuotientMap _ g, _) =
      (s : F) • cartanOrbitalPoint F x hC (leftQuotientMap _ g, _)
    simp only [cartanOrbitalPoint_mk, Subalgebra.coe_smul, mul_smul_comm, smul_mul_assoc]

variable [TopologicalSpace A]

private def cellQuotientCongr {H J : Subgroup Aˣ} (e : H = J) :
    LeftQuotient H ≃ₜ LeftQuotient J := by
  subst J
  exact Homeomorph.refl _

private theorem cellQuotientCongr_mk {H J : Subgroup Aˣ} (e : H = J) (g : Aˣ) :
    cellQuotientCongr e (leftQuotientMap H g) = leftQuotientMap J g := by
  subst J
  rfl

variable [FiniteDimensional F A] [IsTopologicalRing A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
  [ContinuousConstSMul F A] (x : A)
  [MeasurableSpace (LeftQuotient (conjugationCentralizer x))]
  [BorelSpace (LeftQuotient (conjugationCentralizer x))]
  (ν : Measure (LeftQuotient (conjugationCentralizer x)))
  (hconv : OrbitalIntegralConverges x ν)

/-- Dilation takes a regular subgroup orbital to one at the dilated representative. -/
theorem dilateDistribution_mem_regularSubgroupOrbitals
    (Γ : Subgroup Aˣ) [Γ.Normal] (hΓ : IsOpen (Γ : Set Aˣ)) (hx : x ∈ regularSet F A) (s : Fˣ)
    (μG : Measure Aˣ) [μG.IsHaarMeasure] (μH : Measure (conjugationCentralizer x))
    [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (hν : IsCompatible (conjugationCentralizer x) μG μH ν) :
    dilateDistribution s (subgroupOrbitalDistribution x Γ ν hconv) ∈
      regularSubgroupOrbitals F Γ ({(s : F) • x} : Set A) := by
  let y := (s : F) • x
  let H := conjugationCentralizer x
  let J := conjugationCentralizer y
  have hHJ : H = J := (cellCentralizer_dilate s x).symm
  let e := ContinuousMulEquiv.refl Aˣ
  let eH := subgroupContinuousMulEquiv e H J fun g => by
    change g ∈ J ↔ g ∈ H
    rw [hHJ]
  let eQ := cellQuotientCongr hHJ
  let : MeasurableSpace (LeftQuotient J) := borel _
  let : BorelSpace (LeftQuotient J) := ⟨rfl⟩
  let μJ := μH.map eH
  let νJ := ν.map eQ
  have : μJ.IsHaarMeasure := eH.isHaarMeasure_map μH
  have : μJ.IsMulRightInvariant := isMulRightInvariant_map eH μH
  have hνJ : IsCompatible J μG μJ νJ := by
    have h := isCompatible_map_equiv e H J eH (fun _ => rfl) eQ
      (cellQuotientCongr_mk hHJ) μG μH ν hν
    rw [show (e : Aˣ → Aˣ) = id from rfl, Measure.map_id] at h
    exact h
  have hIntegrand (f : SchwartzBruhat A) (q : LeftQuotient H) :
      orbitalIntegrand y f (eQ q) = orbitalIntegrand x (scalarDilation s⁻¹ f) q := by
    induction q using Quotient.inductionOn with
    | h g =>
      change orbitalIntegrand y f (eQ (leftQuotientMap H g)) = _
      rw [show eQ (leftQuotientMap H g) = leftQuotientMap J g from cellQuotientCongr_mk hHJ g]
      change orbitalIntegrand y f (Quotient.mk _ g) =
        orbitalIntegrand x (scalarDilation s⁻¹ f) (Quotient.mk _ g)
      simp only [orbitalIntegrand_mk, scalarDilation_apply, inv_inv, Units.smul_def, y,
        mul_smul_comm, smul_mul_assoc]
  have hyConv : OrbitalIntegralConverges y νJ := by
    intro f
    apply (integrable_map_equiv eQ.toMeasurableEquiv _).2
    change Integrable (fun q => orbitalIntegrand y f (eQ q)) ν
    simp_rw [hIntegrand]
    exact hconv (scalarDilation s⁻¹ f)
  refine ⟨y, (smul_mem_regularSet_iff (Units.ne_zero s) x).2 hx, rfl,
    inferInstance, inferInstance, μG, inferInstance, μJ, inferInstance, inferInstance,
    νJ, hνJ, hyConv, ?_⟩
  ext f
  have hpre : eQ ⁻¹' subgroupOrbitCell J Γ = subgroupOrbitCell H Γ := by
    change cellQuotientCongr hHJ ⁻¹' subgroupOrbitCell J Γ = subgroupOrbitCell H Γ
    exact (show ∀ {H J : Subgroup Aˣ} (e : H = J),
      cellQuotientCongr e ⁻¹' subgroupOrbitCell J Γ = subgroupOrbitCell H Γ from by
        intro H J e
        subst J
        rfl) hHJ
  rw [dilateDistribution_apply, subgroupOrbitalDistribution_apply, subgroupOrbitalDistribution_apply]
  symm
  rw [show νJ = ν.map eQ.toMeasurableEquiv from rfl, Measure.restrict_map
    eQ.toMeasurableEquiv.measurable (isClopen_subgroupOrbitCell J Γ hΓ).isOpen.measurableSet,
    show eQ.toMeasurableEquiv ⁻¹' subgroupOrbitCell J Γ = _ from hpre, integral_map_equiv]
  exact integral_congr_ae (Filter.Eventually.of_forall (hIntegrand f))

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [IsSemisimpleRing A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A]

local notation "w" => adjointEtaWeight F

/-- The orbital distribution through `s • x`, multiplied by its discriminant weight,
on the quotient Haar normalization transported from `x`. -/
def normalizedDilatedSubgroupOrbital (Γ : Subgroup Aˣ) (s : Fˣ) : Distribution A :=
  w ((s : F) • x) • dilateDistribution s (subgroupOrbitalDistribution x Γ ν hconv)

/-- Normalized regular orbital Fourier distributions along a compact scalar family
have uniformly bounded coefficients on any fixed compact test region. -/
def ScaledSubgroupOrbitalFourierExpansion
    {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A] [TopologicalSpace A]
    [FiniteDimensional F A] [IsTopologicalRing A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
    [ContinuousConstSMul F A] (x : A) [MeasurableSpace (LeftQuotient (conjugationCentralizer x))]
    [BorelSpace (LeftQuotient (conjugationCentralizer x))]
    (ν : Measure (LeftQuotient (conjugationCentralizer x))) (hconv : OrbitalIntegralConverges x ν)
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    [IsSemisimpleRing A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A] (μG : Measure Aˣ)
    (μH : Measure (conjugationCentralizer x)) [μH.IsMulRightInvariant]
    (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hs : B.IsSymm)
    (hn : B.Nondegenerate) (μ : AdditiveHaarMeasure A) (Γ : Subgroup Aˣ) (S : Set F) (K : Set A) : Prop :=
  IsOpen (Γ : Set Aˣ) → Γ.FiniteIndex → commutator Aˣ ≤ Γ →
  x ∈ regularSet F A → μG.IsHaarMeasure → μH.IsHaarMeasure →
  IsCompatible (conjugationCentralizer x) μG μH ν →
  IsCompact S → IsCompact K →
  ∃ (n : ℕ) (j : Fin n → {s : Fˣ // (s : F) ∈ S})
    (a : {s : Fˣ // (s : F) ∈ S} → Fin n → ℂ) (M : ℝ),
    0 ≤ M ∧ (∀ s k, ‖a s k‖ ≤ M) ∧
      ∀ s (f : SchwartzBruhat A), support (f : A → ℂ) ⊆ K →
        distributionFourier ψ hs hn μ (normalizedDilatedSubgroupOrbital x ν hconv Γ s.val) f =
          ∑ k, a s k * distributionFourier ψ hs hn μ
            (normalizedDilatedSubgroupOrbital x ν hconv Γ (j k).val) f

theorem exists_scaled_subgroup_orbital_fourier_expansion
    (μG : Measure Aˣ)
    (μH : Measure (conjugationCentralizer x)) [μH.IsMulRightInvariant]
    (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A)
    (hs : B.IsSymm) (hn : B.Nondegenerate) (μ : AdditiveHaarMeasure A)
    (Γ : Subgroup Aˣ) (S : Set F) (K : Set A) :
    ScaledSubgroupOrbitalFourierExpansion x ν hconv μG μH ψ B hs hn μ Γ S K := by
  intro hΓ hfin hcomm hx _ _ hν hS hK
  let : Γ.Normal := Subgroup.Normal.of_commutator_le _ hcomm
  let I := {s : Fˣ // (s : F) ∈ S}
  let T (s : I) := normalizedDilatedSubgroupOrbital x ν hconv Γ s.val
  let Ω := (fun t : F => t • x) '' S
  have hΩ : IsCompact Ω :=
    hS.image (IsModuleTopology.continuous_of_linearMap (LinearMap.toSpanSingleton F A x))
  apply exists_uniform_subgroup_fourier_expansion F A ψ B hs hn μ Γ hΓ hfin hcomm Ω K hΩ hK T
  · intro s
    obtain ⟨y, hy, hyS, _, _, μG', _, μH', _, _, ν', hν', hconv', he⟩ :=
      dilateDistribution_mem_regularSubgroupOrbitals x ν hconv Γ hΓ hx s.val μG μH hν
    rw [Set.mem_singleton_iff] at hyS
    have hD := subgroupOrbitalDistribution_mem_subgroupInvariantSupportedIn_of_isCompatible y Γ hΓ μG' μH' ν' hν' hconv'
    have hSub : ({y} : Set A) ⊆ Ω := by
      rw [singleton_subset_iff, hyS]
      exact ⟨s.val, s.property, rfl⟩
    have hDΩ : subgroupOrbitalDistribution y Γ ν' hconv' ∈ subgroupInvariantSupportedIn Γ Ω :=
      ⟨hD.1, fun f hf => hD.2 f (fun z hz => hf z (closure_mono (conjugationSaturation_mono hSub) hz))⟩
    change w ((s.val : F) • x) • dilateDistribution s.val (subgroupOrbitalDistribution x Γ ν hconv) ∈ _
    rw [he]
    exact Submodule.smul_mem _ _ hDΩ
  · intro f
    let g : SchwartzBruhat A :=
      ⟨fun z => (‖f z‖ : ℂ), f.locallyConstant.comp (fun z : ℂ => (‖z‖ : ℂ)),
        f.hasCompactSupport.comp_left (g := fun z : ℂ => (‖z‖ : ℂ)) (by simp)⟩
    let C := Subalgebra.centralizer F ({x} : Set A)
    let xC : C := ⟨x, (IdempotentCentralizer.mem_centralizer_singleton_iff F).2 rfl⟩
    have hC : ∀ a b : C, a * b = b * a := (regularCentralizerStructure F A x hx).2.2.1
    obtain ⟨c, _, hc⟩ := normalizedCartanOrbitalBound F A x hx hC μG μH ν hν g
    refine ⟨c, fun s => ?_⟩
    let y : C := (s.val : F) • xC
    have hy : (y : A) ∈ regularSet F A := (smul_mem_regularSet_iff (Units.ne_zero s.val) x).2 hx
    have hEq (q : LeftQuotient (conjugationCentralizer x)) :
        orbitalIntegrand x (scalarDilation s.val⁻¹ f) q = f (cartanOrbitalPoint F x hC (q, y)) := by
      rw [show cartanOrbitalPoint F x hC (q, y) = (s.val : F) •
        cartanOrbitalPoint F x hC (q, xC) from cellCartanPoint_dilate x hC s.val q]
      induction q using Quotient.inductionOn with
      | h g =>
        change orbitalIntegrand x (scalarDilation s.val⁻¹ f) (Quotient.mk _ g) =
          f ((s.val : F) • cartanOrbitalPoint F x hC (leftQuotientMap _ g, xC))
        simp only [orbitalIntegrand_mk, cartanOrbitalPoint_mk, xC, scalarDilation_apply,
          inv_inv, Units.smul_def]
    change ‖normalizedDilatedSubgroupOrbital x ν hconv Γ s.val f‖ ≤ c
    rw [normalizedDilatedSubgroupOrbital, LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg
      (adjointEtaWeight_nonneg F _), dilateDistribution_apply, subgroupOrbitalDistribution_apply]
    have hb := hc y hy
    have heq : (fun q => g (cartanOrbitalPoint F x hC (q, y))) =
        fun q => (‖orbitalIntegrand x (scalarDilation s.val⁻¹ f) q‖ : ℂ) := by
      funext q
      rw [hEq]
    rw [heq, integral_complex_ofReal, Complex.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))] at hb
    apply le_trans _ hb
    apply mul_le_mul_of_nonneg_left _ (adjointEtaWeight_nonneg F _)
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono_measure Measure.restrict_le_self (.of_forall fun _ => norm_nonneg _)
        (hconv _).norm)

end Langlands.HarmonicAnalysis.UnitConjugation
