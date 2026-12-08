import Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleTameRange

/-! # Rows of a simple intertwiner on tame classes, general character -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open MeasureTheory MeasureTheory.Measure
open HarmonicAnalysis (UnitaryAdditiveCharacter)
open scoped ValuativeRel
open GeneralLinear (permutationInversionCount)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The uniformizer `ϖ` as a unit. -/
local notation "ϖ₀" => Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F)

/-- Every lattice `𝔭^k` has nonzero volume for an additive Haar measure. -/
theorem measureReal_lattice_ne_zero (μF : @Measure F (borel F))
    (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure) (k : ℤ) :
    letI : MeasurableSpace F := borel F
    (μF.real (FML.lattice F k : Set F) : ℂ) ≠ 0 := by
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have : μF.IsAddHaarMeasure := hμF
  have hpos : 0 < μF (FML.lattice F k : Set F) :=
    (isOpen_lattice k).measure_pos μF ⟨0, (FML.lattice F k).zero_mem⟩
  have hfin : μF (FML.lattice F k : Set F) < ⊤ := (isCompact_lattice k).measure_lt_top
  have h : 0 < μF.real (FML.lattice F k : Set F) := ENNReal.toReal_pos hpos.ne' hfin.ne
  exact_mod_cast h.ne'

/-- The inversion count is subadditive (`card_reversedPairs_mul_add`). -/
theorem permutationInversionCount_mul_le {m : ℕ} (x y : Equiv.Perm (Fin m)) :
    permutationInversionCount m (x * y) ≤ permutationInversionCount m x +
      permutationInversionCount m y := by
  have h := GeneralLinear.card_reversedPairs_mul_add x y
  rw [GeneralLinear.card_reversedPairs, GeneralLinear.card_reversedPairs,
    GeneralLinear.card_reversedPairs] at h
  omega

variable {r n : ℕ} [NeZero n] {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "T̃" => leviPreimage (BlockShape.singletons (r + 1)) σ

variable (hn : (n : F) ≠ 0) (P : KPPrincipalSeriesCharacter σ D ε) (i : Fin r) {g : σ.Extension}
  (hg : projection σ g = permutation (r + 1) F (simpleSwap i))
  (hζ : (primitiveRoots n F).Nonempty) {H : Fˣ →* Fˣ →* rootsOfUnity n F}
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (ψ : UnitaryAdditiveCharacter F)

set_option maxHeartbeats 4000000 in
include hH in
/-- **The row of a torus evaluation, general case.** Under the hypotheses of
`kpWhittakerTranspose_simple_torusEvaluation_eq_of_hilbert` (with `π = ϖ`), there are scalars
`A ≠ 0` and `B` with `I♯(ev_b) = A ev_{y γ_ϖ} + B ev_{y γ_{ϖ^{-j₀}}}`, where `y = g⁻¹ b g`. Here
`A = vol(𝔭²) g(χ_ϖ⁻¹, ψ_𝓀) q`. -/
theorem exists_kpWhittakerTranspose_simple_torusEvaluation_eq [Fintype 𝓀[F]]
    (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (hnull : μF {0} = 0)
    (I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg))
    (hI : HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μF) I) (b : T̃)
    [FiniteDimensional ℂ P.torusRepresentation.obj.obj]
    (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hχ1 : ∀ y : Fˣ, LocalField.residueNormalizedAbsoluteValue F (y : F) = 1 →
      (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc y : ℂ) = 1)
    (hχπ : ‖(kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc ϖ₀⁻¹ :
      ℂ)‖ < 1)
    (hJ : KPSimpleUnitsCompatible P i hg)
    (hψ0 : ∀ z ∈ FML.lattice F 0, ψ.complex z = 1) {y : F}
    (hy : ((-1 : ℤ) : WithTop ℤ) ≤ FML.ord F y) (hψy : ψ.complex y ≠ 1) {e : ℤ}
    (he : FML.ord F ((torusUnits σ (torusPermutationConj σ hg b) i.castSucc *
      (torusUnits σ (torusPermutationConj σ hg b) i.succ)⁻¹ : Fˣ) : F) = e) :
    letI := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
    letI : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : T2Space σ.Extension := D.t2Space
    ∀ [MeasurableSpace (kpWhittakerSubgroup σ D hn)] [BorelSpace (kpWhittakerSubgroup σ D hn)]
      (μ : Measure (kpWhittakerSubgroup σ D hn)) [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
      [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure],
      ∃ A B : ℂ, A ≠ 0 ∧ ∀ v : P.torusRepresentation.obj.obj,
        kpWhittakerTranspose hn ψ I μ ((P.weylTwist hg).torusEvaluation b) v =
          A * P.torusEvaluation (torusPermutationConj σ hg b * kpSimpleGaussTorus hn i hg ϖ₀) v +
          B * P.torusEvaluation (torusPermutationConj σ hg b *
            kpSimpleGaussTorus hn i hg (ϖ₀ ^ (-((kpSurvivingShellIndex n e : ℕ) : ℤ)))) v := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  intro _ _ μ _ _ _ _
  have hπ : FML.ord F ((ϖ₀ : Fˣ) : F) = 1 := LocalField.ord_uniformizer F
  have hG := gaussSum_residueAddChar_ne_zero ψ.complex hψ0 hy hψy
    (kpSimpleResidueCharacter ε hn i hg hn1 H hA b ϖ₀)⁻¹
  have hq0 : (LocalField.residueCardinality F : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (LocalField.residueCardinality F : ℝ) := by
      exact_mod_cast lt_trans zero_lt_one (LocalField.residueCardinality_gt_one F)
    exact_mod_cast this.ne'
  refine ⟨(μF.real (FML.lattice F 2 : Set F) : ℂ) *
      gaussSum (kpSimpleResidueCharacter ε hn i hg hn1 H hA b ϖ₀)⁻¹ (residueAddChar ψ.complex hψ0) *
      (LocalField.residueCardinality F : ℂ) ^ (1 : ℤ),
    (1 - (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc ϖ₀⁻¹ : ℂ))⁻¹ *
      ((μF.real (FML.lattice F (-((kpSurvivingShellIndex n e : ℕ) : ℤ) + 1) : Set F) : ℂ) *
        (((Fintype.card 𝓀[F] - 1 : ℕ) : ℂ) *
          (LocalField.residueCardinality F : ℂ) ^ (-((kpSurvivingShellIndex n e : ℕ) : ℤ)))),
    mul_ne_zero (mul_ne_zero (measureReal_lattice_ne_zero μF hμF 2) hG) (zpow_ne_zero _ hq0),
    fun v => ?_⟩
  have h0 := kpWhittakerTranspose_simple_torusEvaluation_eq_of_hilbert hn P i hg hζ hH ψ μF hμF
    hnull I hI b c hA hσ hn1 hχ1 hπ hχπ hJ hψ0 hy hψy he μ v
  have hΦ1 := kpSimpleShellFunction_uniformizer_zpow hn P i hg b v 1
  have hΦ2 := kpSimpleShellFunction_uniformizer_zpow hn P i hg b v
    (-((kpSurvivingShellIndex n e : ℕ) : ℤ))
  simp only [zpow_one] at hΦ1
  rw [h0, hΦ1, hΦ2, Complex.real_smul, Complex.real_smul, zpow_one]
  ring

set_option maxHeartbeats 4000000 in
include hH in
/-- **Support of a row, general case.** `I♯(ev_b)` vanishes on the delta vector of every element
whose class is neither the class of `b` nor its image under `s_i`. -/
theorem kpWhittakerTranspose_simple_torusDelta_eq_zero_of_kpTameClass [Fintype 𝓀[F]]
    (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (hnull : μF {0} = 0)
    (I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg))
    (hI : HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μF) I)
    [FiniteDimensional ℂ P.torusRepresentation.obj.obj]
    (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hχ1 : ∀ y : Fˣ, LocalField.residueNormalizedAbsoluteValue F (y : F) = 1 →
      (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc y : ℂ) = 1)
    (hχπ : ‖(kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc ϖ₀⁻¹ :
      ℂ)‖ < 1)
    (hJ : KPSimpleUnitsCompatible P i hg)
    (hψ0 : ∀ z ∈ FML.lattice F 0, ψ.complex z = 1) {y : F}
    (hy : ((-1 : ℤ) : WithTop ℤ) ≤ FML.ord F y) (hψy : ψ.complex y ≠ 1)
    (hT : P.subgroup = kpTameInducingSubgroup σ c) (b x : T̃)
    (h1 : kpTameClass σ c x ≠ kpTameClass σ c b)
    (h2 : kpTameClass σ c x ≠ simpleSwap i • kpTameClass σ c b) :
    letI := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
    letI : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : T2Space σ.Extension := D.t2Space
    ∀ [MeasurableSpace (kpWhittakerSubgroup σ D hn)] [BorelSpace (kpWhittakerSubgroup σ D hn)]
      (μ : Measure (kpWhittakerSubgroup σ D hn)) [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
      [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure],
      kpWhittakerTranspose hn ψ I μ ((P.weylTwist hg).torusEvaluation b)
        (P.torusDelta hn x) = 0 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  intro _ _ μ _ _ _ _
  obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp ((FML.ord_ne_top_iff F).mpr
    ((torusUnits σ (torusPermutationConj σ hg b) i.castSucc *
      (torusUnits σ (torusPermutationConj σ hg b) i.succ)⁻¹ : Fˣ)).ne_zero)
  obtain ⟨A, B, -, hrow⟩ := exists_kpWhittakerTranspose_simple_torusEvaluation_eq hn P i hg hζ hH ψ
    μF hμF hnull I hI b c hA hσ hn1 hχ1 hχπ hJ hψ0 hy hψy he.symm μ
  have e1 := torusEvaluation_torusDelta_eq_zero_of_kpTameClass_ne hn P hT (x := x)
    (z := torusPermutationConj σ hg b * kpSimpleGaussTorus hn i hg ϖ₀)
    (by rw [kpTameClass_conj_mul_kpSimpleGaussTorus hn i hg c b]; exact h2)
  have e2 := torusEvaluation_torusDelta_eq_zero_of_kpTameClass_ne hn P hT (x := x)
    (z := torusPermutationConj σ hg b *
      kpSimpleGaussTorus hn i hg (ϖ₀ ^ (-((kpSurvivingShellIndex n e : ℕ) : ℤ))))
    (by rw [kpTameClass_conj_mul_kpSimpleGaussTorus_surviving hn i hg c b he.symm]; exact h1)
  have h := hrow (P.torusDelta hn x)
  simp only [e1, e2, mul_zero, add_zero] at h
  exact h

set_option maxHeartbeats 4000000 in
include hH in
/-- **The Gauss coefficient of a row, general case.** If `s_i` moves the class of `b`, then
`I♯(ev_b)` does not vanish on the delta vector of an element of the class `s_i[class b]`. -/
theorem kpWhittakerTranspose_simple_torusDelta_ne_zero_of_kpTameClass [Fintype 𝓀[F]]
    (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (hnull : μF {0} = 0)
    (I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg))
    (hI : HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μF) I)
    [FiniteDimensional ℂ P.torusRepresentation.obj.obj]
    (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hχ1 : ∀ y : Fˣ, LocalField.residueNormalizedAbsoluteValue F (y : F) = 1 →
      (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc y : ℂ) = 1)
    (hχπ : ‖(kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc ϖ₀⁻¹ :
      ℂ)‖ < 1)
    (hJ : KPSimpleUnitsCompatible P i hg)
    (hψ0 : ∀ z ∈ FML.lattice F 0, ψ.complex z = 1) {y : F}
    (hy : ((-1 : ℤ) : WithTop ℤ) ≤ FML.ord F y) (hψy : ψ.complex y ≠ 1)
    (hT : P.subgroup = kpTameInducingSubgroup σ c) (b x : T̃)
    (hfree : simpleSwap i • kpTameClass σ c b ≠ kpTameClass σ c b)
    (hx : kpTameClass σ c x = simpleSwap i • kpTameClass σ c b) :
    letI := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
    letI : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : T2Space σ.Extension := D.t2Space
    ∀ [MeasurableSpace (kpWhittakerSubgroup σ D hn)] [BorelSpace (kpWhittakerSubgroup σ D hn)]
      (μ : Measure (kpWhittakerSubgroup σ D hn)) [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
      [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure],
      kpWhittakerTranspose hn ψ I μ ((P.weylTwist hg).torusEvaluation b)
        (P.torusDelta hn x) ≠ 0 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  intro _ _ μ _ _ _ _
  obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp ((FML.ord_ne_top_iff F).mpr
    ((torusUnits σ (torusPermutationConj σ hg b) i.castSucc *
      (torusUnits σ (torusPermutationConj σ hg b) i.succ)⁻¹ : Fˣ)).ne_zero)
  obtain ⟨A, B, hA0, hrow⟩ := exists_kpWhittakerTranspose_simple_torusEvaluation_eq hn P i hg hζ hH
    ψ μF hμF hnull I hI b c hA hσ hn1 hχ1 hχπ hJ hψ0 hy hψy he.symm μ
  have e2 := torusEvaluation_torusDelta_eq_zero_of_kpTameClass_ne hn P hT (x := x)
    (z := torusPermutationConj σ hg b *
      kpSimpleGaussTorus hn i hg (ϖ₀ ^ (-((kpSurvivingShellIndex n e : ℕ) : ℤ))))
    (by rw [kpTameClass_conj_mul_kpSimpleGaussTorus_surviving hn i hg c b he.symm, hx]; exact hfree)
  have n1 := torusEvaluation_torusDelta_ne_zero_of_kpTameClass_eq hn P hT (x := x)
    (z := torusPermutationConj σ hg b * kpSimpleGaussTorus hn i hg ϖ₀)
    (by rw [kpTameClass_conj_mul_kpSimpleGaussTorus hn i hg c b, hx])
  have h := hrow (P.torusDelta hn x)
  simp only [e2, mul_zero, add_zero] at h
  rw [h]
  exact mul_ne_zero hA0 n1

section Support

omit [NeZero n] in
/-- A functional `ℓ` on the inducing space of `Q` is *supported at `m` along `v`* if its
coordinates `ℓ(δ_x)` vanish outside the classes `u[m]` with `ℓ(u) ≤ ℓ(v)`, and do not vanish on
the class `v⁻¹[m]`. -/
def KPTameSupportedAt (Q : KPPrincipalSeriesCharacter σ D ε) (c : ℤ)
    (ℓ : letI := D.topology; Module.Dual ℂ Q.torusRepresentation.obj.obj)
    (m : KPWhittakerLatticeQuotient (r + 1) n c) (v : Equiv.Perm (Fin (r + 1))) : Prop :=
  (∀ x : T̃, ℓ (Q.torusDelta hn x) ≠ 0 → ∃ u : Equiv.Perm (Fin (r + 1)),
      permutationInversionCount (r + 1) u ≤ permutationInversionCount (r + 1) v ∧
        kpTameClass σ c x = u • m) ∧
    ∀ x : T̃, kpTameClass σ c x = v⁻¹ • m → ℓ (Q.torusDelta hn x) ≠ 0

/-- A torus evaluation is supported at its own class along the identity. -/
theorem kpTameSupportedAt_torusEvaluationDual (Q : KPPrincipalSeriesCharacter σ D ε) (c : ℤ)
    (hT : Q.subgroup = kpTameInducingSubgroup σ c) (b : T̃) :
    KPTameSupportedAt hn Q c (Q.torusEvaluationDual b) (kpTameClass σ c b) 1 := by
  constructor
  · intro x hx
    refine ⟨1, le_rfl, ?_⟩
    rw [one_smul]
    by_contra h
    exact hx (torusEvaluation_torusDelta_eq_zero_of_kpTameClass_ne hn Q hT h)
  · intro x hx
    rw [inv_one, one_smul] at hx
    exact torusEvaluation_torusDelta_ne_zero_of_kpTameClass_eq hn Q hT hx

set_option maxHeartbeats 8000000 in
include hH in
/-- **One simple step.** Let `m` have trivial stabilizer and `ℓ(v s_i) = ℓ(v) + 1`. If `ℓ` is
supported at `m` along `v`, then `I♯ ℓ` is supported at `m` along `v s_i`. The new class
`(v s_i)⁻¹[m] = s_i[v⁻¹[m]]` is reached only from `v⁻¹[m]` through the Gauss term: a class
`u[m]` with `ℓ(u) ≤ ℓ(v)` cannot equal `(v s_i)⁻¹[m]`. -/
theorem KPTameSupportedAt.simpleStep [Fintype 𝓀[F]]
    (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (hnull : μF {0} = 0)
    (I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg))
    (hI : HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μF) I)
    [FiniteDimensional ℂ P.torusRepresentation.obj.obj]
    (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hχ1 : ∀ y : Fˣ, LocalField.residueNormalizedAbsoluteValue F (y : F) = 1 →
      (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc y : ℂ) = 1)
    (hχπ : ‖(kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc ϖ₀⁻¹ :
      ℂ)‖ < 1)
    (hJ : KPSimpleUnitsCompatible P i hg)
    (hψ0 : ∀ z ∈ FML.lattice F 0, ψ.complex z = 1) {y : F}
    (hy : ((-1 : ℤ) : WithTop ℤ) ≤ FML.ord F y) (hψy : ψ.complex y ≠ 1)
    (hT : P.subgroup = kpTameInducingSubgroup σ c)
    {m : KPWhittakerLatticeQuotient (r + 1) n c} (hm : ∀ w : Equiv.Perm (Fin (r + 1)), w • m = m → w = 1)
    {v : Equiv.Perm (Fin (r + 1))}
    (hlen : permutationInversionCount (r + 1) (v * simpleSwap i) =
      permutationInversionCount (r + 1) v + 1) :
    letI := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
    letI : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : T2Space σ.Extension := D.t2Space
    ∀ [MeasurableSpace (kpWhittakerSubgroup σ D hn)] [BorelSpace (kpWhittakerSubgroup σ D hn)]
      (μ : Measure (kpWhittakerSubgroup σ D hn)) [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
      [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
      (ℓ : Module.Dual ℂ (P.weylTwist hg).torusRepresentation.obj.obj),
      KPTameSupportedAt hn (P.weylTwist hg) c ℓ m v →
        KPTameSupportedAt hn P c (kpWhittakerTranspose hn ψ I μ ℓ) m (v * simpleSwap i) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  intro _ _ μ _ _ _ _ ℓ hℓ
  let Q := P.weylTwist hg
  let T := kpWhittakerTranspose hn ψ I μ
  have hTQ : Q.subgroup = kpTameInducingSubgroup σ c := by
    change P.subgroup.comap (torusPermutationConj σ hg).toMonoidHom = _
    rw [hT, kpTameInducingSubgroup_comap_torusPermutationConj]
  have : Q.subgroup.FiniteIndex := Q.subgroup_finiteIndex hn
  let : Fintype (T̃ ⧸ Q.subgroup) := Subgroup.fintypeQuotientOfFiniteIndex
  have hexp : ∀ x : T̃, T ℓ (P.torusDelta hn x) = ∑ q : T̃ ⧸ Q.subgroup,
      ℓ (Q.torusDelta hn q.out) * T (Q.torusEvaluationDual q.out) (P.torusDelta hn x) := by
    intro x
    conv_lhs => rw [Q.eq_sum_torusEvaluationDual hn ℓ]
    rw [_root_.map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hzero : ∀ b x : T̃, kpTameClass σ c x ≠ kpTameClass σ c b →
      kpTameClass σ c x ≠ simpleSwap i • kpTameClass σ c b →
      T (Q.torusEvaluationDual b) (P.torusDelta hn x) = 0 := fun b x h1 h2 =>
    kpWhittakerTranspose_simple_torusDelta_eq_zero_of_kpTameClass hn P i hg hζ hH ψ μF hμF hnull I
      hI c hA hσ hn1 hχ1 hχπ hJ hψ0 hy hψy hT b x h1 h2 μ
  have hsupp : ∀ b x : T̃, T (Q.torusEvaluationDual b) (P.torusDelta hn x) ≠ 0 →
      kpTameClass σ c x = kpTameClass σ c b ∨
        kpTameClass σ c x = simpleSwap i • kpTameClass σ c b := by
    intro b x h
    by_contra hno
    rw [not_or] at hno
    exact h (hzero b x hno.1 hno.2)
  have hss : (simpleSwap i)⁻¹ = simpleSwap i := Equiv.swap_inv _ _
  have hfreeeq : ∀ u w : Equiv.Perm (Fin (r + 1)), u • m = w • m → u = w := by
    intro u w h
    have h1 : (w⁻¹ * u) • m = m := by rw [mul_smul, h, inv_smul_smul]
    have h2 := hm _ h1
    rw [inv_mul_eq_one] at h2
    exact h2.symm
  have hlen1 : permutationInversionCount (r + 1) (simpleSwap i) = 1 :=
    GeneralLinear.permutationInversionCount_simpleReflection (k := i.castSucc) (k' := i.succ)
      (by simp)
  constructor
  · intro x hx
    change T ℓ (P.torusDelta hn x) ≠ 0 at hx
    rw [hexp x] at hx
    obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨u, hu, hcls⟩ := hℓ.1 q.out (left_ne_zero_of_mul hq)
    rcases hsupp q.out x (right_ne_zero_of_mul hq) with h | h
    · exact ⟨u, by omega, h.trans hcls⟩
    · refine ⟨simpleSwap i * u, ?_, by rw [h, hcls, mul_smul]⟩
      have := permutationInversionCount_mul_le (simpleSwap i) u
      omega
  · intro x hx
    change T ℓ (P.torusDelta hn x) ≠ 0
    obtain ⟨x₀, hx₀⟩ := kpTameClass_surjective (σ := σ) c (v⁻¹ • m)
    let q₀ : T̃ ⧸ Q.subgroup := QuotientGroup.mk x₀
    have hcls₀ : kpTameClass σ c q₀.out = v⁻¹ • m := by
      rw [← hx₀, kpTameClass_eq_iff, ← hTQ]
      exact QuotientGroup.eq.mp (QuotientGroup.out_eq' q₀)
    have hxs : kpTameClass σ c x = simpleSwap i • kpTameClass σ c q₀.out := by
      rw [hx, hcls₀, mul_inv_rev, hss, mul_smul]
    have hmove : simpleSwap i • kpTameClass σ c q₀.out ≠ kpTameClass σ c q₀.out := by
      rw [hcls₀]
      intro h
      have h1 : (v * simpleSwap i * v⁻¹) • m = m := by
        rw [mul_smul, mul_smul, h, smul_inv_smul]
      have h2 := hm _ h1
      have h3 : simpleSwap i = 1 := by
        have := congrArg (fun z => v⁻¹ * z * v) h2
        simpa [mul_assoc] using this
      have h4 := hlen1
      rw [h3, GeneralLinear.permutationInversionCount_one] at h4
      exact absurd h4 (by norm_num)
    rw [hexp x, Finset.sum_eq_single q₀]
    · exact mul_ne_zero (hℓ.2 q₀.out hcls₀)
        (kpWhittakerTranspose_simple_torusDelta_ne_zero_of_kpTameClass hn P i hg hζ hH ψ μF hμF
          hnull I hI c hA hσ hn1 hχ1 hχπ hJ hψ0 hy hψy hT q₀.out x hmove hxs μ)
    · intro q _ hq
      by_contra hne
      obtain ⟨u, hu, hcls⟩ := hℓ.1 q.out (left_ne_zero_of_mul hne)
      rcases hsupp q.out x (right_ne_zero_of_mul hne) with h | h
      · rw [hx, hcls] at h
        have hu' := hfreeeq _ _ h
        have := GeneralLinear.permutationInversionCount_inv (v * simpleSwap i)
        rw [← hu'] at hu
        omega
      · rw [hxs] at h
        have h' : kpTameClass σ c q₀.out = kpTameClass σ c q.out :=
          MulAction.injective (simpleSwap i) h
        apply hq
        rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q₀]
        apply QuotientGroup.eq.mpr
        have hmem := (kpTameClass_eq_iff c q.out q₀.out).mp h'.symm
        rw [← hTQ] at hmem
        exact hmem
    · intro h
      exact absurd (Finset.mem_univ _) h

set_option maxHeartbeats 4000000 in
omit [NeZero n] in
/-- In a free orbit every class has trivial stabilizer. -/
theorem smul_eq_one_of_mem_orbit {c : ℤ} {a b : KPWhittakerLatticeQuotient (r + 1) n c}
    (ha : ∀ w : Equiv.Perm (Fin (r + 1)), w • a = a → w = 1)
    (hb : b ∈ MulAction.orbit (Equiv.Perm (Fin (r + 1))) a) :
    ∀ w : Equiv.Perm (Fin (r + 1)), w • b = b → w = 1 := by
  obtain ⟨u, rfl⟩ := MulAction.mem_orbit_iff.mp hb
  intro w hw
  have h1 : (u⁻¹ * w * u) • a = a := by rw [mul_smul, mul_smul, hw, inv_smul_smul]
  have h2 := ha _ h1
  have := congrArg (fun z => u * z * u⁻¹) h2
  simpa [mul_assoc] using this

set_option maxHeartbeats 4000000 in
/-- **The lower bound.** Let `R` be a space of functionals on the inducing space with the tame
inducing subgroup. If for every class `m` with trivial stabilizer some `ℓ ∈ R` is supported at
`m` along a fixed permutation `v`, then `dim R ≥ kpFreeDotOrbitImageCount (r + 1) n c`: functionals
chosen for one class in each free orbit are supported in distinct orbits and are nonzero, hence
linearly independent. -/
theorem kpFreeDotOrbitImageCount_le_finrank (c : ℤ)
    (R : letI := D.topology; Submodule ℂ (Module.Dual ℂ P.torusRepresentation.obj.obj))
    (v : Equiv.Perm (Fin (r + 1)))
    (hR : ∀ m : KPWhittakerLatticeQuotient (r + 1) n c,
      (∀ w : Equiv.Perm (Fin (r + 1)), w • m = m → w = 1) →
        ∃ ℓ ∈ R, KPTameSupportedAt hn P c ℓ m v) :
    letI := D.topology
    kpFreeDotOrbitImageCount (r + 1) n c ≤ Module.finrank ℂ R := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  have : FiniteDimensional ℂ P.torusRepresentation.obj.obj :=
    P.finiteDimensional_torusRepresentation hn
  let O := KPWhittakerFreeOrbits (r + 1) n c
  have : Finite O := by unfold O KPWhittakerFreeOrbits; infer_instance
  let : Fintype O := Fintype.ofFinite O
  have hstab : ∀ o : O, ∀ w : Equiv.Perm (Fin (r + 1)), w • o.val.out = o.val.out → w = 1 := by
    intro o
    obtain ⟨b, hb, hb1⟩ := o.property
    apply smul_eq_one_of_mem_orbit hb1
    have h1 : Quotient.mk'' b = o.val := MulAction.orbitRel.Quotient.mem_orbit.mp hb
    have h2 : Quotient.mk'' o.val.out = o.val := Quotient.out_eq' _
    have h3 := Quotient.eq''.mp (h2.trans h1.symm)
    exact h3
  choose ℓ hℓR hℓ using fun o : O => hR o.val.out (hstab o)
  let f : O → R := fun o => ⟨ℓ o, hℓR o⟩
  have hind : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro a ha o₀
    obtain ⟨x, hx⟩ := kpTameClass_surjective (σ := σ) c (v⁻¹ • o₀.val.out)
    have hsum := congrArg (fun z : R => (z : Module.Dual ℂ P.torusRepresentation.obj.obj)
      (P.torusDelta hn x)) ha
    simp only [Submodule.coe_sum, Submodule.coe_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, Submodule.coe_zero, LinearMap.zero_apply, f] at hsum
    rw [Finset.sum_eq_single o₀] at hsum
    · exact (mul_eq_zero.mp hsum).resolve_right ((hℓ o₀).2 x hx)
    · intro o _ ho
      by_contra hne
      obtain ⟨u, -, hu⟩ := (hℓ o).1 x (right_ne_zero_of_mul hne)
      apply ho
      apply Subtype.ext
      have e1 : (Quotient.mk'' (kpTameClass σ c x) :
          MulAction.orbitRel.Quotient (Equiv.Perm (Fin (r + 1))) _) = o.val := by
        rw [hu]
        exact (Quotient.eq''.mpr (MulAction.mem_orbit _ u)).trans (Quotient.out_eq' _)
      have e2 : (Quotient.mk'' (kpTameClass σ c x) :
          MulAction.orbitRel.Quotient (Equiv.Perm (Fin (r + 1))) _) = o₀.val := by
        rw [hx]
        exact (Quotient.eq''.mpr (MulAction.mem_orbit _ v⁻¹)).trans (Quotient.out_eq' _)
      exact e1.symm.trans e2
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h := hind.fintype_card_le_finrank
  rw [kpFreeDotOrbitImageCount_eq_card_freeOrbits, Nat.card_eq_fintype_card]
  exact h

end Support

end Langlands.KazhdanPatterson
