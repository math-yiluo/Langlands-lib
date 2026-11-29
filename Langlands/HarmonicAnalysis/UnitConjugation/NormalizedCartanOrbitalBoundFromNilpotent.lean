import Langlands.HarmonicAnalysis.UnitConjugation.AdjointDiscriminantDegree
import Langlands.HarmonicAnalysis.UnitConjugation.CartanBoundFromCenterOrthogonal
import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentOrbitalHomogeneityStatement
import Langlands.HarmonicAnalysis.UnitConjugation.NormalizedCartanLocalBound
import Langlands.HarmonicAnalysis.UnitConjugation.NormalizedCartanOrbitalBoundStatement
import Langlands.HarmonicAnalysis.UnitConjugation.NormalizedOrbitalGermBound

/-! # Normalized Cartan orbital bounds from nilpotent homogeneity and spanning -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Filter Function MeasureTheory QuotientIntegration Set
open scoped _root_.Topology NNReal

universe u v

private theorem exists_boundOn_compact_of_locallyBounded {E : Type*} [TopologicalSpace E]
    (K : Set E) (hK : IsCompact K) (p : E → Prop) (g : E → ℝ)
    (h : ∀ x ∈ K, ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ y in 𝓝 x, p y → g y ≤ b) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ y ∈ K, p y → g y ≤ b := by
  classical
  choose b hb hNear using h
  let U (x : E) (hx : x ∈ K) := {y | p y → g y ≤ b x hx}
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' U hNear
  let c (x : K) := b x.val x.property
  have hc (x : K) : 0 ≤ c x := hb x.val x.property
  refine ⟨∑ x ∈ t, c x, Finset.sum_nonneg fun x _ => hc x, ?_⟩
  intro y hy hpy
  obtain ⟨x, hx, hyU⟩ := mem_iUnion₂.mp (ht hy)
  exact (hyU hpy).trans (Finset.single_le_sum (fun x _ => hc x) hx)

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsTopologicalRing A] [IsModuleTopology F A]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ]

private theorem exists_regularDistribution_on_quotient {x : A} (hx : x ∈ regularSet F A)
    {H : Subgroup Aˣ} (hH : H = conjugationCentralizer x)
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    (μG : Measure Aˣ) (μH : Measure H) [μH.IsMulRightInvariant]
    (ν : Measure (LeftQuotient H)) (hν : IsCompatible H μG μH ν)
    (p : LeftQuotient H → A)
    (hp : ∀ g : Aˣ, p (leftQuotientMap H g) = conjugationHomeomorph g⁻¹ x) :
    ∃ R : Distribution A, R ∈ invariantSupportedIn {x} ∧
      ∀ f : SchwartzBruhat A, R f = ∫ q, f (p q) ∂ν := by
  subst H
  let : ν.Regular := hν.regular
  let hconv := regularOrbitalConvergence (F := F) (A := A) x hx ν
  refine ⟨orbitalDistribution x ν hconv,
    orbitalDistribution_mem_invariantSupportedIn_of_isCompatible x μG μH ν hν hconv, ?_⟩
  intro f
  rw [orbitalDistribution_apply]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h g => rw [← leftQuotientMap_apply, hp]; rfl

set_option maxHeartbeats 1200000 in
private theorem normalizedCartanOrbitalBound_step
    (hSpan : LieAlgebraNilpotentInvariantSpanStatement.{u, v})
    (hHom : LieAlgebraNilpotentOrbitalHomogeneityStatement.{u, v})
    (hSmall : SmallerNormalizedCartanBounds.{u, v} F (Module.finrank F A)) :
    NormalizedCartanOrbitalBoundFor F A := by
  classical
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : NormedRing A := BaseChange.finiteAlgebraNormedRing F A
  let : NormedAlgebra F A := BaseChange.finiteAlgebraNormedAlgebra F A
  let : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  let : T2Space A := t2Space_of_finiteDimensional F A
  let : T2Space F := LocalFieldTopology.t2Space F
  let : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  let : TotallyDisconnectedSpace F := LocalFieldTopology.totallyDisconnectedSpace F
  let : TotallyDisconnectedSpace A :=
    (finiteDimensionalCoordinates F A).toHomeomorph.isEmbedding.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let : ProperSpace A := ProperSpace.of_locallyCompactSpace F
  have hVal := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  let : LocallyCompactSpace Aˣ := hVal.locallyCompactSpace
  let : T2Space Aˣ := hVal.isEmbedding.t2Space
  let : SecondCountableTopology Aˣ := hVal.isEmbedding.secondCountableTopology
  let : TotallyDisconnectedSpace Aˣ := hVal.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  intro x hx C H hC _ _ μG _ μH _ _ ν hν
  let : ν.Regular := hν.regular
  let V := centerOrthogonal F A
  let : IsReduced C := (regularCentralizerStructure F A x hx).2.2.2
  let NormOrb (f : SchwartzBruhat A) (y : C) := adjointEtaWeight F (y : A) *
    ‖∫ q, f (cartanOrbitalPoint F x hC (q, y)) ∂ν‖
  have hOff (y : C) (hv : (y : A) ∈ V) (hy : y ≠ 0) :
      ∀ Z ∈ Subalgebra.center F A, ¬ IsNilpotent ((y : A) - Z) := by
    intro Z hZ hN
    let z : C := ⟨Z, Subalgebra.center_le_centralizer F _ hZ⟩
    have hN' : IsNilpotent (y - z) := (IsNilpotent.map_iff (f := C.val) Subtype.val_injective).mp hN
    have hyz : y = z := sub_eq_zero.mp hN'.eq_zero
    have hzero : (y : A) = 0 := eq_zero_of_mem_center_of_mem_centerOrthogonal (hyz ▸ hZ) hv
    exact hy (Subtype.ext hzero)
  have hCompactAway (f : SchwartzBruhat A) (K : Set C) (hK : IsCompact K)
      (hK' : ∀ y ∈ K, (y : A) ∈ V ∧ y ≠ 0) :
      ∃ b : ℝ, 0 ≤ b ∧ ∀ y ∈ K, (y : A) ∈ regularSet F A → NormOrb f y ≤ b := by
    apply exists_boundOn_compact_of_locallyBounded K hK
    intro y hy
    obtain ⟨hyV, hy₀⟩ := hK' y hy
    exact locally_bounded_normalizedCartanOrbitals_offCentralNilpotent F hSmall x hC y
      (hOff y hyV hy₀) μG μH ν hν f
  let t := Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F)
  have ht : ‖(t : F)‖ < 1 := by
    have h : ‖LocalField.uniformizer F‖ < ‖(1 : F)‖ := by
      rw [lt_iff_not_ge, LocalGalois.localNormedField_le, ← Valuation.Compatible.vle_iff_le,
        ← FML.ord_le_ord_iff]
      simp
    simpa [t] using h
  let a : ℝ := distribHaarChar F t
  have ha : 0 < a := NNReal.coe_pos.mpr distribHaarChar_pos
  have ha₁ : a ≤ 1 := by
    change ((distribHaarChar F t : ℝ≥0) : ℝ) ≤ 1
    rw [HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue,
      show (t : F) = LocalField.uniformizer F from rfl, LocalField.residueNormalizedAbsoluteValue_uniformizer,
      zpow_neg_one]
    have hq : (1 : ℝ) < (LocalField.residueCardinality F : ℝ) := by
      exact_mod_cast LocalField.residueCardinality_gt_one F
    exact (inv_le_one₀ (zero_lt_one.trans hq)).mpr hq.le
  let S : Set A := {y | y ∈ C ∧ y ∈ V ∧ y ∈ regularSet F A}
  let p := (t : F) ^ 2
  have hp : p ≠ 0 := pow_ne_zero _ (Units.ne_zero t)
  have hS (y : A) : p • y ∈ S ↔ y ∈ S := by
    simp only [S, Set.mem_ofPred_eq, show (p • y ∈ C) = (p • y ∈ C.toSubmodule) from rfl,
      show (y ∈ C) = (y ∈ C.toSubmodule) from rfl, Submodule.smul_mem_iff _ hp,
      smul_mem_regularSet_iff hp y]
  let yC (y : A) (hy : y ∈ S) : C := ⟨y, hy.1⟩
  have hR (y : A) (hy : y ∈ S) : ∃ R : Distribution A, R ∈ invariantSupportedIn {y} ∧
      ∀ f : SchwartzBruhat A, R f = ∫ q, f (cartanOrbitalPoint F x hC (q, yC y hy)) ∂ν :=
    exists_regularDistribution_on_quotient F hy.2.2
      (regularStabilizer_eq_of_mem_cartan F hC (yC y hy) hy.2.2).symm μG μH ν hν
      (fun q => cartanOrbitalPoint F x hC (q, yC y hy)) (fun _ => rfl)
  choose R₀ hR₀ hRval using hR
  let R (y : A) : Distribution A := if hy : y ∈ S then R₀ y hy else 0
  have hRmem (y : A) (hy : y ∈ S) : R y ∈ invariantSupportedIn {y} := by
    simpa only [R, dite_eq_left hy] using hR₀ y hy
  have hRapply (y : A) (hy : y ∈ S) (f : SchwartzBruhat A) : R y f =
      ∫ q, f (cartanOrbitalPoint F x hC (q, yC y hy)) ∂ν := by
    simpa only [R, dite_eq_left hy] using hRval y hy f
  have hScale (y : A) (hy : y ∈ S) (f : SchwartzBruhat A) :
      R (p • y) f = R y (scalarDilation (t⁻¹ ^ 2) f) := by
    rw [hRapply _ ((hS y).mpr hy), hRapply _ hy]
    congr 1
    funext q
    induction q using Quotient.inductionOn with
    | h g =>
      change f (((g⁻¹ : Aˣ) : A) * (p • y) * (g : A)) =
        scalarDilation (t⁻¹ ^ 2) f (((g⁻¹ : Aˣ) : A) * y * (g : A))
      simp only [scalarDilation_apply, inv_pow, inv_inv, Units.smul_def, Units.val_pow_eq_pow_val,
        mul_smul_comm, smul_mul_assoc, p]
  let d := Module.finrank F A - lieAlgebraRank F A
  have hWeight (y : A) : adjointEtaWeight F (p • y) = a ^ d * adjointEtaWeight F y := by
    have hPow : (a ^ 2) ^ d = (a ^ d) ^ 2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    have ha' : LocalField.residueNormalizedAbsoluteValue F (t : F) = a :=
      (HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue F t).symm
    simp only [adjointEtaWeight, absE_toReal_eq_residueNormalizedAbsoluteValue,
      adjointEta_smul, p, map_mul, map_pow, ha']
    change Real.sqrt ((a ^ 2) ^ d * _) = _
    rw [hPow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg ha.le d)]
  have hHom' (L : Distribution A) (hL : L ∈ nilpotentOrbitals A) :
      ∃ e : ℕ, e ≤ d ∧ ∀ f, L (scalarDilation (t⁻¹ ^ 2) f) = ((a⁻¹ : ℝ) : ℂ) ^ e * L f := by
    obtain ⟨N, hN, mQ, bQ, μG₀, hG₀, μH₀, hH₀, hHR, ν₀, hν₀, hConv, rfl⟩ := hL
    refine ⟨Module.finrank F A - Module.finrank F (Subalgebra.centralizer F {N}),
      Nat.sub_le_sub_left (lieAlgebraRank_le_finrank_centralizer F N) _, fun f => ?_⟩
    have h := hHom F A N hN μG₀ μH₀ ν₀ hν₀ hConv t⁻¹ f
    simpa only [a, map_inv, NNReal.coe_inv] using h
  have hVclosed : IsClosed (V : Set A) := V.closed_of_finiteDimensional
  have hCclosed : IsClosed (C : Set A) := Set.isClosed_centralizer {x}
  have hAnnulus (f : SchwartzBruhat A) {r : ℝ} (hr : 0 < r) :
      ∃ b : ℝ, 0 ≤ b ∧ ∀ y ∈ S, r * ‖p‖ < ‖y‖ → ‖y‖ ≤ r →
        adjointEtaWeight F y * ‖R y f‖ ≤ b := by
    let K₀ := (Metric.closedBall (0 : A) r ∩ (V : Set A)) ∩ {y | r * ‖p‖ ≤ ‖y‖}
    let K := (Subtype.val : C → A) ⁻¹' K₀
    have hK₀ : IsCompact K₀ := ((isCompact_closedBall _ _).inter_right hVclosed).inter_right
      (isClosed_le continuous_const continuous_norm)
    have hK := hCclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hK₀
    obtain ⟨b, hb, hBound⟩ := hCompactAway f K hK (fun y hy => by
      refine ⟨hy.1.2, ?_⟩
      intro h
      have hle : r * ‖p‖ ≤ ‖(y : A)‖ := hy.2
      rw [h, show ((0 : C) : A) = 0 from rfl, norm_zero] at hle
      exact (mul_pos hr (norm_pos_iff.mpr hp)).not_ge hle)
    refine ⟨b, hb, fun y hy hy₁ hy₂ => ?_⟩
    have hyK : yC y hy ∈ K := ⟨⟨Metric.mem_closedBall.mpr (by simpa using hy₂), hy.2.1⟩, hy₁.le⟩
    rw [hRapply _ hy]
    exact hBound (yC y hy) hyK hy.2.2
  obtain ⟨hFin, hSp⟩ := hSpan F A
  have hNearZero := nearZeroNormalizedOrbitalBound (nilpotentGermExpansion F A hFin hSp)
    R hRmem (adjointEtaWeight F) (fun y _ => adjointEtaWeight_nonneg F y) t ht ha ha₁ d
    hS hScale (fun y _ => hWeight y) hHom' hAnnulus
  apply cartanBoundFromCenterOrthogonal F A x hx hC ν
  intro f K hK
  obtain ⟨r, b₀, hr, hb₀, h₀⟩ := hNearZero f
  let K' : Set C := K ∩ {y | (y : A) ∈ V} ∩ {y | r ≤ ‖(y : A)‖}
  have hK' : IsCompact K' :=
    (hK.inter_right (hVclosed.preimage continuous_subtype_val)).inter_right
      (isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val))
  obtain ⟨b₁, hb₁, h₁⟩ := hCompactAway f K' hK' (fun y hy => by
    refine ⟨hy.1.2, ?_⟩
    intro h
    have hle : r ≤ ‖(y : A)‖ := hy.2
    rw [h, show ((0 : C) : A) = 0 from rfl, norm_zero] at hle
    exact hr.not_ge hle)
  refine ⟨max (max b₀ b₁) (NormOrb f 0), hb₀.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro y hy hyReg hyV
  change NormOrb f y ≤ _
  by_cases hy₀ : y = 0
  · simp only [hy₀, le_max_right]
  · by_cases hyr : ‖(y : A)‖ ≤ r
    · have hyS : (y : A) ∈ S := ⟨y.property, hyV, hyReg⟩
      have hyNe : (y : A) ≠ 0 := fun h => hy₀ (Subtype.ext h)
      have hyval := h₀ y hyS hyNe hyr
      rw [hRapply _ hyS] at hyval
      exact hyval.trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (h₁ y ⟨⟨hy, hyV⟩, (lt_of_not_ge hyr).le⟩ hyReg).trans
        ((le_max_right _ _).trans (le_max_left _ _))

/-- Nilpotent spanning and homogeneity imply the normalized Cartan bound over all
finite-dimensional semisimple algebras, by strong induction on dimension. -/
def NormalizedCartanOrbitalBoundFromNilpotentStatement : Prop :=
  LieAlgebraNilpotentInvariantSpanStatement.{u, v} → LieAlgebraNilpotentOrbitalHomogeneityStatement.{u, v} →
    NormalizedCartanOrbitalBoundStatement.{u, v}

theorem normalizedCartanOrbitalBoundFromNilpotent : NormalizedCartanOrbitalBoundFromNilpotentStatement.{u, v} := by
  intro hSpan hHom F _ _ _ _ _ A _ _ _ _ _ _ _ _
  suffices h : ∀ n, SmallerNormalizedCartanBounds.{u, v} F n from
    h (Module.finrank F A + 1) A (Nat.lt_succ_self _)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B _ _ _ _ _ _ _ _ hDim
    let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
    exact normalizedCartanOrbitalBound_step F hSpan hHom (ih (Module.finrank F B) hDim)

end Langlands.HarmonicAnalysis.UnitConjugation
