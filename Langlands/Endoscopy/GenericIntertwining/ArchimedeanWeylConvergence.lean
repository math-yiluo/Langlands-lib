import Langlands.Endoscopy.GenericIntertwining.ArchimedeanIntegral
import Langlands.Representation.RealReductive.IwasawaHeightFlow
import Langlands.Representation.RealReductive.MinimalParabolicRefinement
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeCoefficientMajorant
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeXiIntegrability
import Langlands.Representation.RealReductive.NilradicalConjugationHaar

/-! # Absolute convergence in a translated positive cone -/

noncomputable section
set_option autoImplicit false

namespace Langlands

open QuotientIntegration RealReductive RealReductive.ParabolicPair LinearLieGroup Filter MeasureTheory Set
open scoped _root_.Topology
open private traceForm_refinement_projection from
  Langlands.Representation.RealReductive.LanglandsClassification.OppositeDominantWeights
open private splitProjection_inductionSplitCoord_refinement from
  Langlands.Representation.RealReductive.LanglandsClassification.OppositeCoefficientMajorant
open private oppositeRayConj oppositeLogBall isCompact_oppositeLogBall
  exists_oppositeRay_mem_logBall exists_splitCoord_lower_on_oppositeShell from
  Langlands.Representation.RealReductive.LanglandsClassification.OppositeXiIntegrability

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R}

local notation "N̄" => P.coverNbar (MonoidHom.id G)

namespace RealReductive.ParabolicPair

/-- A weight is nonnegative on the height of any element contracted by the
flow of its trace dual. The pair need not be minimal. -/
theorem nonneg_height_of_contracted {η : Module.Dual ℝ P.splitPart} {N : P.splitPart}
    (hN : P.IsTraceDual η N) {g : G} (hlim : Tendsto (P.splitFlow N g) atTop (𝓝 1)) :
    0 ≤ η (P.iwasawaHeight g) := by
  obtain ⟨S, h⟩ := exists_minimal_refinement P
  let V := Submodule.inclusion h.2.1 N
  let ξ := η.comp (refinementSplitProjection P S)
  have hV : S.IsTraceDual ξ V := fun X =>
    (traceForm_refinement_projection N X).trans (hN _)
  have hmono := S.antitone_iwasawaHeight_splitFlow h.1 hV g
  have hflow : Tendsto (S.splitFlow V g) atTop (𝓝 1) := hlim
  have hξ := (ξ.continuous_of_finiteDimensional.comp S.continuous_iwasawaHeight).continuousAt.tendsto.comp hflow
  have hn := le_of_tendsto hξ ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht => hmono ht)
  change ξ (S.inductionSplitCoord 1) ≤ ξ (S.inductionSplitCoord (S.splitFlow V g 0)) at hn
  have he := splitProjection_inductionSplitCoord_refinement h g 1
  simp only [Subgroup.coe_one, mul_one] at he
  rw [S.inductionSplitCoord_one, map_zero, S.splitFlow_zero, LinearMap.comp_apply, he] at hn
  exact hn

/-- The shifted exponent controls the decay left over after extracting the
multiple `A` of the normalizing half sum. -/
def shiftedExponent (P : ParabolicPair R) (A : ℝ) (ν : P.ComplexDual) : Module.Dual ℝ P.splitPart :=
  Complex.reLm.comp (show P.splitPart →ₗ[ℝ] ℂ from ν) - (A - 1) • P.rho

theorem exists_positive_shiftedExponent (P : ParabolicPair R) (A : ℝ) :
    ∃ c : ℝ, ∀ ν ∈ P.positiveConeTranslate c, ∃ N : P.splitPart,
      P.IsTraceDual (P.shiftedExponent A ν) N ∧ ∀ α ∈ P.positiveRoots, 0 < α N := by
  let ξ := (A - 1) • P.rho
  obtain ⟨D, hD⟩ := P.exists_isTraceDual_of_linearForm ξ
  obtain ⟨c, hc⟩ := (P.positiveRoots_finite.image (fun α => α D)).bddAbove
  refine ⟨c, fun ν hν => ?_⟩
  let η := Complex.reLm.comp (show P.splitPart →ₗ[ℝ] ℂ from ν) - ξ
  have hη (α : Module.Dual ℝ P.splitPart) (hα : α ∈ P.positiveRoots)
      (H : P.splitPart) (hH : P.IsTraceDual α H) : 0 < η H := by
    change 0 < (ν H).re - ξ H
    rw [← hD H, traceForm_comm (D : 𝔸) (H : 𝔸), hH D]
    exact sub_pos.mpr (lt_of_le_of_lt (hc (mem_image_of_mem _ hα)) (hν α hα H hH))
  obtain ⟨N, hN⟩ := P.exists_isTraceDual_of_linearForm η
  refine ⟨N, hN, fun α hα => ?_⟩
  obtain ⟨H, hH⟩ := P.exists_isTraceDual_of_linearForm α
  have hp := hη α hα H hH
  rwa [← hN H, traceForm_comm (N : 𝔸) (H : 𝔸), hH N] at hp

end RealReductive.ParabolicPair

namespace Endoscopy.GenericIntertwining.SmoothModel.WeylLift

variable (w : WeylLift P Q)

/-- Every left coset contains a representative carried by inverse conjugation into
 the opposite radical of the source. -/
def HasOppositeRepresentatives : Prop :=
  ∀ z : w.domain, ∃ u : radical Q, Quotient.mk _ u = z ∧
    w.rep⁻¹ * (u : G)⁻¹ * w.rep ∈ N̄

/-- The ray contracts the part of the opposite radical appearing in the integral. -/
def ContractsOpposite (N : P.splitPart) : Prop :=
  ∀ (u : radical Q) (n : N̄), w.rep⁻¹ * (u : G)⁻¹ * w.rep = n →
    Tendsto (P.splitFlow N (n : G)) atTop (𝓝 1)

theorem contractsOpposite_of_positive {N : P.splitPart}
    (hN : ∀ α ∈ P.positiveRoots, 0 < α N) : w.ContractsOpposite N :=
  fun _ n _ => P.tendsto_oppositeSplitConj N hN n

private theorem exists_weight_bound {A : ℝ} {ν : P.ComplexDual} {N : P.splitPart}
    (hN : P.IsTraceDual (P.shiftedExponent A ν) N) (h : w.ContractsOpposite N) :
    ∃ C : ℝ, ∀ (u : radical Q) (n : N̄), w.rep⁻¹ * (u : G)⁻¹ * w.rep = n →
      w.weight ν (Quotient.mk _ u) ≤ Real.exp (C - A * P.rho (P.inductionSplitCoord (n : G))) := by
  let ξ := Complex.reLm.comp (show P.splitPart →ₗ[ℝ] ℂ from ν) + P.rho
  obtain ⟨C, hC⟩ := P.exists_bound_inductionSplitCoord_left ξ w.rep
  refine ⟨C, fun u n hn => Real.exp_le_exp.mpr ?_⟩
  have h₁ := nonneg_height_of_contracted hN (h u n hn)
  have h₂ := hC (n : G)
  have he : w.rep * (n : G) = (u : G)⁻¹ * w.rep := by rw [← hn]; group
  rw [he] at h₂
  change 0 ≤ (ν (P.inductionSplitCoord (n : G))).re -
    (A - 1) * P.rho (P.inductionSplitCoord (n : G)) at h₁
  change (ν (P.inductionSplitCoord (n : G))).re + P.rho (P.inductionSplitCoord (n : G)) -
    ((ν (w.height (Quotient.mk _ u))).re + P.rho (w.height (Quotient.mk _ u))) ≤ C at h₂
  linarith

theorem continuous_weight (ν : P.ComplexDual) : Continuous (w.weight ν) := by
  let L := Complex.reLm.comp (show P.splitPart →ₗ[ℝ] ℂ from ν)
  exact ((L.continuous_of_finiteDimensional.comp w.continuous_height).neg.sub
    (P.rho.continuous_of_finiteDimensional.comp w.continuous_height)).rexp

private theorem exists_compact_core :
    ∃ K : Set w.domain, IsCompact K ∧ ∀ (u : radical Q) (n : N̄),
      w.rep⁻¹ * (u : G)⁻¹ * w.rep = n → n ∈ (oppositeLogBall P) → Quotient.mk _ u ∈ K := by
  let f (n : N̄) := w.rep * (n : G)⁻¹ * w.rep⁻¹
  have hf : Continuous f := (continuous_const.mul continuous_subtype_val.inv).mul continuous_const
  have hQ : IsClosed (radical Q : Set G) := by
    rw [radical, Q.coverN_id]
    exact Q.isClosed_nilradicalSubgroup
  let B : Set (radical Q) := Subtype.val ⁻¹' (f '' (oppositeLogBall P))
  have hB : IsCompact B := hQ.isClosedEmbedding_subtypeVal.isCompact_preimage
    ((isCompact_oppositeLogBall P).image hf)
  refine ⟨_, hB.image (leftQuotient_isOpenQuotientMap w.intersection).continuous,
    fun u n hn hball => ⟨u, ⟨n, hball, ?_⟩, rfl⟩⟩
  unfold f
  rw [← hn]
  group

private abbrev rate := P.rho P.regularElement - Q.rho (w.split.symm P.regularElement)

variable [MeasurableSpace w.domain] {μ : Measure w.domain}

private theorem exists_contraction (hμ : w.MeasureLaw μ) (t : ℝ) :
    ∃ φ : w.domain → w.domain, Measurable φ ∧
      μ.map φ = ENNReal.ofReal (Real.exp (t * w.rate)) • μ ∧
      ∀ (u : radical Q) (n : N̄), w.rep⁻¹ * (u : G)⁻¹ * w.rep = n →
        ∃ v : radical Q, φ (Quotient.mk _ u) = Quotient.mk _ v ∧
          w.rep⁻¹ * (v : G)⁻¹ * w.rep = (oppositeRayConj P t n : G) := by
  let X := w.split.symm (t • P.regularElement)
  obtain ⟨φ, hm, hr, he⟩ := hμ.conj 1 X
  refine ⟨φ, hm, ?_, fun u n hn => ?_⟩
  · rw [he]
    have hs : P.rho (w.split X) - Q.rho X = t * w.rate := by
      dsimp only [X, rate]
      rw [LinearEquiv.apply_symm_apply, map_smul, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul, mul_sub]
    rw [hs]
  · obtain ⟨v, hv, hφ⟩ := hr u
    refine ⟨v, hφ, ?_⟩
    have ha : (P.splitPartExp (t • P.regularElement) : G) =
        w.rep⁻¹ * Q.coverA (MonoidHom.id G) X * w.rep := by
      rw [← w.conjA, show w.split X = t • P.regularElement from w.split.apply_symm_apply _,
        P.coverA_id]
      rfl
    rw [hv, Subgroup.coe_one, one_mul, oppositeRayConj, P.coe_oppositeSplitConj, ha, ← hn]
    group

omit [MeasurableSpace w.domain] in
private theorem t2_domain : T2Space w.domain := by
  apply leftQuotient_t2Space w.intersection
  have hP : IsClosed (radical P : Set G) := by
    rw [radical, P.coverN_id]
    exact P.isClosed_nilradicalSubgroup
  exact hP.preimage (show Continuous (fun u : radical Q =>
    w.rep⁻¹ * (u : G) * (w.rep⁻¹)⁻¹) from
    (continuous_const.mul continuous_subtype_val).mul continuous_const)

private theorem integrable_of_exp_cover {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    [MeasurableSpace Z] [BorelSpace Z] {m : Measure Z} [IsFiniteMeasureOnCompacts m]
    {K : Set Z} (hK : IsCompact K) {f : Z → ℝ} (hf : Continuous f)
    {φ : ℕ → Z → Z} (hφ : ∀ j, Measurable (φ j))
    (a b C : ℝ) (hab : a < b)
    (hm : ∀ j, m.map (φ j) = ENNReal.ofReal (Real.exp (((j : ℝ) + 1) * a)) • m)
    (hc : ∀ z, z ∈ K ∨ ∃ j, φ j z ∈ K ∧ ‖f z‖ ≤ Real.exp (C - ((j : ℝ) + 1) * b)) :
    Integrable f m := by
  have hfin : m K ≠ ⊤ := hK.measure_lt_top.ne
  let B (j : ℕ) := Real.exp (C - ((j : ℝ) + 1) * b)
  let E (j : ℕ) := φ j ⁻¹' K
  let F (j : ℕ) := E j ∩ {z | ‖f z‖ ≤ B j}
  have hF (j : ℕ) : MeasurableSet (F j) :=
    (hK.measurableSet.preimage (hφ j)).inter (measurableSet_le hf.norm.measurable measurable_const)
  have hmass (j : ℕ) : m (E j) = ENNReal.ofReal (Real.exp (((j : ℝ) + 1) * a)) * m K := by
    unfold E
    rw [← Measure.map_apply (hφ j) hK.measurableSet, hm, Measure.smul_apply, smul_eq_mul]
  have hEfin (j : ℕ) : m (E j) ≠ ⊤ := by
    rw [hmass]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hFfin (j : ℕ) : m (F j) < ⊤ :=
    (measure_mono (show F j ⊆ E j from inter_subset_left)).trans_lt (hEfin j).lt_top
  have hi (j : ℕ) : IntegrableOn f (F j) m :=
    Measure.integrableOn_of_bounded (hFfin j).ne hf.aestronglyMeasurable
      ((ae_restrict_mem (hF j)).mono fun _ hz => hz.2)
  have hs : Summable (fun j : ℕ => Real.exp ((j : ℝ) * (a - b))) :=
    Real.summable_exp_nat_mul_iff.mpr (sub_neg.mpr hab)
  have hsum : Summable (fun j : ℕ => ∫ z in F j, ‖f z‖ ∂m) := by
    refine (hs.mul_left (Real.exp (C + (a - b)) * m.real K)).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun j => ?_)
    calc
      _ ≤ ‖∫ z in F j, ‖f z‖ ∂m‖ := Real.le_norm_self _
      _ ≤ B j * m.real (F j) :=
        norm_setIntegral_le_of_norm_le_const (hFfin j)
          (fun z hz => by rw [norm_norm]; exact hz.2)
      _ ≤ B j * m.real (E j) := mul_le_mul_of_nonneg_left
        (measureReal_mono inter_subset_left (hEfin j)) (Real.exp_pos _).le
      _ = _ := by
        rw [measureReal_def, hmass, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (Real.exp_pos _).le, ← measureReal_def]
        unfold B
        rw [← mul_assoc, ← Real.exp_add]
        have he : C - ((j : ℝ) + 1) * b + ((j : ℝ) + 1) * a =
            C + (a - b) + j * (a - b) := by ring
        rw [he, Real.exp_add]
        ring
  have cover : K ∪ (⋃ j, F j) = univ := eq_univ_of_forall fun z => by
    rcases hc z with h | ⟨j, hz, hle⟩
    · exact Or.inl h
    · exact Or.inr (mem_iUnion.mpr ⟨j, hz, hle⟩)
  have h := (hf.continuousOn.integrableOn_compact (μ := m) hK).union
    (integrableOn_iUnion_of_summable_integral_norm hi hsum)
  rwa [cover, integrableOn_univ] at h

variable [BorelSpace w.domain] [IsFiniteMeasureOnCompacts μ]

/-- A single multiple of the half sum suffices for all rays contracting the
complementary representatives. -/
theorem exists_integrable_weight_of_contracted (hμ : w.MeasureLaw μ)
    (hw : w.HasOppositeRepresentatives) :
    ∃ A > (0 : ℝ), ∀ (ν : P.ComplexDual) (N : P.splitPart),
      P.IsTraceDual (P.shiftedExponent A ν) N → w.ContractsOpposite N →
        Integrable (w.weight ν) μ := by
  classical
  let : T2Space w.domain := w.t2_domain
  obtain ⟨K, hK, hmem⟩ := w.exists_compact_core
  obtain ⟨δ, hδ, B, hlower⟩ := exists_splitCoord_lower_on_oppositeShell P
  let A := (|w.rate| + 1) * 2 / δ
  have hA : 0 < A := by unfold A; positivity
  have hrate : w.rate < A * δ / 2 := by
    unfold A
    rw [div_mul_cancel₀ _ hδ.ne']
    linarith [le_abs_self w.rate]
  refine ⟨A, hA, fun ν N hN hc => ?_⟩
  obtain ⟨C, hC⟩ := w.exists_weight_bound hN hc
  choose φ hφ hm hrep using fun j : ℕ => w.exists_contraction hμ ((j : ℝ) + 1)
  refine integrable_of_exp_cover hK (w.continuous_weight ν) hφ w.rate (A * δ / 2)
    (C + A * B) hrate hm ?_
  intro z
  obtain ⟨u, rfl, hu⟩ := hw z
  let n : N̄ := ⟨_, hu⟩
  have hex := exists_oppositeRay_mem_logBall P n
  have henter := Nat.find_spec hex
  rcases hj : Nat.find hex with _ | j
  · rw [hj, Nat.cast_zero] at henter
    have he : oppositeRayConj P 0 n = n := by
      apply Subtype.ext
      exact P.splitFlow_zero P.regularElement (n : G)
    rw [he] at henter
    exact Or.inl (hmem u n rfl henter)
  · rw [hj, Nat.cast_succ] at henter
    have hprev := Nat.find_min hex (show j < Nat.find hex by rw [hj]; exact Nat.lt_succ_self _)
    obtain ⟨v, hv, hev⟩ := hrep j u n rfl
    refine Or.inr ⟨j, hv ▸ hmem v _ hev henter, ?_⟩
    rw [Real.norm_of_nonneg (show 0 ≤ w.weight ν (Quotient.mk _ u) from (Real.exp_pos _).le)]
    refine (hC u n rfl).trans (Real.exp_le_exp.mpr ?_)
    linarith [mul_le_mul_of_nonneg_left (hlower j n henter hprev) hA.le]

/-- Absolute scalar convergence holds sufficiently far in the whole positive chamber. -/
theorem exists_integrable_weight (hμ : w.MeasureLaw μ) (hw : w.HasOppositeRepresentatives) :
    ∃ c : ℝ, ∀ ν ∈ P.positiveConeTranslate c, Integrable (w.weight ν) μ := by
  obtain ⟨A, -, hA⟩ := w.exists_integrable_weight_of_contracted hμ hw
  obtain ⟨c, hc⟩ := P.exists_positive_shiftedExponent A
  refine ⟨c, fun ν hν => ?_⟩
  obtain ⟨N, hN, hpos⟩ := hc ν hν
  exact hA ν N hN (w.contractsOpposite_of_positive hpos)

/-- Far enough in the positive chamber the unnormalized integral exists uniquely
as a continuous intertwiner on the entire smooth induction. -/
theorem exists_realizes_in_chamber (hμ : w.MeasureLaw μ) (hw : w.HasOppositeRepresentatives) :
    ∃ c : ℝ, ∀ ν ∈ P.positiveConeTranslate c,
      ∀ σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup, σ.IsUnitary →
        ∃! J : w.Operator σ ν, w.Realizes μ J ∧
          Continuous[Archimedean.coverInducedSectionTopology (MonoidHom.id G) P
            (P.idCoverRep σ) ν, Archimedean.coverInducedSectionTopology (MonoidHom.id G) Q
            (Q.idCoverRep (w.act σ)) (w.parameter ν)] J := by
  obtain ⟨c, hc⟩ := w.exists_integrable_weight hμ hw
  refine ⟨c, fun ν hν σ hσ => ?_⟩
  have hr := w.realizes_integralOperator hσ (hc ν hν) hμ
  exact ⟨_, ⟨hr, w.continuous_of_realizes hσ (hc ν hν) hr⟩,
    fun _ h => w.unique_realizes h.1 hr⟩

end Endoscopy.GenericIntertwining.SmoothModel.WeylLift
end Langlands
