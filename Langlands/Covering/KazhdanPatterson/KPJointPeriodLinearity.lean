import Langlands.Covering.KazhdanPatterson.KPJointOrdinaryAsymptotic
import Langlands.Covering.KazhdanPatterson.KPRankTwoScalarPeriods

/-! # Linearity of joint ordinary periods in the archimedean test -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory Langlands.TraceFormula Langlands.Global Langlands.QuotientIntegration KTheory
open KPTraceCoverData Global.GeneralLinearGroupPoints GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open scoped CompactlySupported NNReal Classical
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

section Diagonal
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
    [MeasurableSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)]
    (ν : Measure (LeftQuotient Γ)) [IsFiniteMeasure ν]
local notation "D" => twistedKernelDiagonal Γ (MonoidHom.id G) (fun _ h => h)

private theorem diagonal_combo {S : Set (LeftQuotient Γ)} (hS : IsCompact S)
    (f g : C_c(G, ℂ)) {k : G → ℂ} (c : ℂ) (hk : ∀ y, k y = f y + c * g y) :
    (∫ x in S, D k x ∂ν) = (∫ x in S, D f x ∂ν) + c * ∫ x in S, D g x ∂ν := by
  have hi (u : C_c(G, ℂ)) : IntegrableOn (D u) S ν := by
    have hc : Continuous (D u) := by
      apply (leftQuotient_isOpenQuotientMap Γ).isQuotientMap.continuous_iff.mpr
      exact (continuous_uncurry_twistedKernel Γ (MonoidHom.id G) continuous_id u).comp
        (continuous_id.prodMk continuous_id)
    exact hc.continuousOn.integrableOn_compact hS
  rw [← integral_const_mul, ← integral_add (hi f) ((hi g).const_mul c)]
  apply integral_congr_ae
  filter_upwards with x
  obtain ⟨y,rfl⟩ := Quotient.exists_rep x
  have hs (u : C_c(G, ℂ)) : Summable (fun γ : Γ => u (y⁻¹ * γ.val * y)) :=
    summable_of_hasFiniteSupport (hasFiniteSupport_twistedKernel_terms Γ (MonoidHom.id G) continuous_id u y y)
  simp only [twistedKernelDiagonal_mk, twistedKernel, MonoidHom.id_apply, hk]
  rw [← tsum_mul_left, (hs f).tsum_add ((hs g).mul_left c)]

end Diagonal

variable {F : Type} [Field F] [NumberField F]
local notation "N" => AdelicGL.determinantNormOne F (1+1)
local notation "Δ" => adelicDeterminantNormOneRational F (1+1)
local notation "A" => (∀ v : NumberField.InfinitePlace F, GeneralLinear 2 (placeCompletion F (.inr v))) → ℂ
local notation "P" => ∀ v : FinitePlace F, GeneralLinear 2 (placeCompletion F (.inl v)) → ℂ
local notation "e" => kpTraceNormSplit (K := F) (Nat.succ_ne_zero 1)
private local instance : T2Space (N) := (normOneAdelicHomeomorph F 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : DiscreteTopology (Δ) := kpTraceNormOneRational_discrete F 2
private local instance : MeasurableSpace (LeftQuotient Δ) := borel _
private local instance : BorelSpace (LeftQuotient Δ) := ⟨rfl⟩
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
variable (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]

section Split
variable {a : (∀ v : NumberField.InfinitePlace F, GeneralLinear 2 (placeCompletion F (.inr v))) → ℂ}
    {f : ∀ v : FinitePlace F, GeneralLinear 2 (placeCompletion F (.inl v)) → ℂ}
    (ha : Continuous (kpJointFullLinearTest a f)) (hA : HasCompactSupport (kpJointFullLinearTest a f))

/-- The ordinary joint test as a compactly supported function on the norm-one group. -/
def ordinaryJointKernel : C_c(↥N, ℂ) :=
  compactIntegralFullFactor ℝ≥0ˣ α
    ⟨⟨_,ha.comp (e).continuous⟩, hA.comp_homeomorph (e).toHomeomorph⟩

theorem ordinaryJointKernel_eq :
    ⇑(ordinaryJointKernel α ha hA) = kpJointLinearTest (kpJointSplitSource α a) f := by
  funext y
  rw [kpJointLinearTest_splitSource]
  change (∫ t, kpJointFullLinearTest a f (e (t,y)) ∂α) = _
  simp_rw [kpJointFullLinearTest_split]

include ha hA in
private theorem split_integrable (y : N) :
    Integrable (fun t => kpJointFullLinearTest a f (e (t,y))) α := by
  apply ((ha.comp (e).continuous).comp (Continuous.prodMk_left y)).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    ((hA.comp_homeomorph (e).toHomeomorph).isCompact.image continuous_fst)
  intro t ht
  exact ⟨(t,y), subset_tsupport _ ht, rfl⟩

end Split

variable [LocallyCompactSpace (AdelicGL.determinantNormOne F (1+1))] (V : Finset (FinitePlace F))
local notation "Words" => List ({v : FinitePlace F // v ∉ V} × ℕ × ℤ)

/-- The two ordinary presentations can use the same finite word and the same compact cutoff. -/
theorem ordinaryJointPeriod_combo (C : ℝ → Set (LeftQuotient Δ)) (hC : ∀ R, IsCompact (C R))
    (a b : A) (f : P) (c d : ℂ) (R : ℝ) (l : Words)
    (ha : Continuous (kpJointFullLinearTest a (kpJointWordLinear (tameLetters l) f)))
    (hA : HasCompactSupport (kpJointFullLinearTest a (kpJointWordLinear (tameLetters l) f)))
    (hb : Continuous (kpJointFullLinearTest b (kpJointWordLinear (tameLetters l) f)))
    (hB : HasCompactSupport (kpJointFullLinearTest b (kpJointWordLinear (tameLetters l) f))) :
    ordinaryJointPeriod α V C (fun x => a x + c * b x) f d R l =
      ordinaryJointPeriod α V C a f d R l + c * ordinaryJointPeriod α V C b f d R l := by
  have := finite_ordinaryPeriodMeasure F
  let w := kpJointWordLinear (tameLetters l) f
  have hk (y : N) : kpJointLinearTest (kpJointSplitSource α (fun x => a x + c * b x)) w y =
      ordinaryJointKernel α ha hA y + c * ordinaryJointKernel α hb hB y := by
    rw [← kpJointFullLinearTest_normalized]
    simp only [kpTraceNormalizedSplit, kpTraceSplitAverage, ContinuousMulEquiv.symm_symm, inv_one, one_mul]
    have he (t : ℝ≥0ˣ) : kpJointFullLinearTest (fun x => a x + c * b x) w (e (t,y)) =
        kpJointFullLinearTest a w (e (t,y)) + c * kpJointFullLinearTest b w (e (t,y)) := by
      simp only [kpJointFullLinearTest, add_mul, mul_assoc]
    simp_rw [he]
    rw [integral_add (split_integrable α ha hA y) ((split_integrable α hb hB y).const_mul c), integral_const_mul]
    rfl
  unfold ordinaryJointPeriod
  rw [diagonal_combo Δ (ordinaryPeriodMeasure F 1) (hC R) _ _ c hk,
    ordinaryJointKernel_eq, ordinaryJointKernel_eq]
  ring

end Langlands.KazhdanPatterson.RankTwoMoments
