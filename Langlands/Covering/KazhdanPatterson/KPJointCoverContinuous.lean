import Langlands.Covering.KazhdanPatterson.KPJointCoverCell
import Langlands.Covering.KazhdanPatterson.KPTraceDiscreteRange

/-! # Restriction of complementary periods to the genuine continuous spectrum -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported NNReal
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula GeneralLinearGroupPoints
  Langlands.QuotientIntegration JacquetLanglands KTheory RankTwoMoments
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ (1+1) 0)
local notation "D" => C.datum
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D
local notation "hr" => Nat.succ_ne_zero 1
local notation "σ" => C.rationalLift
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "N" => AdelicGL.determinantNormOne K (1+1)
local notation "Δ" => adelicDeterminantNormOneRational K (1+1)
local notation "X" => LeftQuotient Γ
local notation "Y" => LeftQuotient Δ
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin (1+1)) (CommRingCat.of K)
local notation "δ₀" => Measure.map (normOneAdelicHomeomorph K (1+1))
  (Measure.haar : Measure (normOneSubgroup K G))

private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
private local instance : T2Space M := kpSplitCentreQuotient_t2Space D C.levels C.proj hr
  (fun b => Subtype.ext b.property)
private local instance : LocallyCompactSpace M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).2
private local instance : DiscreteTopology Γ := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj hr
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (1+1)) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin (1+1)) _
private local instance : MeasurableSpace Y := borel _
private local instance : BorelSpace Y := ⟨rfl⟩
open Langlands.Analysis.OperatorIdeals
private local instance : SecondCountableTopology M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).1
private local instance : MeasurableSpace X := borel _
private local instance : BorelSpace X := ⟨rfl⟩
variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
    (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)
local notation "H" => Lp ℂ 2 δ
local notation "R" => kpSplitCentreQuotientAction D δ hδ

open Langlands.Analysis Langlands.HarmonicAnalysis Filter
open NormalizedTwoCocycle.Extension (inl)
open scoped _root_.InnerProductSpace _root_.Topology
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "π" => kpL2RightAction δ hδ
local notation "P" => C.jointCoverBase hδ
local notation "S" => discretePart π
local instance : CompleteSpace P := (C.jointCoverBase_closed hδ).completeSpace_coe
local instance : CompleteSpace S :=
  (show IsClosed (S : Set H) from Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The genuine part of the orthogonal complement of the full discrete spectrum. -/
def jointCoverContinuous : Submodule ℂ H := (S)ᗮ ⊓ kpGenuineL2 δ hδ C.ε.val

local notation "Q" => C.jointCoverContinuous hδ

theorem jointCoverContinuous_closed : IsClosed (Q : Set H) := by
  have he : IsClosed (kpGenuineL2 δ hδ C.ε.val : Set H) := by
    change IsClosed {x : H | ∀ a, kpL2RightTranslate δ hδ (inl (D).cocycle a) x = (C.ε.val a : ℂ) • x}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_eq (kpL2RightTranslate δ hδ _).continuous
      (continuous_id.const_smul (C.ε.val a : ℂ))
  exact (S).isClosed_orthogonal.inter he

local instance : CompleteSpace Q := (C.jointCoverContinuous_closed hδ).completeSpace_coe

theorem jointCoverContinuous_map (g : E) : ∀ x ∈ Q, π g x ∈ Q := by
  intro x hx
  have hn (b) (y : H) : ‖π b y‖ = ‖y‖ := (kpL2RightTranslate δ hδ b).norm_map y
  refine ⟨orthogonal_invariant hn (discretePart_invariant π hn) g x hx.1, fun a => ?_⟩
  have he := Subgroup.mem_center_iff.mp ((D).cocycle.inl_mem_center a) g
  rw [← Module.End.mul_apply, ← map_mul, ← he, map_mul, Module.End.mul_apply, hx.2 a, map_smul]

/-- On genuine vectors the two complementary projections agree, because the
full discrete projection commutes with the coefficient group. -/
theorem jointCoverContinuous_projection {y : H} (hy : y ∈ kpGenuineL2 δ hδ C.ε.val) :
    ((P)ᗮ).starProjection y = (Q).starProjection y := by
  have hn (b) (x : H) : ‖π b x‖ = ‖x‖ := (kpL2RightTranslate δ hδ b).norm_map x
  have hg : (S).starProjection y ∈ kpGenuineL2 δ hδ C.ε.val := by
    intro a
    rw [← starProjection_map_comm π hn (discretePart_invariant π hn), hy a, map_smul]
  have hp : (P).starProjection y = (S).starProjection y :=
    Submodule.eq_starProjection_of_mem_orthogonal ⟨(S).starProjection_apply_mem y,hg⟩
      (Submodule.orthogonal_le (show P ≤ S from inf_le_left) ((S).sub_starProjection_mem_orthogonal y))
  rw [Submodule.starProjection_orthogonal_val, hp]
  symm
  refine Submodule.eq_starProjection_of_mem_orthogonal' ?_ ?_ (sub_add_cancel y ((S).starProjection y)).symm
  · exact ⟨(S).sub_starProjection_mem_orthogonal y, (kpGenuineL2 δ hδ C.ε.val).sub_mem hy hg⟩
  · exact Submodule.orthogonal_le (show Q ≤ (S)ᗮ from inf_le_left)
      ((S).le_orthogonal_orthogonal ((S).starProjection_apply_mem y))

variable [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
variable {C hδ} {β : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)}
    {f : (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum) → ℂ}
    {J : Lp ℂ 2 δ →L[ℂ] Lp ℂ 2 δ}

theorem jointCoverIntegral_commutes (hJ : ∀ v, J v = ∫ g, f g • R g v ∂β) :
    CommutesWithInvariantProjections π J := by
  have hn (g) (y : H) : ‖π g y‖ = ‖y‖ := (kpL2RightTranslate δ hδ g).norm_map y
  apply commutesWithInvariantProjections_integral hn β (fun g : M => Quotient.out g) f
  intro y
  rw [hJ]
  apply integral_congr_ae
  refine Eventually.of_forall fun g => ?_
  have he : π (Quotient.out g) = R g := by
    change R (Quotient.mk _ (Quotient.out g)) = _
    rw [Quotient.out_eq]
  simp only [he]

variable [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]

theorem jointCoverIntegral_genuine [β.IsHaarMeasure]
    (hf : kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε f)
    (hJ : ∀ v, J v = ∫ g, f g • R g v ∂β) (x : H) : J x ∈ kpGenuineL2 δ hδ C.ε.val := by
  intro a
  let z := q (inl (D).cocycle a)
  change kpL2RightTranslate δ hδ (inl (D).cocycle a) (J x) = (C.ε.val a : ℂ) • J x
  rw [hJ, ← LinearIsometry.integral_comp_comm, ← integral_smul]
  refine Eq.trans ?_ (integral_mul_left_eq_self (fun g => (C.ε.val a : ℂ) • (f g • R g x)) z)
  apply integral_congr_ae
  refine Eventually.of_forall fun g => ?_
  have ha : f (z * g) = (((C.ε.val a)⁻¹ : ℂˣ) : ℂ) * f g := hf a g
  change R z (f g • R g x) = (C.ε.val a : ℂ) • (f (z * g) • R (z * g) x)
  rw [map_smul, ha, map_mul, Module.End.mul_apply, smul_smul, ← mul_assoc, Units.mul_inv, one_mul]

/-- Restricting an anti-genuine convolution to the complement of the genuine
discrete subspace amounts to projecting the input onto genuine continuous vectors. -/
theorem jointCoverIntegral_continuous [β.IsHaarMeasure]
    (hf : kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε f)
    (hJ : ∀ v, J v = ∫ g, f g • R g v ∂β) :
    J * ((P)ᗮ).starProjection = J * (Q).starProjection := by
  have hn (g) (y : H) : ‖π g y‖ = ‖y‖ := (kpL2RightTranslate δ hδ g).norm_map y
  have hc := jointCoverIntegral_commutes hJ
  change J ∘L ((P)ᗮ).starProjection = J ∘L (Q).starProjection
  rw [← hc _ (orthogonal_invariant hn (C.jointCoverBase_map hδ)), ← hc _ (C.jointCoverContinuous_map hδ)]
  exact ContinuousLinearMap.ext fun x => C.jointCoverContinuous_projection hδ (jointCoverIntegral_genuine hf hJ x)

namespace CoverPeriodModel
variable (A : C.CoverPeriodModel hδ β) [IsFiniteMeasure A.volume]
    (b : PeriodCells (LeftQuotient (kpSplitCentreRationalSubgroup C.datum C.rationalLift)))
local notation "U" => A.unitary
local notation "τ" => A.volume

/-- A left factor may be arbitrary, in particular a word of tame operators. -/
theorem cellRemainder_eq_continuous [β.IsHaarMeasure]
    (hf : kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε f)
    (hJ : ∀ v, J v = ∫ g, f g • R g v ∂β) (T : H →L[ℂ] H) (B : Set Y) :
    A.cellRemainder b (T * J) B = ∫ x in C.periodProjection ⁻¹' B,
      b.diagonal (isometryConj (U).symm (T * J * (Q).starProjection)) x ∂τ := by
  rw [cellRemainder, mul_assoc, jointCoverIntegral_continuous hf hJ, mul_assoc]

variable [IsFiniteMeasure δ] {V : Finset (FinitePlace K)}
    {hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n}
local notation "Words" => List ({v // v ∉ V} × ℕ × ℤ)
local notation "W" => fun l : Words => C.jointTameOperator hδ hv (tameLetters l)
variable [MeasurableSpace (AdelicGL.determinantNormOne K (1+1))]
    [BorelSpace (AdelicGL.determinantNormOne K (1+1))]
    [LocallyCompactSpace (AdelicGL.determinantNormOne K (1+1))]
    [SecondCountableTopology (AdelicGL.determinantNormOne K (1+1))]

/-- With an anti-genuine base test, an expansion of just the genuine continuous
cell integrals suffices for the covering asymptotic. -/
theorem spectralAsymptotic_of_continuous (hβ : C.ProjectionMeasure (δ₀) β)
    {B : ℝ → Set Y} (hm : ∀ i, MeasurableSet (B i)) (hb : ∀ i, IsCompact (B i))
    (ho : Tendsto (fun i => ordinaryPeriodMeasure K 1 (B i)ᶜ) atTop (𝓝 0))
    {k : Words → M → ℂ} {z : ℂ} {t : Words → ℂ}
    (hp : C.JointCoverPresentation hδ V hv β k z t)
    (hf : kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε (k []))
    (h0 : ∀ v, J v = ∫ g, k [] g • R g v ∂β)
    (he : SpectralAsymptotic V 0 (fun i l => (jointMomentScale V l * z) *
      ∫ x in C.periodProjection ⁻¹' (B i),
        b.diagonal (isometryConj (U).symm ((W) l * J * (Q).starProjection)) x ∂τ)) :
    SpectralAsymptotic V t (fun i l => (jointMomentScale V l * z) * C.coveringPeriod (k l) (B i)) := by
  have : β.IsHaarMeasure := hβ.1
  apply A.spectralAsymptotic_of_cells b hβ hm hb ho hp h0
  simp_rw [A.cellRemainder_eq_continuous b hf h0]
  exact he

end CoverPeriodModel
end Langlands.KazhdanPatterson.KPTraceCoverData
