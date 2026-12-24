import Langlands.Covering.KazhdanPatterson.KPJointSplitOrbital

/-! # Periodization on the norm-one split torus -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open Langlands.Global Langlands.Global.GeneralLinearGroupPoints Langlands.TraceFormula
open scoped Pointwise Classical CompactlySupported
open Langlands.QuotientIntegration Langlands.Global.AdelicBlockDeterminantCharacter
open scoped NNReal _root_.Matrix
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
variable (F : Type) [Field F] [NumberField F]
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Z" => ordinaryDiagonal F
private local instance : T2Space (N) := (normOneAdelicHomeomorph F 2).symm.toHomeomorph.isEmbedding.t2Space
local notation "Δ" => adelicDeterminantNormOneRational F 2
local notation "Λ" => Subgroup.subgroupOf Δ Z
local notation "Q" => LeftQuotient Λ
local notation "π" => leftQuotientMap Λ
local notation "D" => rationalDiagonal F
local notation "R" => Fin 2 → Fˣ
private local instance : DiscreteTopology (Δ) := kpTraceNormOneRational_discrete F 2
private local instance : DiscreteTopology (Λ) := discreteTopology_subgroupOf Δ Z
private local instance : T2Space (Z) := (Topology.IsEmbedding.subtypeVal (p := fun x : N => x ∈ Z)).t2Space
private local instance : T1Space (Z) := T2Space.t1Space
private local instance : T2Space (Q) := leftQuotient_t2Space Λ Subgroup.isClosed_of_discreteTopology
private local instance : R1Space (Q) := T2Space.r1Space

theorem rationalDiagonal_injective : Function.Injective (D) := by
  intro s t h
  have hd := congrArg (diagonalIdeles F) h
  rw [diagonalIdeles_rational, diagonalIdeles_rational] at hd
  funext i
  exact Units.ext (NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers F) F
    (congrArg Units.val (congrFun hd i)))

/-- Ordered pairs index the rational subgroup of the determinant norm-one torus. -/
def rationalDiagonalEquiv : (R) ≃ (↥Λ) :=
  Equiv.ofBijective (fun s => ⟨D s,rationalDiagonal_mem F s⟩) (by
    refine ⟨fun _ _ h => rationalDiagonal_injective F (congrArg Subtype.val h), fun x => ?_⟩
    obtain ⟨s,hs⟩ := (mem_rationalDiagonal_iff F x.val).mp x.property
    exact ⟨s,Subtype.ext hs⟩)

variable [LocallyCompactSpace (AdelicGL.determinantNormOne F 2)]
private local instance : LocallyCompactSpace (Z) := (isClosed_splitTorus F).locallyCompactSpace
local notation "e" => ContinuousMulEquiv.refl (↥Z)

/-- Sum the translates of a compact test over the rational torus. -/
def splitPeriodization (u : C_c(↥Z, ℂ)) : C_c(Q, ℂ) where
  toFun := twistedQuotientKernel Λ (e) (fun _ h => h) u (π 1)
  continuous_toFun := (continuous_uncurry_twistedQuotientKernel Λ (e) continuous_id
    (fun _ h => h) u).comp ((show Continuous (fun _ : Q => π 1) from continuous_const).prodMk continuous_id)
  hasCompactSupport' := by
    have hc := (u.hasCompactSupport.isCompact.image (continuous_const_mul (1 : Z))).image
      (e).symm.continuous
    refine HasCompactSupport.of_support_subset_isCompact (hc.image
      (leftQuotient_isOpenQuotientMap Λ).continuous) fun q hq => ?_
    exact of_not_not fun h => hq (twistedQuotientKernel_mk_eq_zero Λ (e) (fun _ => Iff.rfl) u 1 q h)

theorem splitPeriodization_mk (u : C_c(↥Z, ℂ)) (z : Z) :
    splitPeriodization F u (π z) = ∑' s : R, u (D s * z) := by
  change twistedQuotientKernel Λ (e) (fun _ h => h) u (Quotient.mk _ 1) (Quotient.mk _ z) = _
  rw [twistedQuotientKernel_mk, twistedKernel, ← (rationalDiagonalEquiv F).tsum_eq]
  simp only [inv_one, one_mul]
  rfl

omit [LocallyCompactSpace (N)] in
theorem finite_rationalDiagonal_support (u : C_c(↥Z, ℂ)) (z : Z) :
    Function.HasFiniteSupport (fun s : R => u (D s * z)) := by
  have h := hasFiniteSupport_twistedKernel_terms Λ (e) continuous_id u 1 z
  simp only [inv_one, one_mul] at h
  exact Set.Finite.preimage (rationalDiagonalEquiv F).injective.injOn h

omit [NumberField F] in
private theorem constant_iff (s : R) : ¬Function.Injective s ↔ ∃ a, (fun _ => a) = s := by
  constructor
  · intro hs
    refine ⟨s 0,?_⟩
    funext i
    fin_cases i
    · rfl
    by_contra hn
    apply hs
    intro j k hjk
    fin_cases j <;> fin_cases k
    · rfl
    · exact (hn hjk).elim
    · exact (hn hjk.symm).elim
    · rfl
  · rintro ⟨a,rfl⟩ hi
    exact (by decide : (0 : Fin 2) ≠ 1) (hi rfl)

private def scalarEquiv : Fˣ ≃ (↥({s : R | Function.Injective s}ᶜ : Set (R))) :=
  Equiv.ofBijective (fun a => ⟨fun _ => a, (constant_iff F _).mpr ⟨a,rfl⟩⟩) (by
    refine ⟨fun _ _ h => congrFun (congrArg Subtype.val h) 0,fun s => ?_⟩
    obtain ⟨a,ha⟩ := (constant_iff F s.val).mp s.property
    exact ⟨a,Subtype.ext ha⟩)

theorem splitPeriodization_one (u : C_c(↥Z, ℂ)) :
    splitPeriodization F u (π 1) = (∑' s : RegularSplitPair F, u (D s.val)) +
      ∑' a : Fˣ, u (D (fun _ => a)) := by
  have h := finite_rationalDiagonal_support F u 1
  simp only [mul_one] at h
  rw [splitPeriodization_mk]
  simp only [mul_one]
  rw [← (summable_of_hasFiniteSupport h).tsum_subtype_add_tsum_subtype_compl
    {s : R | Function.Injective s}, ← (scalarEquiv F).tsum_eq]
  rfl

end Langlands.KazhdanPatterson.RankTwoMoments
