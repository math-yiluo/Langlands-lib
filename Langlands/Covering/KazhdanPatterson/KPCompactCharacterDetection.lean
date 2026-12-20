import Langlands.Covering.KazhdanPatterson.KPCompactCharacterTrace
import Langlands.Covering.KazhdanPatterson.KPAffineCoverTest

/-! # Positivity detected by a translated compact character -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open MeasureTheory HarmonicAnalysis Hecke NormalizedTwoCocycle.Extension
open scoped ComplexOrder
attribute [local instance] trivialCoefficientAction

/-- Pulling back along the covering map and restricting to an open compact subgroup
keeps the character test on the intersection with the inverse image. -/
theorem kpAffinePullback.character_inter {F : Type} [Field F] [TopologicalSpace F]
    {m : ℕ} {A : Type*} [CommGroup A] {σ : CentralTwoCocycle (GeneralLinear (m+1) F) A}
    [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension]
    (S : Subgroup σ.Extension) (ho : IsOpen (S : Set σ.Extension))
    (hc : IsCompact (S : Set σ.Extension)) (hp : Continuous (projection σ))
    {H : Subgroup (GeneralLinear (m+1) F)} (hH : IsOpen (H : Set (GeneralLinear (m+1) F)))
    {f : SchwartzBruhat (GeneralLinear (m+1) F)} (hf : IsKPCharacterTest H f) :
    let J := S ⊓ H.comap (projection σ)
    IsOpen (J : Set σ.Extension) ∧ IsCompact (J : Set σ.Extension) ∧
      IsKPCharacterTest J (kpAffinePullback S ho hc hp f) := by
  intro J
  have hj : IsOpen (J : Set σ.Extension) := ho.inter (hH.preimage hp)
  refine ⟨hj,hc.of_isClosed_subset (J.isClosed_of_isOpen hj) (fun _ hx => hx.1),?_,?_,?_⟩
  · rw [of_mem S.one_mem,map_one,hf.1]
  · intro x hx
    by_cases h : x ∈ S
    · rw [of_mem h,hf.2.1 _ (fun he => hx ⟨h,he⟩)]
    · exact of_notMem h f
  · intro g hg x
    by_cases h : x ∈ S
    · rw [of_mem (S.mul_mem hg.1 h), of_mem hg.1, of_mem h, map_mul, hf.2.2 _ hg.2]
    · rw [of_notMem (show g * x ∉ S from fun he => h ((S.mul_mem_cancel_left hg.1).mp he)),
        of_notMem h,mul_zero]

def KPCompactCharacterDetectionStatement : Prop :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] (μ : Measure G) [μ.IsHaarMeasure] (H : Subgroup G),
    IsOpen (H : Set G) → IsCompact (H : Set G) →
    ∀ (f : SchwartzBruhat G), IsKPCharacterTest H f →
    ∀ {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (ha : IsAdmissible ρ),
      0 ≤ Character.distribution μ ρ ha f ∧
      ∀ q : G, Character.distribution μ ρ ha (TestFunction.leftTranslate q f) ≠ 0 →
        0 < Character.distribution μ ρ ha f

theorem kpCompactCharacterDetection : KPCompactCharacterDetectionStatement := by
  intro G _ _ _ _ _ _ _ _ μ _ H ho hc f hf V _ _ ρ ha
  obtain ⟨hfin,ht,_⟩ := kpCompactCharacterTrace μ H ho hc f hf ρ ha
  let S := kpTestEigenspace ρ H f
  have hμ : 0 < μ.real (H : Set G) := ENNReal.toReal_pos
    (ho.measure_ne_zero μ ⟨1,H.one_mem⟩) hc.measure_lt_top.ne
  rw [ht,← Complex.ofReal_natCast,← Complex.ofReal_mul]
  refine ⟨Complex.zero_le_real.mpr (mul_nonneg hμ.le (Nat.cast_nonneg _)),?_⟩
  intro q hq
  apply Complex.zero_lt_real.mpr
  apply mul_pos hμ
  apply Nat.cast_pos.mpr
  apply Module.finrank_pos_iff.mpr
  by_contra h
  have : Subsingleton S := not_nontrivial_iff_subsingleton.mp h
  apply hq
  have hz : Character.finiteRankIntegratedAction μ ρ ha (TestFunction.leftTranslate q f) = 0 := by
    apply Subtype.ext
    ext v
    change integratedAction μ ρ ha.1 (TestFunction.leftTranslate q f) v = 0
    have hv : integratedAction μ ρ ha.1 f v ∈ S := hf.range_le μ ha.1 ⟨v,rfl⟩
    have he : integratedAction μ ρ ha.1 f v = 0 :=
      congrArg Subtype.val (Subsingleton.elim (⟨_,hv⟩ : S) 0)
    rw [integratedAction_leftTranslate,he,map_zero]
  rw [Character.distribution_apply,hz,map_zero]

#check KPCompactCharacterDetectionStatement
end Langlands.KazhdanPatterson
