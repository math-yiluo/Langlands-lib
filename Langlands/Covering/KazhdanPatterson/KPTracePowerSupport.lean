import Langlands.Covering.KazhdanPatterson.KPTraceCompactRemoval
import Langlands.Covering.KazhdanPatterson.KPTraceSplitCenterCompact

/-! # Elliptic powers in rational support after paired local removal -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory QuotientIntegration Global TraceFormula JacquetLanglands BaseChange Filter
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace

variable {K : Type} [Field K] {r n : ℕ}

section Central
variable {G : Type*} [Group G] {σ : RationalGL K r →* G}

/-- A rational orbit meeting the test up to any central translate has
regular elliptic `n`-th power. -/
def kpTracePowerSupport (σ : RationalGL K r →* G) (n : ℕ) (f : G → ℂ) : Prop :=
  ∀ (x : RationalGL K r) (z : Subgroup.center G) (a : G),
    f (z.val * (a⁻¹ * σ x * a)) ≠ 0 → IsRegularElliptic (x ^ n)

variable [TopologicalSpace G] [MeasurableSpace G] {Γ : Subgroup G} {s : KPTraceCentralTest Γ}

theorem kpTracePowerSupport.cut (h : kpTracePowerSupport σ n s.f) :
    kpTraceRationalSupport σ s.cut := by
  rintro x ⟨g,hg⟩
  by_contra he
  apply hg
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun z => mul_eq_zero_of_right _ (mul_eq_zero_of_left ?_ _)
  by_contra hz
  have hx := h x z g hz
  exact he (kpTrace_elliptic_of_commute hx (kpRegular_of_regular_pow hx.1)
    ((Commute.refl x).pow_left n))

theorem kpTracePowerSupport.full_zero (h : kpTracePowerSupport σ n s.f)
    {x : RationalGL K r} (hx : ¬ IsRegularElliptic (x ^ n)) (a : G) :
    s.full (a⁻¹ * σ x * a) = 0 := by
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun z => mul_eq_zero_of_left ?_ _
  by_contra hz
  exact hx (h x z a hz)


theorem kpTracePowerSupport.orbital_zero (h : kpTracePowerSupport σ n s.f)
    {x : RationalGL K r} (hx : ¬ IsRegularElliptic (x ^ n))
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) (σ x)))) :
    orbitalIntegral (σ x) ν s.full = 0 := by
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun q => ?_
  induction q using Quotient.inductionOn with
  | h a => exact h.full_zero hx a
end Central
variable [NumberField K]

local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "X" => RationalGL K (r+1)

private theorem projected_power {G : Type*} [Group G] (p : G →* H)
    (hp : Function.Surjective p) (σ : X →* G) (hσ : ∀ x, (p (σ x)).val = AdelicGL.rational K (r+1) x)
    (x : X) (z : Subgroup.center G) (a : G) (d : ℕ) :
    ∃ b : Ideles K, (p (z.val * (a⁻¹ * σ x * a))).val ^ d =
      AdelicGL.scalar K (r+1) b * ((p a).val⁻¹ * AdelicGL.rational K (r+1) (x ^ d) * (p a).val) := by
  have hc : p z.val ∈ Subgroup.center H := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    obtain ⟨g,rfl⟩ := hp g
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp z.property]
  obtain ⟨t,_,ht⟩ := kpTrace_normOne_center_scalar (Nat.succ_ne_zero r) _ hc
  refine ⟨t ^ d,?_⟩
  have hcomm : Commute (p z.val) (p (a⁻¹ * σ x * a)) :=
    (Subgroup.mem_center_iff.mp hc _).symm
  have he : (a⁻¹ * σ x * a) ^ d = a⁻¹ * σ x ^ d * a := by
    simpa only [inv_inv] using (conj_pow (a := a⁻¹) (b := σ x) (i := d))
  rw [map_mul, ← Subgroup.coe_pow, hcomm.mul_pow, ← map_pow p (a⁻¹ * σ x * a), he, map_mul, map_mul, map_inv,
    ← map_pow σ, Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_mul, Subgroup.coe_mul,
    Subgroup.coe_inv, hσ, map_pow (AdelicGL.scalar K (r+1)), ht]

open GlobalClassFieldTheory.Reciprocity
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- The compact supports are taken before the removal. At a regular place the
linear power and the covering projection must be regular semisimple. -/
def KPTracePowerSupportStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r n : ℕ) [NeZero n] (c : ℤ)
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ (r+1) c)
    (v : Global.FinitePlace K) (q : C.Component v) (w : Global.FinitePlace K)
    (M : Type) [Group M] [TopologicalSpace M] (p : M →* AdelicGL.determinantNormOne K (r+1)),
    Continuous p → Function.Surjective p → ∀ σ : RationalGL K (r+1) →* M,
    (∀ x, (p (σ x)).val = AdelicGL.rational K (r+1) x) →
    ∀ (F : AdelicGL.determinantNormOne K (r+1) → ℂ) (Y : M → ℂ),
    HasCompactSupport F → HasCompactSupport Y →
    (∀ g, F g ≠ 0 → IsRegularSemisimple ((kpAdelicGLEval (r+1) (.inl w) g.val) ^ n)) →
    (∀ g, Y g ≠ 0 → IsRegularSemisimple (kpAdelicGLEval (r+1) (.inl w) (p g).val)) →
    ∃ U : Set (C.tracePlace q).Lin, (C.tracePlace q).Removal U ∧
      ∀ (F' : AdelicGL.determinantNormOne K (r+1) → ℂ) (Y' : M → ℂ),
        (∀ g, F' g ≠ 0 → F g ≠ 0 ∧ (kpAdelicGLEval (r+1) (.inl v) g.val) ^ n ∉ U) →
        (∀ g, Y' g ≠ 0 → Y g ≠ 0 ∧ kpAdelicGLEval (r+1) (.inl v) (p g).val ∉ U) →
        kpTracePowerSupport (kpTraceNormOneEmbedding K (r+1)) n F' ∧ kpTracePowerSupport σ 1 Y'

set_option maxHeartbeats 800000 in
theorem kpTracePowerSupport_pair : KPTracePowerSupportStatement := by
  intro K _ _ r n _ c hζ C v q w M _ _ p hp hs σ hσ F Y hF hY hr ht
  let i := fun g : ↥(AdelicGL.determinantNormOne K (r+1)) => g.val ^ n
  let j := fun g : M => (p g).val
  have hi : Continuous i := continuous_subtype_val.pow n
  have hj : Continuous j := continuous_subtype_val.comp hp
  obtain ⟨U,h,hU⟩ := kpTraceCompactRemoval K r n c hζ C v q _ ((hF.image hi).union (hY.image hj))
  refine ⟨U,h,?_⟩
  intro F' Y' hf hy
  constructor
  · intro x z a hg
    let g := z.val * (a⁻¹ * kpTraceNormOneEmbedding K (r+1) x * a)
    obtain ⟨hg',hn⟩ := hf g hg
    obtain ⟨b,hb⟩ := projected_power (MonoidHom.id _) Function.surjective_id
      (kpTraceNormOneEmbedding K (r+1)) (fun _ => rfl) x z a n
    change g.val ^ n = AdelicGL.scalar K (r+1) b * (a.val⁻¹ * _ * a.val) at hb
    apply hU (x ^ n) b a.val
    · exact Or.inl ⟨g,subset_tsupport F hg',hb⟩
    · refine ⟨w,?_⟩
      rw [← hb, map_pow]
      exact hr g hg'
    · rw [← hb, map_pow]; exact hn
  · intro x z a hg
    let g := z.val * (a⁻¹ * σ x * a)
    obtain ⟨hg',hn⟩ := hy g hg
    obtain ⟨b,hb⟩ := projected_power p hs σ hσ x z a 1
    rw [pow_one] at hb
    apply hU (x ^ 1) b (p a).val
    · exact Or.inr ⟨g,subset_tsupport Y hg',hb⟩
    · refine ⟨w,?_⟩
      rw [← hb]; exact ht g hg'
    · rw [← hb]; exact hn

end Langlands.KazhdanPatterson
