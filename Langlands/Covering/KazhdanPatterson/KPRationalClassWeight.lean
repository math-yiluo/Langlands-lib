import Langlands.Covering.KazhdanPatterson.KPCentralClassDifference

/-! # Extending class values to anti-genuine orbital weights -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace Langlands.KazhdanPatterson
open GeneralLinear (BlockShape)
open HarmonicAnalysis.Distribution Global KPLeviClass
open scoped Classical
attribute [local instance] trivialCoefficientAction

namespace KPGenuineOrbitFamily
variable {A G E ι : Type*} [CommGroup A] [Group G] [Group E] [TopologicalSpace E]
  {p : E →* G} {κ : A →* E} {γ : ι → E} (D : KPGenuineOrbitFamily p κ γ)

include D in
/-- Arbitrary scalar values on a separated family of good orbits have a
conjugation-invariant anti-genuine extension, zero off the central translates. -/
theorem exists_weight (hc : ∀ a, κ a ∈ Subgroup.center E) (ε : A →* ℂˣ) (w : ι → ℂ) :
    ∃ W : E → ℂ, IsAntiGenuine κ ε W ∧ (∀ u x, W (u * x * u⁻¹) = W x) ∧
      (∀ i, W (γ i) = w i) ∧ ∀ x, W x ≠ 0 → ∃ i, IsConj (p (γ i)) (p x) := by
  let L (x : E) (t : ι × A) := ∃ y, x = κ t.2 * (y⁻¹ * γ t.1 * y)
  let W (x : E) := if h : ∃ t, L x t then
      (((ε h.choose.2)⁻¹ : ℂˣ) : ℂ) * w h.choose.1 else 0
  have he (i : ι) (a : A) (y : E) : W (κ a * (y⁻¹ * γ i * y)) =
      (((ε a)⁻¹ : ℂˣ) : ℂ) * w i := by
    have h : ∃ t, L (κ a * (y⁻¹ * γ i * y)) t := ⟨(i,a), y, rfl⟩
    obtain ⟨z,hz⟩ := h.choose_spec
    obtain ⟨hi,ha⟩ := D.disjoint y z hz
    simp only [W, dite_eq_left h, ← hi, ← ha]
  have hs (x : E) (hx : W x ≠ 0) : ∃ i a y, x = κ a * (y⁻¹ * γ i * y) := by
    by_cases h : ∃ t, L x t
    · obtain ⟨⟨i,a⟩, y, hy⟩ := h
      exact ⟨i,a,y,hy⟩
    · exact (hx (by simp only [W, dite_eq_right h])).elim
  have hconj (u : E) (i : ι) (a : A) (y : E) :
      u * (κ a * (y⁻¹ * γ i * y)) * u⁻¹ = κ a * ((y * u⁻¹)⁻¹ * γ i * (y * u⁻¹)) := by
    rw [← mul_assoc, Subgroup.mem_center_iff.mp (hc a) u]
    group
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro a x
    by_cases h : W x = 0
    · rw [h, mul_zero]
      by_contra hn
      obtain ⟨i,b,y,hy⟩ := hs _ hn
      have hx : x = κ (a⁻¹ * b) * (y⁻¹ * γ i * y) := by
        rw [map_mul, map_inv, mul_assoc, ← hy, inv_mul_cancel_left]
      rw [hx, he] at h
      rw [hy, he, (mul_eq_zero.mp h).resolve_left (Units.ne_zero _), mul_zero] at hn
      exact hn rfl
    · obtain ⟨i,b,y,rfl⟩ := hs _ h
      rw [← mul_assoc, ← map_mul, he, he, map_mul, mul_inv, Units.val_mul, mul_assoc]
  · intro u x
    by_cases h : W x = 0
    · rw [h]
      by_contra hn
      obtain ⟨i,a,y,hy⟩ := hs _ hn
      have hx := congrArg (fun z => u⁻¹ * z * (u⁻¹)⁻¹) hy
      rw [hconj, show u⁻¹ * (u * x * u⁻¹) * (u⁻¹)⁻¹ = x by group] at hx
      rw [hx, he] at h
      exact hn (by rw [hy, he, h])
    · obtain ⟨i,a,y,rfl⟩ := hs _ h
      rw [hconj, he, he]
  · intro i
    simpa using he i 1 1
  · intro x hx
    obtain ⟨i,a,y,rfl⟩ := hs x hx
    refine ⟨i, isConj_iff.mpr ⟨(p y)⁻¹, ?_⟩⟩
    simp only [map_mul, D.kernel, map_inv, inv_inv, one_mul]

end KPGenuineOrbitFamily

variable {K : Type} [Field K] [NumberField K] {r n : ℕ} {c : ℤ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {B : BlockShape r}

/-- A class function supported on rational powers in the Levi. -/
def KPLeviClass.OnPowers (n : ℕ) (F : KPLeviClass B K → ℂ) : Prop :=
  ∀ t, F t ≠ 0 → ∃ x : B.Levi K, KPLeviClass.mk B (x ^ n) = t

namespace KPTraceCoverData
variable (C : KPTraceCoverData hζ r c)
local notation "E" => C.datum.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection C.datum
local notation "R" => C.rationalLift.comp (B.leviEmbedding K)

/-- In one block the support condition alone suffices to realize an orbital
weight on rational classes. No regularity of the extension is required. -/
theorem exists_leviClassValue (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c) (hB : B.length = 1)
    {F : KPLeviClass B K → ℂ} (hf : OnPowers n F) :
    ∃ W : E → ℂ, C.LeviOrbitalWeight B W ∧ C.leviClassValue B W = F := by
  let := C.topology
  let := C.datum.adelicTopology
  choose x hx using fun i : Function.support F => hf i.val i.property
  have hi : Function.Injective (fun i => KPLeviClass.mk B (x i ^ n)) := by
    intro i j h
    exact Subtype.ext ((hx i).symm.trans (h.trans (hx j)))
  have H := C.powerOrbitFamily B hr h1 hB x hi
  obtain ⟨W,ha,hc,he,hs⟩ := H.exists_weight C.datum.cocycle.inl_mem_center C.ε.val
    (fun i => F i.val)
  have hw : C.LeviOrbitalWeight B W := ⟨ha, fun u _ => hc u⟩
  refine ⟨W,hw,?_⟩
  funext t
  by_cases ht : F t = 0
  · rw [ht]
    obtain ⟨y,rfl⟩ := mk_surjective B t
    rw [hw.classValue_mk B C]
    by_contra h
    obtain ⟨i,hi⟩ := hs _ h
    have hp (z : B.Levi K) : p ((R) z) = AdelicGL.rational K r (B.leviEmbedding K z) :=
      WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ C.s C.hs
        C.hcoeff C.hTor _
    change IsConj (p ((R) (x i ^ n))) (p ((R) y)) at hi
    rw [hp, hp, kp_isConj_rational_iff] at hi
    rw [← eq_of_singleBlock B hB hi, hx] at ht
    exact i.property ht
  · let i : Function.support F := ⟨t,ht⟩
    exact (congrArg (C.leviClassValue B W) (hx i).symm).trans
      ((hw.classValue_mk B C _).trans (he i))

variable {C} {S : Set (KTheory.NumberFieldPlace K)} {a b : KPLeviClass B K → ℂ}
local notation "P" => centralPowerIndex B n (Set.univ : Set (KTheory.NumberFieldPlace K))

/-- The full-group discrepancy with a common weight evaluated at power
classes on the linear side. -/
theorem CoefficientDescent.power_difference (D : C.CoefficientDescent B S a b)
    (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c) (hB : B.length = 1)
    (hind : D.SmallerComparison) {F : KPLeviClass B K → ℂ} (hf : OnPowers n F)
    (hs : (Function.support F).Finite) :
    (n : ℂ) * (∑' t, b t * F t) - (∑' t, a t * F (power B n t)) =
      n * ∑' i : P, (b i.val - a (KPLeviClass.mk B i.rep)) * F i.val := by
  obtain ⟨W,hw,hF⟩ := C.exists_leviClassValue hr h1 hB hf
  have he (x : B.Levi K) : W ((R) x) = F (KPLeviClass.mk B x) :=
    (hw.classValue_mk B C x).symm.trans (congrFun hF _)
  have hl : Summable (fun t => a t * F (power B n t)) :=
    summable_of_hasFiniteSupport ((finite_preimage_power B n hs).subset
      (fun _ h => right_ne_zero_of_mul h))
  have hg : Summable (fun t => b t * C.leviClassValue B W t) := by
    rw [hF]
    exact summable_of_hasFiniteSupport (hs.subset fun _ h => right_ne_zero_of_mul h)
  have hm (x : B.Levi K) :
      ∑' u : Fin B.length → rootsOfUnity n K, F (power B n (KPLeviClass.mk B (translate B x u))) =
        n * W ((R) (x ^ n)) := by
    have hcard : Nat.card (rootsOfUnity n K) = n := by
      obtain ⟨ζ,hζ⟩ := hζ
      exact (isPrimitiveRoot_of_mem_primitiveRoots hζ).card_rootsOfUnity
    change ∑' u : Fin B.length → rootsOfUnity n K,
      F (KPLeviClass.mk B (translate B x u ^ n)) = _
    simp only [translate_pow, tsum_const, nsmul_eq_mul, Nat.card_fun, Nat.card_fin, hB,
      hcard, pow_one, he]
  have h := D.class_difference hr h1 hind hw hl hg (fun x _ _ => hm x)
  simpa only [hF, he, centralPowerIndex.power] using h

end KPTraceCoverData
end Langlands.KazhdanPatterson
