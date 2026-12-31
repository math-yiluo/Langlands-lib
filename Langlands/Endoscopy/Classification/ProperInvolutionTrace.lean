import Langlands.Endoscopy.Classification.CompactDetection

/-! # Simultaneous compact tests for commuting actions by involutions -/

noncomputable section
namespace Langlands.Endoscopy.Classification.CompactDetection
open MeasureTheory HarmonicAnalysis Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u v w i

section Projection
variable {X : Type v} [AddCommGroup X] [Module ℂ X] (T : End ℂ X)

/-- The negative projection for an operator squaring to the identity. -/
def minusProjection : End ℂ X := (2 : ℂ)⁻¹ • (1 - T)

theorem minusProjection_idem (h : T * T = 1) : IsIdempotentElem (minusProjection T) := by
  have sq : (1 - T) * (1 - T) = (2 : ℂ) • (1 - T) := by
    rw [sub_mul,one_mul,mul_sub,mul_one,h,two_smul]
    abel
  unfold IsIdempotentElem minusProjection
  rw [smul_mul_assoc,mul_smul_comm,sq,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

variable [FiniteDimensional ℂ X]

theorem minusProjection_rank (h : T * T = 1) :
    (2 : ℂ)⁻¹ * (LinearMap.trace ℂ X 1 - LinearMap.trace ℂ X T) =
      (finrank ℂ (LinearMap.range (minusProjection T)) : ℂ) := by
  rw [← (LinearMap.IsIdempotentElem.isProj_range _ (minusProjection_idem T h)).trace,
    minusProjection,map_smul,map_sub,smul_eq_mul]

theorem minusProjection_rank_zero (h : T * T = 1) :
    finrank ℂ (LinearMap.range (minusProjection T)) = 0 ↔ T = 1 := by
  rw [← Nat.cast_eq_zero (R := ℂ),
    ← (LinearMap.IsIdempotentElem.isProj_range _ (minusProjection_idem T h)).trace,
    LinearMap.IsIdempotentElem.trace_eq_zero_iff (minusProjection_idem T h)]
  rw [minusProjection,smul_eq_zero_iff_right (by norm_num : (2 : ℂ)⁻¹ ≠ 0),sub_eq_zero,eq_comm]

end Projection

variable {H : Type u} [Group H] {J : Type i} [Fintype J]
    {V : J → Type v} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]

/-- The family and the list of involutions may both contain repetitions in their actions. -/
theorem involution_sum_iff [∀ j, FiniteDimensional ℂ (V j)]
    (τ : ∀ j, Representation ℂ H (V j)) (s : Finset H) (hs : ∀ h ∈ s, h * h = 1) :
    (∑ h ∈ s, ((∑ j, (τ j).character 1) - ∑ j, (τ j).character h)) = 0 ↔
      ∀ h ∈ s, ∀ j, τ j h = 1 := by
  have sq (h) (hh : h ∈ s) (j) : τ j h * τ j h = 1 := by rw [← map_mul,hs h hh,map_one]
  let d (h : H) (j : J) := finrank ℂ (LinearMap.range (minusProjection (τ j h)))
  have eq : (2 : ℂ)⁻¹ * ∑ h ∈ s, ((∑ j, (τ j).character 1) - ∑ j, (τ j).character h) =
      ((∑ h ∈ s, ∑ j, d h j : ℕ) : ℂ) := by
    rw [Finset.mul_sum,Nat.cast_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [← Finset.sum_sub_distrib,Finset.mul_sum,Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Representation.character,map_one]
    exact minusProjection_rank _ (sq h hh j)
  rw [← mul_eq_zero_iff_left (by norm_num : (2 : ℂ)⁻¹ ≠ 0),eq,Nat.cast_eq_zero]
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _), Finset.mem_univ,
    forall_const]
  exact forall_congr' fun h => forall_congr' fun hh => forall_congr' fun j =>
    minusProjection_rank_zero _ (sq h hh j)

section Fixed
variable {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (ρ : ∀ j, Representation ℂ G (V j)) (hρ : ∀ j, IsAdmissible (ρ j))
    (τ : ∀ j, Representation ℂ H (V j)) (hc : ∀ j h g v, ρ j g (τ j h v) = τ j h (ρ j g v))

def total (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (h : H) : ℂ :=
  ∑ j, BaseChange.twistedDistribution μ (ρ j) (hρ j) (τ j h)
    (Hecke.HeckeAlgebra.toTestFunction μ (Hecke.HeckeAlgebra.normalizedIndicator μ K hK))

include hc in
theorem total_iff (s : Finset H) (hs : ∀ h ∈ s, h * h = 1)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    (∑ h ∈ s, (total μ ρ hρ τ K hK 1 - total μ ρ hρ τ K hK h)) = 0 ↔
      ∀ h ∈ s, ∀ j v, v ∈ fixedVectors (ρ j) K.toSubgroup → τ j h v = v := by
  let : ∀ j, FiniteDimensional ℂ (fixedVectors (ρ j) K.toSubgroup) := fun j => (hρ j).2 K
  let σ := fun j => fixedAction (ρ j) (τ j) (hc j) K.toSubgroup
  have he (h) : total μ ρ hρ τ K hK h = ∑ j, (σ j).character h :=
    Finset.sum_congr rfl fun j _ => trace_indicator (ρ j) (τ j) (hc j) μ (hρ j) K hK h
  simp only [he,involution_sum_iff σ s hs]
  constructor
  · intro t h hh j v hv
    exact congrArg Subtype.val (LinearMap.congr_fun (t h hh j) ⟨v,hv⟩)
  · intro t h hh j
    exact LinearMap.ext fun v => Subtype.ext (t h hh j v v.property)

include hc in
/-- Inside any prescribed open subgroup, the one scalar test detects the action on
all vectors at every sufficiently small compact open level. -/
theorem total_iff_at_depth (s : Finset H) (hs : ∀ h ∈ s, h * h = 1) (U : OpenSubgroup G) :
    ∃ K : OpenSubgroup G, K ≤ U ∧ IsCompact (K : Set G) ∧
      ∀ (L : OpenSubgroup G) (hL : IsCompact (L : Set G)), L ≤ K →
        ((∑ h ∈ s, (total μ ρ hρ τ L hL 1 - total μ ρ hρ τ L hL h)) = 0 ↔
          ∀ h ∈ s, ∀ j, τ j h = 1) := by
  by_cases ok : ∀ h ∈ s, ∀ j, τ j h = 1
  · obtain ⟨K,hKU,hK,_⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G ∅ U
    refine ⟨K,hKU,hK,fun L hL _ => iff_of_true ?_ ok⟩
    exact (total_iff μ ρ hρ τ hc s hs L hL).mpr fun h hh j v _ =>
      LinearMap.congr_fun (ok h hh j) v
  have bad : ∃ h ∈ s, ∃ j v, τ j h v ≠ v := by
    by_contra! t
    exact ok (fun h hh j => LinearMap.ext fun v => t h hh j v)
  obtain ⟨h,hh,j,v,hv⟩ := bad
  obtain ⟨U',hu⟩ := (hρ j).1 v
  obtain ⟨K,hKU,hK,_⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G ∅ (U ⊓ U')
  refine ⟨K,hKU.trans inf_le_left,hK,fun L hL e => iff_of_false ?_ ok⟩
  intro he
  exact hv ((total_iff μ ρ hρ τ hc s hs L hL).mp he h hh j v
    (fun k => hu ⟨k,(hKU (e k.property)).2⟩))

end Fixed
end Langlands.Endoscopy.Classification.CompactDetection
