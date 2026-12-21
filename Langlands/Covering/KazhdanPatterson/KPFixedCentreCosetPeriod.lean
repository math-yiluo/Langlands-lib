import Langlands.Covering.KazhdanPatterson.KPFixedCentreCyclotomicTrace
import Langlands.Representation.Character.CornerTrace
import Langlands.Representation.Hecke.ActionProjection

/-! # Finitely many nonzero character values on periodic cosets -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Langlands.KazhdanPatterson
open MeasureTheory HarmonicAnalysis Hecke
open scoped Classical

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The action of `g` preserves fixed vectors for `K`, and on these
vectors its `n`-th power acts by `z`. -/
def HasKPCosetPeriod (K : OpenSubgroup G) (g z : G) (n : ℕ) : Prop :=
  (∀ x ∈ K, g⁻¹ * x * g ∈ K) ∧ ∃ x ∈ K, g ^ n = z * x

namespace HasKPCosetPeriod
variable {K : OpenSubgroup G} {g z : G} {n : ℕ} (h : HasKPCosetPeriod K g z n)
  {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

include h in
private theorem stable (v : V) (hv : v ∈ fixedVectors ρ K.toSubgroup) :
    ρ g v ∈ fixedVectors ρ K.toSubgroup := by
  change ∀ x : K.toSubgroup, ρ (x : G) (ρ g v) = ρ g v
  intro x
  have he : ρ (g⁻¹ * x.val * g) v = v := hv ⟨_,h.1 x.val x.property⟩
  calc
    ρ x.val (ρ g v) = ρ g (ρ (g⁻¹ * x.val * g) v) := by
      rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
      congr 1
      group
    _ = _ := by rw [he]

/-- Restrict the group action to the fixed space. -/
def action (h : HasKPCosetPeriod K g z n) (ρ : Representation ℂ G V) :
    Module.End ℂ (fixedVectors ρ K.toSubgroup) :=
  (ρ g).restrict (fun {v} hv => h.stable ρ v hv)

private theorem action_pow (k : ℕ) (v : fixedVectors ρ K.toSubgroup) :
    ((h.action ρ ^ k) v).val = ρ (g ^ k) v.val := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,pow_succ',map_mul,Module.End.mul_apply]
    exact congrArg (ρ g) ih

theorem scalar_pow {a : ℂ} (ha : ∀ x, ρ z x = a • x) : h.action ρ ^ n = a • 1 := by
  obtain ⟨x,hx,he⟩ := h.2
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  have hv : ρ x v.val = v.val := v.property ⟨x,hx⟩
  rw [h.action_pow,he,map_mul,Module.End.mul_apply,hv,ha]
  rfl

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] (hK : IsCompact (K : Set G))

/-- Trace of the unnormalized indicator of `g^k K`. -/
theorem character (ha : IsAdmissible ρ) (k : ℕ) :
    letI := ha.2 K
    Character.distribution μ ρ ha (TestFunction.leftTranslate (g ^ k) (TestFunction.subgroupIndicator K hK)) =
      (μ.real (K : Set G) : ℂ) * LinearMap.trace ℂ _ (h.action ρ ^ k) := by
  let := ha.2 K
  let S := fixedVectors ρ K.toSubgroup
  let f := TestFunction.leftTranslate (g ^ k) (TestFunction.subgroupIndicator K hK)
  have hs : (integratedAction μ ρ ha.1 f).range ≤ S := by
    rintro _ ⟨v,rfl⟩
    unfold f
    rw [integratedAction_leftTranslate]
    have hv := integratedAction_mem_fixedVectors μ ρ ha.1 (TestFunction.subgroupIndicator_mem K hK) v
    exact (h.action_pow ρ k ⟨_,hv⟩) ▸ ((h.action ρ ^ k) ⟨_,hv⟩).property
  have he : FiniteRankEnd.onSubspace (integratedAction μ ρ ha.1 f) S hs =
      (μ.real (K : Set G) : ℂ) • (h.action ρ ^ k) := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change integratedAction μ ρ ha.1 (TestFunction.leftTranslate _ _) v.val =
      (μ.real (K : Set G) : ℂ) • ((h.action ρ ^ k) v).val
    rw [integratedAction_leftTranslate,integratedAction_subgroupIndicator_of_fixed μ ρ ha.1 K hK v.property,
      map_smul,h.action_pow]
    rfl
  rw [Character.distribution_eq_subspace μ ρ ha f S hs,he,map_smul,smul_eq_mul]

include h in
/-- Summability for the coprime powers of a coset suffices for finiteness
if `z` acts through a common scalar and the other factors have a gap at zero. -/
theorem finite [NeZero n] {I : Type*} {U : I → Type} [∀ i, AddCommGroup (U i)]
    [∀ i, Module ℂ (U i)] (π : ∀ i, Representation ℂ G (U i)) (ha : ∀ i, IsAdmissible (π i))
    {a : ℂ} (ha₀ : a ≠ 0) (hz : ∀ i x, π i z x = a • x)
    {c : I → ℂ} {b : ℝ} (hb : 0 < b) (hc : ∀ i, c i ≠ 0 → b ≤ ‖c i‖)
    (hs : ∀ k < n, k.Coprime n → Summable (fun i => c i * Character.distribution μ (π i) (ha i)
      (TestFunction.leftTranslate (g ^ k) (TestFunction.subgroupIndicator K hK)))) :
    {i | c i ≠ 0 ∧ Character.distribution μ (π i) (ha i)
      (TestFunction.leftTranslate g (TestFunction.subgroupIndicator K hK)) ≠ 0}.Finite := by
  have : ∀ i, FiniteDimensional ℂ (fixedVectors (π i) K.toSubgroup) := fun i => (ha i).2 K
  have htr (i : I) (k : ℕ) := h.character (π i) μ hK (ha i) k
  have hf := IsKPCyclotomicTrace.finite_of_scalar_pow (fun i => h.action (π i)) ha₀
    (fun i => h.scalar_pow (π i) (hz i)) hb hc (by
      intro k hk hkn
      refine ((hs k hk hkn).mul_left (μ.real (K : Set G) : ℂ)⁻¹).congr fun i => ?_
      rw [htr,mul_left_comm,inv_mul_cancel_left₀ (HeckeAlgebra.compactOpen_complex_mass_ne_zero μ K hK)])
  refine hf.subset ?_
  rintro i ⟨hi,ht⟩
  have he := htr i 1
  rw [pow_one,pow_one] at he
  rw [he] at ht
  exact ⟨hi,right_ne_zero_of_mul ht⟩

end HasKPCosetPeriod
end Langlands.KazhdanPatterson
