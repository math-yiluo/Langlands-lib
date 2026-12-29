import Langlands.Endoscopy.Weighted.ReferenceCyclicPeriod
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-! # Finding a period and descending its power scalar -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup.InertiaSplitting
open groupCohomology Extension Multiplicative Filter

variable {G M : Type*} [Group G] [CommGroup M] [MulDistribMulAction G M]
  {f : G × G → M} (hf : IsMulCocycle₂ f) (d : InertiaSplitting f)

/-- Both mixed terms with the indicated positive power of the lift's
base element vanish. -/
structure PowerPeriod (n : ℕ) : Prop where
  pos : 0 < n
  left : ∀ g, f (d.φ ^ n,g) = 1
  right : ∀ g, f (g,d.φ ^ n) = 1

omit [MulDistribMulAction G M] in
/-- Local constancy uniformly along both axes, followed by recurrence
of the powers of a single element in a compact group. -/
theorem exists_period {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [CompactSpace Γ] [IsTopologicalGroup Γ] {π : G →* Γ}
    (e : ExtendsLocally (Prod.map π π) f) : ∃ n, d.PowerPeriod n := by
  let B : Set (Γ × Γ) := {q | e.lift q = e.lift (1,q.2) ∧
    e.lift q.swap = e.lift (q.2,1)}
  have ho : IsOpen B := by
    have h₁ := e.lc.comp₂ (e.lc.comp_continuous (show Continuous (fun q : Γ × Γ =>
      ((1 : Γ),q.2)) by fun_prop)) Eq
    have h₂ := (e.lc.comp_continuous continuous_swap).comp₂ (e.lc.comp_continuous
      (show Continuous (fun q : Γ × Γ => (q.2,(1 : Γ))) by fun_prop)) Eq
    exact (h₁.comp₂ h₂ And) {p | p}
  have he : ({1} : Set Γ) ×ˢ (Set.univ : Set Γ) ⊆ B := by
    rintro ⟨a,b⟩ ⟨ha,_⟩
    change a = 1 at ha
    subst a
    exact ⟨rfl,rfl⟩
  obtain ⟨u,v,hu,_,h₁,h₂,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ ho he
  have hc : MapClusterPt 1 atTop (fun n : ℕ => π d.φ ^ n) := by
    simpa using mapClusterPt_self_zpow_atTop_pow (π d.φ) 0
  obtain ⟨n,hn,hp⟩ := ((mapClusterPt_iff_frequently.mp hc u (hu.mem_nhds (h₁ rfl))).and_eventually
    (eventually_gt_atTop 0)).exists
  have a (g k) : e.lift (π g,π k) = f (g,k) := e.restrict (g,k)
  have b (g : G) : f (d.φ ^ n,g) = 1 ∧ f (g,d.φ ^ n) = 1 := by
    obtain ⟨hl,hr⟩ := h (show (π d.φ ^ n,π g) ∈ u ×ˢ v from ⟨hn,h₂ (Set.mem_univ _)⟩)
    change e.lift (π d.φ ^ n,π g) = e.lift (1,π g) at hl
    change e.lift (π g,π d.φ ^ n) = e.lift (π g,1) at hr
    rw [← map_pow, ← map_one π, a, a, d.left 1 (map_one _) g] at hl
    rw [← map_pow, ← map_one π, a, a, d.right 1 (map_one _) g] at hr
    exact ⟨hl,hr⟩
  exact ⟨n,hp,fun g => (b g).1,fun g => (b g).2⟩

theorem power_base (n : ℕ) : (sectionOf hf d.φ ^ n).base = d.φ ^ n :=
  map_pow (proj hf) _ _

theorem scalar_mem (U : Subgroup M) (hu : ∀ i : ℕ, f (d.φ ^ i,d.φ) ∈ U) (n : ℕ) :
    (sectionOf hf d.φ ^ n).scalar ∈ U := by
  induction n with
  | zero =>
    rw [pow_zero]
    change (f (1,1))⁻¹ ∈ U
    rw [d.left 1 (map_one _), inv_one]
    exact U.one_mem
  | succ n ih =>
    rw [pow_succ,scalar_mul,d.power_base hf]
    simp only [sectionOf,smul_one,mul_one] at ih ⊢
    exact U.mul_mem ih (hu n)

/-- The scalar of the power at a period is fixed by the entire acting group. -/
theorem scalar_fixed {n : ℕ} (hn : d.PowerPeriod n) (g : G) :
    g • (sectionOf hf d.φ ^ n).scalar = (sectionOf hf d.φ ^ n).scalar := by
  have hc : d.carries hf (sectionOf hf d.φ ^ n) := by
    clear hn
    induction n with
    | zero => rw [pow_zero]; exact fun i hi => ⟨i,hi,by simp⟩
    | succ n ih => rw [pow_succ]; exact d.carry_mul hf ih (d.carry hf _)
  obtain ⟨j,hj,h⟩ := hc (d.residual hf g) (d.inertia hf g)
  have hi := congrArg Extension.scalar h
  rw [scalar_mul,scalar_mul] at hi
  simp only [sectionOf,smul_one,one_mul,mul_one,d.left _ (d.inertia hf g),d.right _ hj] at hi
  have hφ := congrArg Extension.scalar ((Commute.refl (sectionOf hf d.φ)).pow_right n).eq
  rw [scalar_mul,scalar_mul,d.power_base hf] at hφ
  simp only [sectionOf,smul_one,one_mul,mul_one,hn.right,hn.left] at hφ
  have hz := (MulAction.stabilizer G (sectionOf hf d.φ ^ n).scalar).zpow_mem
    (show d.φ ∈ MulAction.stabilizer G (sectionOf hf d.φ ^ n).scalar from hφ) (d.degree g).toAdd
  have hg : d.φ ^ (d.degree g).toAdd * d.residual hf g = g := by
    rw [residual,power,map_zpow]
    exact mul_inv_cancel_left _ _
  conv_lhs => rw [← hg,mul_smul,sectionOf,hi]
  exact hz

end Langlands.Endoscopy.Weighted.WeylCup.InertiaSplitting
