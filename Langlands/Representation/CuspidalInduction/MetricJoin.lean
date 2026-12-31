import Langlands.Representation.CuspidalInduction.LineApartment
import Langlands.Geometry.Metric.KPGeodesicUniquenessProof

/-! Extend two short opposite segments about a point. Contraction
transfers the sharp triangle inequality to the longer segments. -/
noncomputable section
namespace CuspidalInduction
open Langlands.Geometry.Metric.KP
universe v
variable {T : Type v} [MetricSpace T] {line : T → T → ℝ → T}

structure StraightMetric (line : T → T → ℝ → T) : Prop where
  npc : IsNonpositivelyCurved T
  bound : Contracting line
  length : ∀ x z, ∀ t ∈ Set.Icc (0:ℝ) 1,
    dist x (line x z t) = t * dist x z ∧ dist (line x z t) z = (1-t) * dist x z

namespace StraightMetric
variable (M : StraightMetric line) {x p z a c : T}
include M

theorem portion (eq : dist x z = dist x p + dist p z) :
    ∃ t ∈ Set.Ioc (0:ℝ) 1, line x z t = p ∨ x = p := by
  by_cases e : x = p
  · exact ⟨1,⟨zero_lt_one,le_rfl⟩,.inr e⟩
  have xp := dist_pos.mpr e
  have xz : 0 < dist x z := by rw [eq]; exact add_pos_of_pos_of_nonneg xp dist_nonneg
  let t := dist x p / dist x z
  have ht : t ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨div_pos xp xz,(div_le_one xz).mpr (eq ▸ le_add_of_nonneg_right dist_nonneg)⟩
  obtain ⟨l,r⟩ := M.length x z t ⟨ht.1.le,ht.2⟩
  have h : t * dist x z = dist x p := div_mul_cancel₀ _ xz.ne'
  rw [sub_mul,one_mul,h,eq,add_sub_cancel_left] at r
  exact ⟨t,ht,.inl (eq_of_dist_eq_of_dist_add_eq M.npc (l.trans h) r
    (by rw [l,h,r,← eq]))⟩

theorem extend_left (pa : dist x a = dist x p + dist p a) (px : x ≠ p)
    (opp : dist p z = dist p x + dist x z) :
    dist a z = dist a x + dist x z := by
  obtain ⟨t,ht,hp⟩ := M.portion pa
  have ti : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  have e := hp.resolve_right px
  have hp' := (M.length x a t ti).1
  rw [e] at hp'
  obtain ⟨l,r⟩ := M.length x z t ti
  apply M.bound.extend ht.1 ht.2
  rw [e,dist_comm a x,← hp',← l,dist_comm x p]
  exact le_antisymm (dist_triangle _ _ _) (by linarith [dist_triangle p (line x z t) z])

theorem join (p : T) (px : x ≠ p) (xz : x ≠ z) (q : T) (zq : z ≠ q)
    (pa : dist x a = dist x p + dist p a)
    (qc : dist z c = dist z q + dist q c)
    (p1 : dist p z = dist p x + dist x z)
    (q1 : dist q x = dist q z + dist z x) :
    dist a c = dist a x + dist x z + dist z c := by
  have az := M.extend_left pa px p1
  have ax : dist z a = dist z x + dist x a := by
    rw [dist_comm z a,az,dist_comm z x,dist_comm x a,add_comm]
  have aq := M.extend_left ax xz.symm (show dist x q = dist x z + dist z q by
    rw [dist_comm x q,q1,dist_comm z x,dist_comm z q,add_comm])
  have ac := M.extend_left (p := q) qc zq (show dist q a = dist q z + dist z a by
      rw [dist_comm q a,aq,dist_comm q z,dist_comm z a,add_comm])
  rw [dist_comm a c,ac,dist_comm z a,az,dist_comm c z,add_comm]

end StraightMetric
end CuspidalInduction
