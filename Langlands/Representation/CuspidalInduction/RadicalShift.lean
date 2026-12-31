import Langlands.Representation.CuspidalInduction.LineBlock
/-! Translation by an element of a radical in the normalizer of the
strict subgroup. It need not normalize the Levi factor. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
universe u v
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module κ V]
    {π : Representation κ G V} {K R : Subgroup G} {m : G}

theorem shift_normal (mem : m ∈ R) (norm : ∀ k, k ∈ K ↔ m*k*m⁻¹ ∈ K) (a : G) :
    a ∈ R ⊓ K ↔ m*a*m⁻¹ ∈ R ⊓ K := by
  refine and_congr ?_ (norm a)
  constructor
  · exact fun h => R.mul_mem (R.mul_mem mem h) (R.inv_mem mem)
  intro h
  have x := R.mul_mem (R.mul_mem (R.inv_mem mem) h) mem
  simpa [mul_assoc] using x

theorem shift_commutator (mem : m ∈ R) (norm : ∀ k, k ∈ K ↔ m*k*m⁻¹ ∈ K)
    {l : G} (hl : l ∈ K) (levi : ∀ r, r ∈ R ↔ l*r*l⁻¹ ∈ R) :
    l⁻¹*m⁻¹*l*m ∈ R ⊓ K := by
  constructor
  · have h : l⁻¹*m⁻¹*l ∈ R :=
      (levi _).mpr (by simpa [mul_assoc] using R.inv_mem mem)
    exact R.mul_mem h mem
  · have h : m⁻¹*l*m ∈ K := (norm _).mpr (by simpa [mul_assoc] using hl)
    change l⁻¹*m⁻¹*l*m ∈ K
    simpa only [mul_assoc] using K.mul_mem (K.inv_mem hl) h

theorem shift_fixed {Q : Subgroup G} (norm : ∀ q, q ∈ Q ↔ m*q*m⁻¹ ∈ Q)
    {v : V} (fixed : v ∈ fixedVectors π Q) : π m v ∈ fixedVectors π Q := by
  intro q
  have h : m⁻¹*q.val*m ∈ Q := (norm _).mpr (by simp [mul_assoc])
  have e := congrArg (π m) (show π (m⁻¹*q.val*m) v = v from fixed ⟨_,h⟩)
  rw [← Module.End.mul_apply,← map_mul,show m*(m⁻¹*q.val*m) = q.val*m by simp [mul_assoc],
    map_mul,Module.End.mul_apply] at e
  exact e

theorem shift_action {Q : Subgroup G} {l : G} (comm : l⁻¹*m⁻¹*l*m ∈ Q)
    {v : V} (fixed : v ∈ fixedVectors π Q) :
    π m (π l v) = π l (π m v) := by
  have h := congrArg (π (m*l)) (show π (l⁻¹*m⁻¹*l*m) v = v from fixed ⟨_,comm⟩)
  rw [← Module.End.mul_apply,← map_mul,
    show m*l*(l⁻¹*m⁻¹*l*m) = l*m by simp [mul_assoc],map_mul,map_mul,
    Module.End.mul_apply,Module.End.mul_apply] at h
  exact h.symm

namespace Blocks
open CategoryTheory Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep
variable {L : Type u} [Group L] [TopologicalSpace G] [TopologicalSpace L]
    [IsTopologicalGroup G] [IsTopologicalGroup L] [CompactSpace L]
    [T2Space L] [TotallyDisconnectedSpace L]
    {W : Type (max u uk)} [AddCommGroup W] [Module κ W] {ρ : Representation κ G W}
    (smooth : IsSmooth ρ) {J : Subgroup G}
    {ι : L →* K} {ι₂ : L →* J}
    (hK : InvertibleProOrder κ K) (hJ : InvertibleProOrder κ J) (hL : InvertibleProOrder κ L)
    (D : Parahoric.Pair ι) (E : Parahoric.Pair ι₂)
    (N : S κ L) (hi : N.IsIrreducible)
    [CompactSpace K] [CompactSpace J] [T2Space G] [TotallyDisconnectedSpace G]
    (p : D.IsProduct) (q : E.IsProduct)

include hL p q hi in
theorem shifted_along (same : ∀ l : L, (ι l).val = (ι₂ l).val)
    (le : E.V.map J.subtype ≤ D.V.map K.subtype)
    (mem : m ∈ R) (norm : ∀ k, k ∈ K ↔ m*k*m⁻¹ ∈ K)
    (levi_norm : ∀ l : L, ∀ r, r ∈ R ↔ (ι l).val*r*(ι l).val⁻¹ ∈ R)
    (rad : D.V.map K.subtype = R ⊓ K)
    {v : W} (h : v ∈ fiber smooth hK D N) (fixed : v ∈ fixedVectors ρ (D.V.map K.subtype)) :
    (Factors.radical J hJ smooth E.U).avg (ρ m v) ∈ fiber smooth hJ E N := by
  have moves : ∀ a, a ∈ D.V.map K.subtype ↔ m*a*m⁻¹ ∈ D.V.map K.subtype := by
    rw [rad]; exact shift_normal mem norm
  have wf := shift_fixed moves fixed
  apply forward smooth hJ hL E N hi q _ (fun g => wf ⟨g.val,le g.property⟩)
  refine levi_map smooth D E N (ρ m) (fixedVectors ρ (D.V.map K.subtype))
    ?_ v (backward smooth hK hL D N hi p h fixed) ?_
  · intro l w hw
    rw [← same l]
    exact shift_action (by rw [rad];exact shift_commutator mem norm (ι l).property (levi_norm l)) hw
  · refine ⟨(Factors.radical K hK smooth D.V).avg,?_,fun _ => (Factors.radical K hK smooth D.V).fixed _,
      (Factors.radical K hK smooth D.V).id fixed⟩
    intro l x
    rw [Factors.mean,Factors.mean]
    exact avg_normalizer hK (Factors.restricted K smooth) D.V (D.normV l) x

end Blocks
end CuspidalInduction
