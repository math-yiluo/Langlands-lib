import Langlands.Stabilization.Geometric.Descent.RationalEquivalence
import Langlands.Stabilization.Geometric.Descent.RationalLabelTransport

/-! # Central translations of simultaneous rational classes -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {q : GlobalCentralExtension G Q} {S : Finset (Place F)}
    {K : ∀ i, Levels (G.component i).G} {i : G.Index}
    {s s' s'' : (G.component i).points} {z w : rationalPoints q.kernel.Z.toGrp}

namespace RationalPair

/-- Retain the central element when changing the semisimple lift and the
local representative of the second factor. -/
def Translated (q : GlobalCentralExtension G Q) (S : Finset (Place F))
    (z : rationalPoints q.kernel.Z.toGrp) (p : RationalPair G i s) (p' : RationalPair G i s') : Prop :=
  ∃ g : (G.component i).points, g⁻¹ * s' * g = rationalPoints.map (q.kernel.embed i) z * s ∧
    ∃ t : G.ComponentPoints S (G.indices S i), InNeutral S G i s' t ∧
      MulAut.conj (t * G.rationalAt S i g) (p.unipotentAt S) = p'.unipotentAt S

variable {p : RationalPair G i s} {p' : RationalPair G i s'} {p'' : RationalPair G i s''}
    (hc : RationalComponentRatioStatement.{u})

include hc in
theorem Translated.symm (h : p.Translated q S z p') : p'.Translated q S z⁻¹ p := by
  obtain ⟨g, hg, t, ht, hu⟩ := h
  have he := SameRationalClass.reverse_conj (q := q) hg
  refine ⟨g⁻¹, he, _, ht.inv.transport hc he, ?_⟩
  rw [← hu, ← MulAut.mul_apply, ← map_mul]
  rw [show G.rationalAt S i g⁻¹ * t⁻¹ * (G.rationalAt S i g⁻¹)⁻¹ *
    G.rationalAt S i g⁻¹ * (t * G.rationalAt S i g) = 1 by rw [map_inv]; group]
  simp

include hc in
theorem Translated.trans (h : p.Translated q S z p') (h' : p'.Translated q S w p'') :
    p.Translated q S (w * z) p'' := by
  obtain ⟨g, hg, t, ht, hu⟩ := h
  obtain ⟨k, hk, t', ht', hu'⟩ := h'
  refine ⟨k * g, ?_, _, ht'.mul (ht.transport hc hk), ?_⟩
  · have hm : Commute (rationalPoints.map (q.kernel.embed i) w) g⁻¹ :=
      commute_of_mem_center (q.kernel.central i _ w) g⁻¹
    rw [mul_inv_rev, mul_assoc g⁻¹, ← mul_assoc _ k, mul_assoc g⁻¹, hk,
      ← mul_assoc g⁻¹, hm.eq.symm, mul_assoc _ g⁻¹, mul_assoc _ (g⁻¹ * s'),
      hg, map_mul, mul_assoc]
  · rw [← hu', ← hu, ← MulAut.mul_apply, ← map_mul, map_mul (G.rationalAt S i)]
    congr 2
    group

include hc in
theorem Translated.unitStabilizer_subset (h : p.Translated q S z p')
    (L : Levels (G.component i).G) :
    p.unitStabilizer S q.kernel L ⊆ p'.unitStabilizer S q.kernel L := by
  rintro a ⟨ha, hp⟩
  have h₀ : p.Translated q S a p := hp
  have h₁ := ((h.symm hc).trans hc h₀).trans hc h
  rw [mul_comm a, ← mul_assoc, mul_inv_cancel, one_mul] at h₁
  exact ⟨ha, h₁⟩

include hc in
theorem Translated.unitStabilizer_eq (h : p.Translated q S z p')
    (L : Levels (G.component i).G) :
    p.unitStabilizer S q.kernel L = p'.unitStabilizer S q.kernel L :=
  Set.Subset.antisymm (h.unitStabilizer_subset hc L) ((h.symm hc).unitStabilizer_subset hc L)

include hc in
theorem unitStabilizer_finite (q : GlobalCentralExtension G Q) (S : Finset (Place F))
    (L : Levels (G.component i).G) (p : RationalPair G i s) :
    (p.unitStabilizer S q.kernel L).Finite := by
  let h := q.toCentralExtension.componentQuotient i
  apply (Set.finite_range (h.displacement s hc)).subset
  rintro a ⟨_, g, hg, _⟩
  change a ∈ (h.displacement s hc).range
  rw [h.displacement_range]
  exact ⟨g, hg⟩

include hc in
theorem unitStabilizer_ne_zero (q : GlobalCentralExtension G Q) (S : Finset (Place F))
    (L : Levels (G.component i).G) (p : RationalPair G i s) :
    (Nat.card (p.unitStabilizer S q.kernel L) : ℂ) ≠ 0 := by
  let := (p.unitStabilizer_finite hc q S L).to_subtype
  have h : Nonempty (p.unitStabilizer S q.kernel L) :=
    ⟨⟨1, Subgroup.one_mem _, 1, by simp, 1, InNeutral.one, by simp⟩⟩
  exact Nat.cast_ne_zero.mpr (Nat.card_pos_iff.mpr ⟨h, inferInstance⟩).ne'

theorem stabilizer_ne_zero (S : Finset (Place F)) (p : RationalPair G i s) :
    (Nat.card (p.stabilizer S) : ℂ) ≠ 0 := by
  have h : Nonempty (p.stabilizer S) := by
    refine ⟨⟨_, 1, rfl, ?_⟩⟩
    rw [map_one]
    exact ⟨1, InNeutral.one, by simp⟩
  exact Nat.cast_ne_zero.mpr (Nat.card_pos_iff.mpr ⟨h, inferInstance⟩).ne'

end RationalPair

theorem SameRationalClass.unitStabilizer_eq {a b : RationalPairs G}
    (h : SameRationalClass q S K a b) (hc : RationalComponentRatioStatement.{u}) :
    a.2.2.unitStabilizer S q.kernel (K a.1) = b.2.2.unitStabilizer S q.kernel (K b.1) := by
  cases h with
  | @of_conj j x y p p' z hz g hg t ht hu =>
    exact (show p.Translated q S z p' from ⟨g, hg, t, ht, hu⟩).unitStabilizer_eq hc (K j)

end Langlands.Stabilization.Geometric.Descent
