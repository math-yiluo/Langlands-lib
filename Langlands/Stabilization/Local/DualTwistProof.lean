import Langlands.Stabilization.Local.DualTwist
import Langlands.Endoscopy.Weighted.PlacedFixedCenterProof
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Fixed components and detection by the dual sharp centre -/

namespace Langlands.Stabilization.Local.DualTwist

open Endoscopy Endoscopy.Nonstandard Endoscopy.Weighted Multiplicative

variable (D : BasedDatum) (θ : basedAutomorphisms D.datum D.base)

theorem mem_fixed (t : DualTorus D) :
    t ∈ (difference D θ).ker ↔ dualAction D θ.val t = t := by
  change t / dualAction D θ.val t = 1 ↔ _
  exact (div_eq_one (a := t) (b := dualAction D θ.val t)).trans eq_comm

/-- All subgroups of the fixed points have finite image in the quotient. -/
theorem finite_image (H : Subgroup (DualTorus D)) (h : H ≤ (difference D θ).ker) :
    Finite (H.map (project D θ)) := by
  let S := (Submodule.span ℤ (Set.range fun y : D.Y => y - θ.val.coweightEquiv.symm y)).toAddSubgroup
  have he : (difference D θ).ker = latticeAnnihilator S := by
    apply Subgroup.ext
    intro t
    rw [mem_fixed, dualAction_eq_self_iff, mem_latticeAnnihilator_span]
    simp
  have : (neutral D θ).IsFiniteRelIndex (difference D θ).ker := by
    unfold neutral
    rw [he]
    exact (dualNeutralAnnihilator D S).2
  have h' := Subgroup.isFiniteRelIndex_of_le_right (neutral D θ) h
  apply Nat.finite_of_card_ne_zero
  rw [← Subgroup.relIndex_ker, project, QuotientGroup.ker_mk']
  exact h'.relIndex_ne_zero

theorem mem_ambiguity (u : U D θ) : u.val ∈ ambiguity D θ ↔ reduced D θ u.val = 1 := by
  constructor
  · rintro ⟨t, ht, h⟩
    rw [← h]
    exact ht.2
  · intro hu
    obtain ⟨t, ht, h⟩ := u.property
    rw [← h] at hu
    exact ⟨t, ⟨ht, hu⟩, h⟩

private theorem unit_root (n : ℕ) (hn : 0 < n) (x : ℂˣ) : ∃ y : ℂˣ, y ^ n = x := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ) hn
  have h : y ≠ 0 := fun hz => x.ne_zero (by rw [← hy, hz, zero_pow hn.ne'])
  exact ⟨Units.mk0 y h, Units.ext hy⟩

/-- Taking the same root for equal coordinates preserves invariance under the permutation. -/
theorem fixed_in_neutral (t : ScTorus D) (ht : scAction D θ t = t) :
    scProjection D t ∈ neutral D θ := by
  let K := (difference D θ).ker
  let A := K.map (project D θ)
  have : Finite A := finite_image D θ K le_rfl
  choose root hx using unit_root (Nat.card A) Nat.card_pos
  let s : ScTorus D := fun i => root (t i)
  have hs : scAction D θ s = s := funext fun i => congrArg root (congrFun ht i)
  have hp : s ^ Nat.card A = t := funext fun i => hx (t i)
  have hm : scProjection D s ∈ K := by
    rw [mem_fixed, ← equivariant, hs]
  let b : A := ⟨project D θ (scProjection D s), ⟨_, hm, rfl⟩⟩
  have hb : b ^ Nat.card A = 1 := pow_card_eq_one'
  have hq : project D θ (scProjection D s) ^ Nat.card A = 1 := congrArg Subtype.val hb
  rw [← map_pow, ← map_pow, hp] at hq
  exact (QuotientGroup.eq_one_iff _).mp hq

theorem relation_eq_one (z : scCentre D) : relation D θ z = 1 ↔ scAction D θ z.val = z.val := by
  constructor
  · intro h
    have he : z.val / scAction D θ z.val = 1 := congrArg (fun x => x.2.val) h
    exact (div_eq_one.mp he).symm
  · intro h
    apply Prod.ext
    · exact Subtype.ext ((QuotientGroup.eq_one_iff _).mpr (fixed_in_neutral D θ z.val h))
    · exact Subtype.ext (div_eq_one.mpr h.symm)

theorem sharp_injective : Function.Injective (sharp D θ) := by
  intro x y h
  have he : sharp D θ (x / y) = 1 := by rw [map_div, h, div_self']
  have hm : (x / y, (1 : scCentre D)) ∈ (relation D θ).range :=
    (QuotientGroup.eq_one_iff _).mp he
  obtain ⟨z, hz⟩ := hm
  have hs : z.val / scAction D θ z.val = 1 := congrArg (fun p => p.2.val) hz
  have hr := (relation_eq_one D θ z).mpr (div_eq_one.mp hs).symm
  rw [hz] at hr
  exact div_eq_one.mp (congrArg Prod.fst hr)

/-- The dual coefficient calculation of X.7.5 and X.7.6. -/
theorem comparison : Statement := by
  intro M a
  refine ⟨finite_image M a _ inf_le_right, mem_ambiguity M a, fixed_in_neutral M a,
    relation_eq_one M a, sharp_injective M a, ?_⟩
  intro W _ χ ψ
  refine ⟨?_, ?_, ?_⟩
  · intro h w
    rw [mem_ambiguity, Subgroup.coe_div, map_div, h, div_self']
  · intro I
    constructor
    · intro h i hi
      exact sharp_injective M a ((h i hi).trans (map_one _).symm)
    · intro h i hi
      exact (congrArg (sharp M a) (show χ i = 1 from h hi)).trans (map_one _)
  · intro H
    exact ⟨fun h i hi => sharp_injective M a (h i hi),
      fun h i hi => congrArg (sharp M a) (h i hi)⟩

end Langlands.Stabilization.Local.DualTwist
