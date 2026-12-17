import Langlands.Ngo.Local.TameNeutralReduction
import Langlands.Ngo.Local.FixedTorusComponentsProof
import Langlands.Ngo.Local.TameTorusQuotientProof

/-! # Comparison of the tame kernel with neutral reduction -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.LocalField.TameLaurent Multiplicative Representation

universe u v w

variable {K : Type u} {L : Type v} [Field K] [Field L]
  [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
  [IsScalarTower (PowerSeries K) (LaurentSeries K) L]
  [FiniteDimensional (LaurentSeries K) L] {c : Coordinates K L}
  {ζ : Kˣ} {σ : L ≃ₐ[LaurentSeries K] L} {X : Type u} [AddCommGroup X]
  {I : Type w} [Group I] {ρ : Representation ℤ I X} {g : I}

theorem integralUnit_injective (K : Type u) (L : Type v) [Field K] [Field L]
    [Algebra (PowerSeries K) L] : Function.Injective (integralUnit K L) :=
  Units.map_injective (fun _ _ h => Subtype.ext h)

/-- A point with all orders zero lifts uniquely to a character in integral units. -/
theorem tameOrder_one_iff_lift (c : Coordinates K L) (p : Multiplicative X →* Lˣ) :
    (∀ x, tameOrder c (p x) = 1) ↔
      ∃! q : Multiplicative X →* (integralClosure (PowerSeries K) L)ˣ,
        (integralUnit K L).comp q = p := by
  constructor
  · intro hp
    choose q hq using fun x => (tameOrder_one_iff c (p x)).mp (hp x)
    let φ : Multiplicative X →* (integralClosure (PowerSeries K) L)ˣ :=
      { toFun := q
        map_one' := integralUnit_injective K L (by rw [hq, map_one, map_one])
        map_mul' := fun a b => integralUnit_injective K L (by rw [hq, map_mul, map_mul, hq, hq]) }
    refine ⟨φ, MonoidHom.ext hq, ?_⟩
    intro ψ hψ
    exact MonoidHom.ext fun x => integralUnit_injective K L
      ((DFunLike.congr_fun hψ x).trans (hq x).symm)
  · rintro ⟨q, rfl, _⟩ x
    exact (tame_integral_spec c (q x)).1

theorem tameResidue_fixed (hσ : IsGenerator c ζ σ) (hg : ∀ i, ∃ j : ℕ, ρ i = ρ g ^ j)
    (p : tameTorus (ρ g) σ) {q : Multiplicative X →* (integralClosure (PowerSeries K) L)ˣ}
    (hq : (integralUnit K L).comp q = p.val) :
    (tameResidue c).comp q ∈ fixedDualPoints ρ K := by
  have eq (x) : tameResidue c (q x) = tameLeading c (p.val x) := by
    rw [← hq]
    exact (tame_integral_spec c (q x)).2.symm
  have hgen (x : X) : tameResidue c (q (ofAdd (ρ g x))) = tameResidue c (q (ofAdd x)) := by
    have hv : tameOrder c (p.val (ofAdd x)) = 1 := by
      rw [← hq]
      exact (tame_integral_spec c _).1
    rw [eq, eq, p.property x, (tame_rotation hσ _).2, hv, toAdd_one, zpow_zero, one_mul]
  intro i x
  obtain ⟨j, hj⟩ := hg i
  rw [hj]
  clear hj
  induction j with
  | zero => rw [pow_zero]; rfl
  | succ j ih =>
    rw [pow_succ']
    exact (hgen ((ρ g ^ j) x)).trans ih

/-- The cyclic action tests the saturation of one difference map. -/
theorem fixedTorusSpecPoint_neutral_cyclic [Module.Finite ℤ X]
    (hg : ∀ i, ∃ j : ℕ, ρ i = ρ g ^ j) (r : fixedDualPoints ρ K) :
    fixedTorusSpecPoint ρ r ∈ connectedComponent (fixedTorusSpecPoint ρ (1 : fixedDualPoints ρ K)) ↔
      ∀ x, (∃ n : ℕ, 0 < n ∧ ∃ z, n • x = ρ g z - z) → r.val (ofAdd x) = 1 := by
  rw [fixedTorusComponents.2 ρ r, cyclic_coinvariant_relations hg]
  simp only [LinearMap.mem_range, LinearMap.sub_apply, Module.End.one_apply, eq_comm]

theorem tameNeutralReduction : TameNeutralReductionStatement.{u,v,w} := by
  intro K L _ _ _ _ _ _ c ζ σ hσ I _ X _ _ ρ g hg p
  refine ⟨tameOrder_one_iff_lift c p.val, fun q hq => tameResidue_fixed hσ hg p hq, ?_⟩
  constructor
  · intro hp
    have ho : ∀ x, tameOrder c (p.val x) = 1 := by
      intro x
      obtain ⟨a, ha, _⟩ := hp x.toAdd
      exact (tameOrder_one_iff c _).mpr ⟨a, ha⟩
    obtain ⟨q, hq, _⟩ := (tameOrder_one_iff_lift c _).mp ho
    let r : fixedDualPoints ρ K := ⟨_, tameResidue_fixed hσ hg p hq⟩
    refine ⟨q, r, hq, rfl, (fixedTorusSpecPoint_neutral_cyclic hg r).mpr ?_⟩
    intro x hx
    obtain ⟨a, ha, ha'⟩ := hp x
    have he : q (ofAdd x) = a := integralUnit_injective K L
      ((DFunLike.congr_fun hq (ofAdd x)).trans ha.symm)
    change tameResidue c (q (ofAdd x)) = 1
    rw [he]
    exact ha' hx
  · rintro ⟨q, r, hq, hr, hr'⟩ x
    refine ⟨q (ofAdd x), DFunLike.congr_fun hq _, ?_⟩
    intro hx
    have h := (fixedTorusSpecPoint_neutral_cyclic hg r).mp hr' x hx
    rw [hr] at h
    exact h

end Langlands.Ngo.Local
