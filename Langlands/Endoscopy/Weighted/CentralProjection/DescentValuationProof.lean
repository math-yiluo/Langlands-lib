import Langlands.Endoscopy.Weighted.CentralProjection.DescentValuation
import Langlands.Endoscopy.Weighted.CentralProjection.IsogenyDenominatorProof
import Langlands.Endoscopy.Weighted.CentralProjection.ToralValuationProof
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Differential transport and positivity at every central projection -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.CentralProjection

open Nonstandard Module ValuativeRel

universe i u v w

variable {E : Type u} [Field E] [ValuativeRel E] {p : ℕ}
  [CharP (IsLocalRing.ResidueField (valuation E).integer) p]

private theorem dual_rank (Y : Type*) [AddCommGroup Y] [Free ℤ Y] [Module.Finite ℤ Y] :
    finrank ℤ (Dual ℤ Y) = finrank ℤ Y := by
  classical
  exact (Free.chooseBasis ℤ Y).toDualEquiv.symm.finrank_eq

/-- The character and cocharacter lattices of a root datum have the same rank. -/
theorem datum_rank (D : BasedDatum) : finrank ℤ D.Y = finrank ℤ D.X := by
  exact (dual_rank D.Y).symm.trans D.datum.toPerfPair.finrank_eq.symm

include p in
private theorem precomp_bijective {X Y : Type v} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) (hi : Function.Injective f) (hf : UnitCokernel p f) :
    Function.Bijective (fun y : Y →+ E => y.comp f) := by
  obtain ⟨n, hn, hn'⟩ := hf
  have hu := (toralValuation.{u,v} (E := E) p).1 n hn
  have hnE : (n : E) ≠ 0 := by
    intro he
    rw [he, map_zero] at hu
    exact zero_ne_one hu
  choose g hg using hn'
  constructor
  · intro a b he
    ext y
    have h : a (f (g y)) = b (f (g y)) := DFunLike.congr_fun he (g y)
    rw [hg, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at h
    exact mul_left_cancel₀ hnE h
  · intro x
    have hzero : g 0 = 0 := hi (by rw [hg, nsmul_zero, map_zero])
    have hadd (a b : Y) : g (a + b) = g a + g b := hi (by
      rw [hg, map_add, hg, hg, smul_add])
    let y : Y →+ E :=
      { toFun := fun a => x (g a) / (n : E)
        map_zero' := by rw [hzero, map_zero, zero_div]
        map_add' := fun a b => by rw [hadd, map_add, add_div] }
    refine ⟨y, ?_⟩
    ext a
    have hga : g (f a) = n • a := hi (by rw [hg, map_nsmul])
    change x (g (f a)) / (n : E) = x a
    rw [hga, map_nsmul, nsmul_eq_mul, mul_div_cancel_left₀ _ hnE]

omit [ValuativeRel E] in
private theorem pair_bijective {X Y : Type v} [AddCommGroup X] [AddCommGroup Y] :
    Function.Bijective (fun t : (X →+ E) × (Y →+ E) => t.1.coprod t.2) := by
  constructor
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    refine Prod.ext ?_ ?_
    · ext x
      simpa using DFunLike.congr_fun h (x, 0)
    · ext y
      simpa using DFunLike.congr_fun h (0, y)
  · intro t
    refine ⟨(t.comp (AddMonoidHom.inl X Y), t.comp (AddMonoidHom.inr X Y)), ?_⟩
    ext ⟨x, y⟩
    change t (x, 0) + t (0, y) = t (x, y)
    rw [← map_add]
    simp

private theorem central_stage (hp : p.Prime) (D : BasedDatum.{i,v,v})
    (hr : finrank ℤ D.Y + 1 < p) : Function.Bijective (centralDifferential D E) ∧
    ∀ (x : D.X →+ E) (z : CenterTangent D E) (d : CoverTangent D E),
      Splits (centralPull D) x z d → (Positive x ↔ Positive z ∧ Positive d) := by
  obtain ⟨hn, hl⟩ := (isogenyDenominator.{i,v,v,v,0} p hp).2 D hr
  have hf : UnitCokernel p (centralPull D) := ⟨_, hn, hl⟩
  exact ⟨(precomp_bijective (E := E) _ (centralPull_injective D) hf).comp pair_bijective,
    (toralValuation.{u,v} (E := E) p).2.2 _ hf⟩

private theorem projections (hp : p.Prime) {X : Type v} [AddCommGroup X]
    (hr : finrank ℤ X + 1 < p) {x : X →+ E} (hx : Positive x) : PositiveProjections.{i} x := by
  intro L e z d hs
  have hrL : finrank ℤ L.Y + 1 < p := by rw [datum_rank, e.toIntLinearEquiv.finrank_eq]; exact hr
  exact ((central_stage hp L hrL).2 _ _ _ hs).mp fun χ => hx (e χ)

/-- The ranks at the ends of the descent chain are bounded by the original rank. -/
theorem descent_rank_bounds {Y : Type v} {Γ : Type w} [AddCommGroup Y]
    [Free ℤ Y] [Module.Finite ℤ Y] [Group Γ] (ρ : Representation ℤ Γ Y)
    (hr : finrank ℤ Y + 1 < p) (M G H : BasedDatum.{i,v,v})
    (eM : ρ.dual.invariants ≃+ M.X) (eG : Dual ℤ ρ.invariants ≃+ G.X)
    (eH : H.X ≃+ Dual ℤ (corootLattice G)) :
    finrank ℤ M.X + 1 < p ∧ finrank ℤ G.Y + 1 < p ∧ finrank ℤ H.X + 1 < p := by
  have rm : finrank ℤ M.X + 1 < p := by
    rw [← eM.toIntLinearEquiv.finrank_eq]
    exact lt_of_le_of_lt (Nat.add_le_add_right ρ.dual.invariants.finrank_le 1)
      (by rwa [dual_rank])
  have rg : finrank ℤ G.Y + 1 < p := by
    rw [datum_rank, ← eG.toIntLinearEquiv.finrank_eq, dual_rank]
    exact lt_of_le_of_lt (Nat.add_le_add_right ρ.invariants.finrank_le 1) hr
  have rh : finrank ℤ H.X + 1 < p := by
    rw [eH.toIntLinearEquiv.finrank_eq, dual_rank]
    exact lt_of_le_of_lt (Nat.add_le_add_right (corootLattice G).finrank_le 1) rg
  exact ⟨rm, rg, rh⟩

theorem descentValuation : DescentValuationStatement.{i,u,v,w} := by
  intro E _ _ p _ hp
  refine ⟨central_stage hp, ?_⟩
  intro Y Γ _ _ _ _ _ ρ hρ hr
  obtain ⟨hn, hl⟩ := (isogenyDenominator.{i,v,v,v,w} p hp).1 ρ hρ hr
  have hf : UnitCokernel p (fixedPull ρ) := ⟨_, hn, hl⟩
  have hpos := ((toralValuation.{u,v} (E := E) p).2.1 _).2 hf
  refine ⟨precomp_bijective _ (fixedPull_injective ρ) hf, hpos, ?_⟩
  intro M G H eM eG eH m g z d he hs hm
  obtain ⟨rm, rg, rh⟩ := descent_rank_bounds ρ hr M G H eM eG eH
  have hg : Positive g := by
    have ht : Positive (g.comp eG.toAddMonoidHom) := (hpos _).mp (he ▸
      (show Positive (m.comp eM.toAddMonoidHom) from fun χ => hm (eM χ)))
    intro χ
    obtain ⟨ψ, rfl⟩ := eG.surjective χ
    exact ht ψ
  obtain ⟨hz, hd⟩ := ((central_stage hp G rg).2 _ _ _ hs).mp hg
  have hh : Positive (d.comp eH.toAddMonoidHom) := fun χ => hd (eH χ)
  refine ⟨projections hp rm hm, hg, hz, hd, hh, projections hp rh hh, ?_⟩
  intro zm dm zh dh sm sh
  obtain ⟨hzm, hdm⟩ := ((central_stage hp M (by rwa [datum_rank])).2 _ _ _ sm).mp hm
  exact ⟨hzm, hdm,
    ((central_stage hp H (by rwa [datum_rank])).2 _ _ _ sh).mp hh⟩

end Langlands.Endoscopy.Weighted.CentralProjection
