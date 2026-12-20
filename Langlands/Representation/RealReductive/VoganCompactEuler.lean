import Langlands.Representation.RealReductive.VoganCompactInsertion

/-! # The Euler operator on the compact relative complex -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganThetaParabolic
open Langlands.Archimedean HarishChandraPair ModuleRep UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R)
local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
namespace CompactJet
variable {Q} (J : Q.CompactJet) (τ : VoganCompactType.{u,v,0} R) (n : ℕ)
local notation "S" => Q.compactIntermediatePair.kAlgebra.toSubmodule
local notation "P" => Q.compactTerm τ

/-- Anticommutator of the boundary and insertion in degree `n+1`. -/
def euler (a : U) : Module.End ℂ (P (n+1)).Space :=
  (Q.compactBoundary τ (n+1)).val.comp (J.insertion τ (n+1) a) +
    (J.insertion τ n a).comp ((Q.compactBoundary τ n).val)

theorem euler_apply (a : U) (z : (P (n+1)).Space) :
    J.euler τ n a z = (Q.compactBoundary τ (n+1)).val (J.insertion τ (n+1) a z) +
      J.insertion τ n a ((Q.compactBoundary τ n).val z) := rfl

theorem euler_lie (a : U) (X : R.complexLieAlgebra) (z : (P (n+1)).Space) :
    J.euler τ n a ((P (n+1)).lieAction X z) =
      (P (n+1)).lieAction X (J.euler τ n a z) - J.euler τ n (ι ℂ X * a) z := by
  simp only [euler_apply,insertion_lie,(arrows.intertwines (Q.compactBoundary τ n)).2,
    (arrows.intertwines (Q.compactBoundary τ (n+1))).2,map_sub,map_add]
  exact sub_add_sub_comm _ _ _ _

private theorem symbol_reinsert (x : Fin (n+1) → R.kAlgebra) (v : τ.module.Space)
    (j : Fin (n+1)) : ((-1 : ℤ) ^ (j : ℕ)) • Q.compactSymbol τ (n+1)
      (Fin.cons (x j) (Fin.removeNth j x)) v = Q.compactSymbol τ (n+1) x v := by
  have h := congrArg (fun y => (Q.compactUniversal τ (n+1)).val y v)
    (Fin.insertNth_self_removeNth j x)
  rw [AlternatingMap.map_insertNth, LinearMap.smul_apply] at h
  exact h

set_option maxHeartbeats 800000 in
theorem euler_one_symbol (x : Fin (n+1) → R.kAlgebra) (v : τ.module.Space) :
    J.euler τ n 1 (Q.compactSymbol τ (n+1) x v) =
      (n+1 : ℂ) • Q.compactSymbol τ (n+1) x v := by
  rw [euler_apply,insertion_one_symbol,map_zero,zero_add,compactBoundary_apply]
  simp only [map_add,map_sum,map_zsmul,map_sub,insertion_one_lie_symbol,
    insertion_one_symbol,J.proj_val,sub_zero,smul_zero,Finset.sum_const_zero,add_zero,
    symbol_reinsert,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [← Nat.cast_succ, Nat.cast_smul_eq_nsmul]

variable {W : Type w} [AddCommGroup W] [Module ℂ W]

private theorem boundary_mod (L : (P n).Space →ₗ[ℂ] W)
    (hL : ∀ x v, L (Q.compactSymbol τ n x v) = 0)
    (x : Fin (n+1) → R.kAlgebra) (v : τ.module.Space) :
    L ((Q.compactBoundary τ n).val (Q.compactSymbol τ (n+1) x v)) =
      ∑ j : Fin (n+1), ((-1 : ℤ) ^ (j : ℕ)) • L ((P n).lieAction (x j).val
        (Q.compactSymbol τ n (Fin.removeNth j x) v)) := by
  simp only [compactBoundary_apply,map_add,map_sum,map_zsmul,map_sub,hL,
    smul_zero,Finset.sum_const_zero,add_zero,sub_zero]

set_option maxHeartbeats 800000 in
theorem euler_symbol_mod (L : (P (n+1)).Space →ₗ[ℂ] W)
    (hL : ∀ x v, L (Q.compactSymbol τ (n+1) x v) = 0) (a : U) {Y : R.kAlgebra}
    (ha : J.fieldMap a = (S).mkQ Y) (x : Fin (n+1) → R.kAlgebra) (v : τ.module.Space) :
    L (J.euler τ n a (Q.compactSymbol τ (n+1) x v)) =
      L ((P (n+1)).lieAction Y.val (Q.compactSymbol τ (n+1) x v)) := by
  have hz (b : U) (y : Fin n → R.kAlgebra) (u : τ.module.Space) :
      L (J.insertion τ n b (Q.compactSymbol τ n y u)) = 0 := by
    obtain ⟨Z,hZ⟩ := (S).mkQ_surjective (J.fieldMap b)
    rw [J.insertion_symbol τ n b hZ.symm,hL]
  have hr (j : Fin (n+1)) : Fin.removeNth j.succ (Fin.cons Y x : Fin (n+2) → R.kAlgebra) =
      Fin.cons Y (Fin.removeNth j x) := Fin.cons_comp_succ_succAbove Y x j
  rw [euler_apply,map_add,J.insertion_symbol τ (n+1) a ha,boundary_mod τ (n+1) L hL,
    Fin.sum_univ_succ,← LinearMap.comp_apply L (J.insertion τ n a),
    boundary_mod τ n (L.comp (J.insertion τ n a)) (hz a)]
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.cons_zero,Fin.removeNth_zero,Fin.tail_cons,
    Fin.val_succ,pow_succ,mul_neg_one,neg_smul,Fin.cons_succ,hr,LinearMap.comp_apply,
    insertion_lie,J.insertion_symbol τ n a ha,map_sub,hz,sub_zero,Finset.sum_neg_distrib]
  abel

end CompactJet
end Langlands.RealReductive.VoganThetaParabolic
