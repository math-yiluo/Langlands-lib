import Langlands.Endoscopy.Weighted.PairedToralJets
import Langlands.Endoscopy.Weighted.PairedLeviCuts
import Langlands.Endoscopy.Weighted.InfinityCartan
import Langlands.Endoscopy.Weighted.TransverseOrders

/-! # Root valuations on paired toral representatives -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Langlands.Ngo.Nonstandard LocalField PairedCut
open scoped ValuativeRel

universe u v t
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 14000

variable {Γ : Type v} [Group Γ] [Finite Γ] {A B : BasedDatum} {ψ : Isogeny A B}
  {ρ : CommonAction ψ Γ} {M : LeviPair ρ} {p : ℕ} [Fact p.Prime]

namespace PairedPoint

private theorem prime_scales (hp : ψ.LatticeCompatible p) (hw : ¬ p ∣ Nat.card A.datum.weylGroup)
    (j : B.I) : ¬ p ∣ (scale ψ j).den ∧ ¬ p ∣ (scale ψ j).num.natAbs := by
  have hd := orderOf_dvd_natCard (RootPairing.weylGroup.ofIdx A.datum (index ψ j))
  rw [orderOf_eq_prime (Ngo.ToralWeyl.reflection_sq A.datum (index ψ j))
    (Ngo.ToralWeyl.reflection_ne A.datum (index ψ j))] at hd
  obtain ⟨n, f, g, hn, hf, hg⟩ := denominator ψ p ((padicComparison ψ p).mpr hp)
  have ht : ¬ p ∣ 2 * n := fun h => ((Fact.out : p.Prime).dvd_mul.mp h).elim
    (fun h₂ => hw (h₂.trans hd)) hn
  have hb : RootScaleBounds ψ (index ψ j) j (scale ψ j) :=
    ((rootScaling ψ).choose_spec.choose_spec j).2
  exact ⟨fun h => ht (h.trans (hb.1 n ⟨_, (hf _).symm⟩)),
    fun h => ht (h.trans (hb.2 n ⟨_, (hg _).symm⟩))⟩

/-- Evaluate the character graph on both cleared multiples of a root. -/
theorem root_relation {K : Type*} [Field K] {X : ToralPoint A K} {Y : ToralPoint B K}
    (h : PairedPoint ψ X Y) (j : B.I) :
    ((scale ψ j).den : K) * Y (B.datum.root j) =
      ((scale ψ j).num : K) * X (A.datum.root (index ψ j)) := by
  rw [← nsmul_eq_mul, ← zsmul_eq_mul, ← map_nsmul, ← map_zsmul]
  apply h
  rw [map_nsmul, map_nsmul, map_zsmul, (scales ψ j).2, ← Nat.cast_smul_eq_nsmul ℚ,
    smul_smul, Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]

theorem root_order {K : Type*} [Field K] [CharP K p] {X : ToralPoint A K} {Y : ToralPoint B K}
    (h : PairedPoint ψ X Y) (hp : ψ.LatticeCompatible p) (hw : ¬ p ∣ Nat.card A.datum.weylGroup)
    (v : AddValuation K (WithTop ℝ)) (j : B.I) :
    v (Y (B.datum.root j)) = v (X (A.datum.root (index ψ j))) := by
  let := ZMod.algebra K p
  have hv (n : ℕ) (hn : ¬ p ∣ n) : v (n : K) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) K)]
    exact LeviInvariantJet.constant (ZMod p) v (by rwa [Ne, ZMod.natCast_eq_zero_iff])
  obtain ⟨hd, hn⟩ := prime_scales hp hw j
  have hi : v ((scale ψ j).num : K) = 0 := by
    have hh := hv _ hn
    rcases Int.natAbs_eq (scale ψ j).num with he | he
    · rwa [he, Int.cast_natCast]
    · rwa [he, Int.cast_neg, Int.cast_natCast, AddValuation.map_neg]
  have he := congrArg v (h.root_relation j)
  rwa [AddValuation.map_mul, AddValuation.map_mul, hv _ hd, hi, zero_add, zero_add] at he

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharP F p] {X : ToralPoint A (SeparableClosure F)} {Y : ToralPoint B (SeparableClosure F)}
  (h : PairedPoint ψ X Y) (hp : ψ.LatticeCompatible p) (hw : ¬ p ∣ Nat.card A.datum.weylGroup)

local notation "ν" => algebraicExtensionAddValuation F (SeparableClosure F)

include h hp hw in
theorem local_order (j : B.I) : ν (Y (B.datum.root j)) = ν (X (A.datum.root (index ψ j))) := by
  have : CharP (SeparableClosure F) p := charP_of_injective_algebraMap
    (algebraMap F (SeparableClosure F)).injective p
  exact h.root_order hp hw _ j

include h hp hw in
theorem unitOutside (M : LeviPair ρ) (hu : ToralPoint.UnitOutside F X M.first) :
    ToralPoint.UnitOutside F Y M.second := by
  intro j hj
  rw [h.local_order hp hw]
  exact hu _ (by rwa [second M] at hj)

include h hp hw in
theorem transverse (M : LeviPair ρ) (j : B.I)
    (ht : ToralPoint.Transverse F X M.first (index ψ j)) :
    ToralPoint.Transverse F Y M.second j := by
  have hj : j ∉ M.second := by rw [second M]; exact ht.outside
  have hs : ν (Y (B.datum.root j)) = 1 := (h.local_order hp hw j).trans ht.simple
  let j' := B.datum.reflectionPerm j j
  have hj' : j' ∉ M.second := by
    obtain ⟨z, hz⟩ := M.levi₂.1
    rw [hz] at hj ⊢
    simpa only [j', Set.mem_ofPred_eq, B.datum.root_reflectionPerm,
      B.datum.reflection_apply_self, map_neg, LinearMap.neg_apply, neg_eq_zero] using hj
  have he : index ψ j' = A.datum.reflectionPerm (index ψ j) (index ψ j) := by
    by_contra hn
    have hne : index ψ j' ≠ index ψ j := by
      intro heq
      have hx : B.datum.reflectionPerm j j = j := (index ψ).injective heq
      have hx' := B.datum.pairing_reflectionPerm_self_left j j
      rw [hx, B.datum.pairing_same] at hx'
      norm_num at hx'
    have hu := (h.local_order hp hw j').trans (ht.unit _ (by rwa [second M] at hj') hne hn)
    rw [show B.datum.root j' = - B.datum.root j from B.datum.root_eq_neg_iff.mpr rfl,
      map_neg, AddValuation.map_neg, hs] at hu
    exact one_ne_zero hu
  refine ⟨hj, hs, fun k hk hne hne' => ?_⟩
  rw [h.local_order hp hw]
  exact ht.unit _ (by rwa [second M] at hk) ((index ψ).injective.ne hne)
    (by rw [← he]; exact (index ψ).injective.ne hne')

include h hp hw in
/-- At a place with restricted monodromy every paired representative of an
integral regular parameter again represents an integral regular parameter. -/
theorem integral_parameter {Δ : Type t} [Group Δ] [Finite Δ] {δ : UnramifiedQuotient F Δ}
    (M : LeviPair ρ) (f : Δ →* Γ) {b : RegularParameter δ (ρ.first.comp f) M.first}
    (hx : toralOrbit M.first X = b.val) (hb : b.Integral) :
    ∃ c : RegularParameter δ (ρ.second.comp f) M.second, toralOrbit M.second Y = c.val ∧ c.Integral := by
  have : CharP (SeparableClosure F) p := charP_of_injective_algebraMap
    (algebraMap F (SeparableClosure F)).injective p
  have hy : ToralRegular Y := by
    intro j
    apply (ν).ne_top_iff.mp
    rw [h.local_order hp hw]
    exact (ν).ne_top_iff.mpr (toralRegular_of_toralOrbit b hx _)
  have hf (σ : Gal(SeparableClosure F/F)) :=
    h.fixed hp M (f (δ.proj σ)) (galoisValues σ) (by rw [hx]; exact b.property.2 σ)
  exact ⟨⟨_, ⟨Y, rfl, hy⟩, hf⟩, rfl, ⟨Y, rfl, h.lower_bound hp _ ((b.integral_iff hx).mp hb)⟩⟩

end PairedPoint
end Langlands.Endoscopy.Weighted
