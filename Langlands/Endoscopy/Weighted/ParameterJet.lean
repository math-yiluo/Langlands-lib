import Langlands.Endoscopy.Weighted.ToralMatch

/-! # Unique nearby representatives of regular parameters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard LocalField toralCoordinate

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 12000

variable {D : BasedDatum} {S : Set D.I}

theorem toralValue_invariant (k : Type*) [Field k] {K : Type*} [Field K] [Algebra k K]
    {X Y : ToralPoint D K} (h : toralOrbit S X = toralOrbit S Y)
    {a : Ngo.toralAlgebra k D.X} (ha : ∀ w, leviAction k S w a = a) :
    toralValue k X a = toralValue k Y a := by
  obtain ⟨w, hw, rfl⟩ := toralOrbit_eq_iff.mp h
  rw [toralValue_weylPoint k S ⟨w, hw⟩, AlgHom.comp_apply, ha]

namespace PrimeDescent.UnramifiedStage

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
  {ρ : Γ →* D.datum.Aut} {π : UnramifiedQuotient F Γ}
  (P : UnramifiedStage F)
  [Algebra F (SeparableClosure P.K)] [IsScalarTower F P.K (SeparableClosure P.K)]
  {π' : UnramifiedQuotient P.K Γ}

local notation "Ω" => SeparableClosure F
local notation "L" => SeparableClosure P.K
local notation "ν" => algebraicExtensionAddValuation F Ω

/-- Congruence of quotient parameters, measured after identifying the closures. -/
def ParameterJet (k : Type*) [Field k] [Algebra k Ω] (n : ℕ)
    (b : RegularParameter π ρ S) (b' : RegularParameter π' ρ S) : Prop :=
  ∃ X Y, toralOrbit S X = b.val ∧ toralOrbit S Y = b'.val ∧
    LeviInvariantJet k S ν n X (pullValues P.closureEquiv Y)

namespace ParameterJet
variable {P} {k : Type*} [Field k] [Algebra k (SeparableClosure F)] {n : ℕ}
  {b : RegularParameter π ρ S} {b' : RegularParameter π' ρ S}
  {X : ToralPoint D (SeparableClosure F)} {Y : ToralPoint D (SeparableClosure P.K)}

private theorem pull_orbit {Y Z : ToralPoint D L} (h : toralOrbit S Y = toralOrbit S Z) :
    toralOrbit S (pullValues P.closureEquiv Y) = toralOrbit S (pullValues P.closureEquiv Z) := by
  obtain ⟨w, hw, rfl⟩ := toralOrbit_eq_iff.mp h
  exact toralOrbit_eq_iff.mpr ⟨w, hw, rfl⟩

theorem at_reps (h : P.ParameterJet k n b b') (hx : toralOrbit S X = b.val)
    (hy : toralOrbit S Y = b'.val) :
    LeviInvariantJet k S ν n X (pullValues P.closureEquiv Y) := by
  obtain ⟨X', Y', hx', hy', hj⟩ := h
  intro a ha
  rw [toralValue_invariant k (hx.trans hx'.symm) ha,
    toralValue_invariant k (pull_orbit (P := P) (hy.trans hy'.symm)) ha]
  exact hj a ha

theorem scalar (P : UnramifiedStage F) [Algebra F (SeparableClosure P.K)]
    [IsScalarTower F P.K (SeparableClosure P.K)] (b : RegularParameter π ρ S)
    (hn : Module.finrank F P.K ≡ 1 [MOD Nat.card Γ]) :
    P.ParameterJet k n b (P.parameter hn b) := by
  obtain ⟨X, hx, _⟩ := b.property.1
  refine ⟨X, _, hx, P.parameter_rep hn hx, ?_⟩
  have he : pullValues P.closureEquiv (P.values.comp X) = X :=
    LinearMap.ext fun χ => P.closureEquiv.symm_apply_apply (X χ)
  rw [he]
  intro a _
  simp

theorem unique_match
    (hv : ∀ d : ℕ, d ∣ Nat.card D.datum.weylGroup → ν (d : Ω) = 0)
    {Z : ToralPoint D L} (he : toralOrbit S Y = toralOrbit S Z)
    (hy : P.ToralMatch n X Y) (hz : P.ToralMatch n X Z) : Y = Z := by
  have hp := hy.roots.unique hv (pull_orbit (P := P) he) hy.jet hz.jet
  ext χ
  rw [← pullValues_apply P.closureEquiv Y, ← pullValues_apply P.closureEquiv Z, hp]

/-- At a depth determined by the lower vector and the Levi Weyl order there
is a unique representative in the upper orbit matching that vector. -/
theorem existsUnique_match [Finite k]
    (h : P.ParameterJet k (Nat.card (leviWeyl D S) * (Nat.card (leviWeyl D S) * n)) b b')
    (hb : b.Integral) (hb' : b'.Integral) (hx : toralOrbit S X = b.val)
    (hd : RootJetDepth ν X n) (hw : IsUnit (Nat.card D.datum.weylGroup : Ω)) :
    ∃! Y, toralOrbit S Y = b'.val ∧ P.ToralMatch n X Y := by
  obtain ⟨Y, hy, _⟩ := b'.property.1
  have hy' : ∀ χ, 0 ≤ ν (pullValues P.closureEquiv Y χ) := by
    intro χ
    rw [← P.integral_value]
    change 0 ≤ algebraicExtensionAddValuation P.K L (P.closureEquiv _)
    rw [pullValues_apply]
    exact (b'.integral_iff hy).mp hb' χ
  obtain ⟨w, hc⟩ := (h.at_reps hx hy).exists_weylPoint ((b.integral_iff hx).mp hb) hy' hw
  have he : toralOrbit S (weylPoint w.val Y) = b'.val := by
    rw [← hy, eq_comm]
    exact toralOrbit_eq_iff.mpr ⟨w.val, w.property, rfl⟩
  have hm : P.ToralMatch n X (weylPoint w.val Y) := ⟨hd, hc⟩
  refine ⟨_, ⟨he, hm⟩, fun Z hz => ?_⟩
  exact unique_match (RootJetDepth.weyl_orders k hw) (hz.1.trans he.symm) hz.2 hm

end ParameterJet
end PrimeDescent.UnramifiedStage
end Langlands.Endoscopy.Weighted
