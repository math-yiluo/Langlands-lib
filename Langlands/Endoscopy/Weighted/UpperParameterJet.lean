import Langlands.Endoscopy.Weighted.ParameterJet
import Langlands.Endoscopy.Weighted.PrincipalSquareRoot

/-! # Testing an invariant jet entirely over the upper field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard LocalField toralCoordinate

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 12000

variable {D : BasedDatum} {S : Set D.I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
  {ρ : Γ →* D.datum.Aut} {π : UnramifiedQuotient F Γ}

/-- Congruence within one rational Levi quotient, with coefficients in `k`. -/
def RegularParameter.SameJet (k : Type*) [Field k] [Algebra k (SeparableClosure F)]
    (n : ℕ) (b c : RegularParameter π ρ S) : Prop :=
  ∃ X Y, toralOrbit S X = b.val ∧ toralOrbit S Y = c.val ∧
    LeviInvariantJet k S (algebraicExtensionAddValuation F (SeparableClosure F)) n X Y

theorem RegularParameter.SameJet.at_reps {k : Type*} [Field k] [Algebra k (SeparableClosure F)]
    {n : ℕ} {b c : RegularParameter π ρ S} (h : RegularParameter.SameJet k n b c)
    {X Y : ToralPoint D (SeparableClosure F)} (hx : toralOrbit S X = b.val)
    (hy : toralOrbit S Y = c.val) :
    LeviInvariantJet k S (algebraicExtensionAddValuation F (SeparableClosure F)) n X Y := by
  obtain ⟨X', Y', hx', hy', hj⟩ := h
  intro a ha
  rw [toralValue_invariant k (hx.trans hx'.symm) ha, toralValue_invariant k (hy.trans hy'.symm) ha]
  exact hj a ha

namespace PrimeDescent.UnramifiedStage
variable (P : UnramifiedStage F)
  [Algebra F (SeparableClosure P.K)] [IsScalarTower F P.K (SeparableClosure P.K)]

local notation "Ω" => SeparableClosure F
local notation "L" => SeparableClosure P.K
local notation "ν" => algebraicExtensionAddValuation F Ω
local notation "μ" => algebraicExtensionAddValuation P.K L

/-- The same natural depth can be used on both sides of the closure equivalence. -/
theorem valuation_ge_nat_iff (n : ℕ) (a : Ω) :
    ((n : ℝ) : WithTop ℝ) ≤ μ (P.closureEquiv a) ↔ ((n : ℝ) : WithTop ℝ) ≤ ν a := by
  let t := LocalField.uniformizer F ^ n
  have ht : FML.ord F t = ((n : ℤ) : WithTop ℤ) := by
    unfold t
    rw [(FML.ord F).map_pow, LocalField.ord_uniformizer]
    simp
  have hu : FML.ord P.K (algebraMap F P.K t) = ((n : ℤ) : WithTop ℤ) := (P.ord t).trans ht
  have he := P.valuation_le_iff (algebraMap F Ω t) a
  rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply F P.K L,
    algebraicExtensionAddValuation_base_of_ord_eq P.K L hu,
    algebraicExtensionAddValuation_base_of_ord_eq F Ω ht, Int.cast_natCast] at he
  exact he

variable {k : Type*} [Field k] [Algebra k (SeparableClosure P.K)]

section Compare
variable [Algebra k (SeparableClosure F)]
  (hk : ∀ x : k, P.closureEquiv (algebraMap k (SeparableClosure F) x) =
    algebraMap k (SeparableClosure P.K) x)

include hk in
theorem toralValue_upper (X : ToralPoint D Ω) (a : Ngo.toralAlgebra k D.X) :
    P.closureEquiv (toralValue k X a) = toralValue k (P.values.comp X) a := by
  let e : Ω ≃ₐ[k] L := AlgEquiv.ofRingEquiv (f := P.closureEquiv.toRingEquiv) hk
  have he : e.toAlgHom.comp (toralValue k X) = toralValue k (P.values.comp X) := by
    apply Ngo.toralAlgHom_ext
    intro χ
    rw [AlgHom.comp_apply, toralValue_linear, toralValue_linear]
    rfl
  exact DFunLike.congr_fun he a

include hk in
theorem jet_iff (X : ToralPoint D Ω) (Y : ToralPoint D L) (n : ℕ) :
    LeviInvariantJet k S ν n X (pullValues P.closureEquiv Y) ↔
      LeviInvariantJet k S μ n (P.values.comp X) Y := by
  have he : P.values.comp (pullValues P.closureEquiv Y) = Y :=
    LinearMap.ext fun χ => pullValues_apply P.closureEquiv Y χ
  unfold LeviInvariantJet InvariantJet
  refine forall_congr' fun a => forall_congr' fun _ => ?_
  rw [← P.valuation_ge_nat_iff, map_sub, P.toralValue_upper hk, P.toralValue_upper hk, he]

include hk in
theorem parameterJet_iff (hn : Module.finrank F P.K ≡ 1 [MOD Nat.card Γ]) (n : ℕ)
    (b : RegularParameter π ρ S) (c : RegularParameter (P.quotient π hn) ρ S) :
    P.ParameterJet k n b c ↔ RegularParameter.SameJet k n (P.parameter hn b) c := by
  obtain ⟨X, hx, _⟩ := b.property.1
  obtain ⟨Y, hy, _⟩ := c.property.1
  constructor
  · intro h
    exact ⟨_, _, P.parameter_rep hn hx, hy, (P.jet_iff hk X Y n).mp (h.at_reps hx hy)⟩
  · intro h
    exact ⟨_, _, hx, hy, (P.jet_iff hk X Y n).mpr (h.at_reps (P.parameter_rep hn hx) hy)⟩

end Compare

/-- The finite constants used to compare the two upper parameters may depend on the stage. -/
theorem existsUnique_match_of_sameJet [Finite k]
    {hn : Module.finrank F P.K ≡ 1 [MOD Nat.card Γ]} {n : ℕ}
    {b : RegularParameter π ρ S} {c : RegularParameter (P.quotient π hn) ρ S}
    (h : RegularParameter.SameJet k (Nat.card (leviWeyl D S) * (Nat.card (leviWeyl D S) * n))
      (P.parameter hn b) c)
    (hb : b.Integral) (hc : c.Integral) {X : ToralPoint D Ω} (hx : toralOrbit S X = b.val)
    (hd : RootJetDepth ν X n) (hw : IsUnit (Nat.card D.datum.weylGroup : Ω)) :
    ∃! Y, toralOrbit S Y = c.val ∧ P.ToralMatch n X Y := by
  let _ : Algebra k Ω := (P.closureEquiv.symm.toRingHom.comp (algebraMap k L)).toAlgebra
  have hk : ∀ x : k, P.closureEquiv (algebraMap k Ω x) = algebraMap k L x :=
    fun x => P.closureEquiv.apply_symm_apply (algebraMap k L x)
  exact ((P.parameterJet_iff hk hn _ b c).mpr h).existsUnique_match hb hc hx hd hw

end PrimeDescent.UnramifiedStage
end Langlands.Endoscopy.Weighted
