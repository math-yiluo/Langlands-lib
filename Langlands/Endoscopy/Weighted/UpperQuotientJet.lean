import Langlands.Endoscopy.Weighted.RationalQuotient

/-! # Rational quotient jets over an unramified stage -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo LocalField

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

variable {ι U V : Type*} [AddCommGroup U] [AddCommGroup V]
  [Module.Free ℤ U] [Module.Finite ℤ U] {P : RootDatum ι U V}
  {k : Type*} [Field k]

/-- A list of valuation bounds on basic invariant coordinates. -/
def SameGeneratorJet {K : Type*} [Field K] [Algebra k K] (T : ToralGenerators k P)
    (v : AddValuation K (WithTop ℝ)) (m : ℕ) (a b : toralInvariants k P →ₐ[k] K) : Prop :=
  ∀ i, ((m : ℝ) : WithTop ℝ) ≤ v (a (T.equiv (MvPolynomial.X i)) - b (T.equiv (MvPolynomial.X i)))

namespace PrimeDescent.UnramifiedStage
variable {D : BasedDatum} {S : Set D.I} {F : Type*} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (Q : UnramifiedStage F) [Algebra F (SeparableClosure Q.K)]
  [IsScalarTower F Q.K (SeparableClosure Q.K)]

local notation "Ω" => SeparableClosure F
local notation "L" => SeparableClosure Q.K
local notation "ν" => algebraicExtensionAddValuation F Ω
local notation "μ" => algebraicExtensionAddValuation Q.K L

theorem leviProduct (S : Set D.I) (X : ToralPoint D Ω) :
    ToralPoint.leviProduct S (Q.values.comp X) = Q.closureEquiv (ToralPoint.leviProduct S X) := by
  unfold ToralPoint.leviProduct
  rw [map_prod]
  rfl

theorem leviJetDepth {X : ToralPoint D Ω} {n : ℕ} (hd : LeviJetDepth S ν X n) :
    LeviJetDepth S μ (Q.values.comp X) n := by
  constructor
  · intro i
    exact lt_of_not_ge (fun he => (hd.roots i).not_ge ((Q.valuation_ge_nat_iff n _).mp he))
  · rw [Q.leviProduct]
    exact lt_of_not_ge (fun he => hd.product.not_ge ((Q.valuation_ge_nat_iff _ _).mp he))

variable [Finite ι] [Module.Free ℤ V] [Module.Finite ℤ V] [P.IsReduced] {B : P.Base}
  {Γ : Type*} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
  {ρ : Γ →* D.datum.Aut} {δ : Γ →* P.Aut} {C : LeviQuotientChart D S P}
  [Finite k] [Algebra k Q.K] [Algebra k (SeparableClosure Q.K)]
  [IsScalarTower k Q.K (SeparableClosure Q.K)]

/-- A rational quotient point close on the basic invariants gives an integral rational
regular parameter and the unique representative matching the chosen lower vector. -/
theorem exists_parameter_of_generatorJet (hC : C.MatchesAction ρ δ)
    (hk : GoodCharacteristic k B) (hw : IsUnit (Nat.card D.datum.weylGroup : Ω))
    {b : RegularParameter π ρ S} (hb : b.Integral) {X : ToralPoint D Ω}
    (hx : toralOrbit S X = b.val) {n : ℕ} (hd : LeviJetDepth S ν X n)
    {hn : Module.finrank F Q.K ≡ 1 [MOD Nat.card Γ]}
    {a : toralInvariants k P →ₐ[k] L} (ha : RationalQuotient (Q.quotient π hn) δ a)
    {T : ToralGenerators k P}
    (hj : SameGeneratorJet T μ (leviJetOrder S n) (C.point k (Q.values.comp X)) a) :
    ∃ c : RegularParameter (Q.quotient π hn) ρ S, c.Integral ∧
      RegularParameter.SameJet k (leviJetOrder S n) (Q.parameter hn b) c ∧
      ∃! Y, toralOrbit S Y = c.val ∧ C.point k Y = a ∧ Q.ToralMatch n X Y := by
  have hx' : ∀ χ, 0 ≤ μ ((Q.values.comp X) χ) :=
    fun χ => (Q.integral_value _).mpr ((b.integral_iff hx).mp hb χ)
  have hw' : IsUnit (Nat.card D.datum.weylGroup : L) := by
    simpa using hw.map Q.closureEquiv
  obtain ⟨Z, ⟨hz, _, hzi, hzr⟩, _⟩ :=
    C.existsUnique_nearby_generators hk hw' hx' (Q.leviJetDepth hd) T hj
  let c := LeviQuotientChart.parameter hC hk ha hz hzr
  have hzc : toralOrbit S Z = c.val := rfl
  have hc := (c.integral_iff hzc).mpr hzi
  have hjet : RegularParameter.SameJet k (leviJetOrder S n) (Q.parameter hn b) c := by
    refine ⟨_, Z, Q.parameter_rep hn hx, hzc, (C.jet_iff k μ _ _ _).mpr ?_⟩
    rw [hz]
    exact JetValues.of_polynomial (by simp) T.equiv (fun i => C.integral k hx' _) hj
  obtain ⟨Y, ⟨hy, hmatch⟩, hu⟩ := Q.existsUnique_match_of_sameJet (n := n) hjet hb hc hx hd.roots hw
  exact ⟨c, hc, hjet, Y, ⟨hy, (C.point_eq k (hy.trans hzc.symm)).trans hz, hmatch⟩,
    fun W h => hu W ⟨h.1, h.2.2⟩⟩

end PrimeDescent.UnramifiedStage
end Langlands.Endoscopy.Weighted
