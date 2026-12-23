import Langlands.Endoscopy.Weighted.ToralEquation
import Langlands.Endoscopy.Weighted.TameQuotientJet
import Langlands.Endoscopy.Weighted.ScalarIdentity

/-! # Descent from parameters prescribed by jets of basic invariants -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo PrimeDescent LocalField
open scoped ValuativeRel

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 14000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : BasedDatum}
    {Γ : Type v} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
    {ι U W : Type*} [AddCommGroup U] [AddCommGroup W]
    {P : RootDatum ι U W} [Finite ι] [Module.Free ℤ U] [Module.Finite ℤ U]
    {k : Type*} [Field k] {C : LeviQuotientChart D S P}
local notation "Ω" => SeparableClosure F

theorem LeviQuotientChart.Represents.unique_of_unit [Algebra k Ω]
    (hw : IsUnit (Nat.card D.datum.weylGroup : Ω))
    {a : toralInvariants k P →ₐ[k] Ω} {b c : RegularParameter π ρ S}
    (hb : C.Represents a b) (hc : C.Represents a c) : b = c := by
  apply LeviQuotientChart.Represents.unique (C.regularFibres_of_unit k hw) _ hb hc
  obtain ⟨X, hx, hreg⟩ := b.property.1
  rw [← hb X hx, C.point_discriminant]
  exact ToralPoint.leviProduct_ne_zero hreg

namespace RootInduction.LocalData
variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M} {A : InducedDiagram E}
    {L : E.LocalData A π e} {b : RegularParameter π ρ S}
    {X : ToralPoint D (SeparableClosure F)} {n : ℕ}

namespace ScalarDiagram
variable {Q : UnramifiedStage F} [Algebra F (SeparableClosure Q.K)]
    [IsScalarTower F Q.K (SeparableClosure Q.K)]
    {hn : Module.finrank F Q.K ≡ 1 [MOD Nat.card Γ]}
    (R : L.ScalarDiagram b Q (Q.parameter hn b))
local notation "K" => SeparableClosure Q.K

/-- An upper solution at a toral representative matching the prescribed lower jet. -/
def NearbySolution (X : ToralPoint D Ω) (n : ℕ) : Prop :=
  ∃ (c : RegularParameter (Q.quotient π hn) ρ S) (Y : ToralPoint D K),
    toralOrbit S Y = c.val ∧ Q.ToralMatch n X Y ∧ R.data.Equation c

theorem equation_of_nearbySolution (p : ℕ) [Fact p.Prime] [CharP F p]
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup)
    (hx : toralOrbit S X = b.val) (hd : L.DiagramDepth b X n)
    (h : R.NearbySolution X n) : R.data.Equation (Q.parameter hn b) := by
  let : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  let := ZMod.algebra Ω p
  have hu : IsUnit (Nat.card D.datum.weylGroup : Ω) := by
    rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff Ω p]
  obtain ⟨c, Y, hy, hm, hc⟩ := h
  exact (R.equation_iff_of_match hx hd (RootJetDepth.weyl_orders (ZMod p) hu) hy hm).mpr hc

variable [Finite k] [Algebra k Q.K] [Algebra k (SeparableClosure Q.K)]
    [IsScalarTower k Q.K (SeparableClosure Q.K)] {δ : Γ →* P.Aut}
    {a : toralInvariants k P →ₐ[k] (SeparableClosure Q.K)} {T : ToralGenerators k P}
    (hC : C.MatchesAction ρ δ) (hw : IsUnit (Nat.card D.datum.weylGroup : SeparableClosure F))
    (hb : b.Integral) (hx : toralOrbit S X = b.val) (hd : L.DiagramDepth b X n)
    (ha : RationalQuotient (Q.quotient π hn) δ a)
    (hj : SameGeneratorJet T (algebraicExtensionAddValuation Q.K (SeparableClosure Q.K))
      (leviJetOrder S n) (C.point k (Q.values.comp X)) a)

include hC hw hb hx hd ha hj in
theorem nearbySolution_of_tameJet {c : RegularParameter (Q.quotient π hn) ρ S}
    (hc : C.Represents a c) (he : R.data.Equation c) : R.NearbySolution X n := by
  have hw' : IsUnit (Nat.card D.datum.weylGroup : K) := by
    simpa using hw.map Q.closureEquiv
  obtain ⟨c', ⟨hc', _, _, hy⟩, _⟩ :=
    Q.existsUnique_parameter_of_tameJet hC hw hb hx hd.jet ha hj
  obtain ⟨Y, ⟨hY, hm⟩, _⟩ := hy
  exact ⟨c', Y, hY, hm, (hc.unique_of_unit hw' hc') ▸ he⟩

include hC hw hb hx hd ha hj in
theorem existsUnique_equation_of_tameJet :
    ∃! c : RegularParameter (Q.quotient π hn) ρ S, C.Represents a c ∧ c.Integral ∧
      RegularParameter.SameJet k (leviJetOrder S n) (Q.parameter hn b) c ∧
      (R.data.Equation (Q.parameter hn b) ↔ R.data.Equation c) := by
  have hw' : IsUnit (Nat.card D.datum.weylGroup : K) := by
    simpa using hw.map Q.closureEquiv
  obtain ⟨c, ⟨hc, hi, hs, hy⟩, _⟩ :=
    Q.existsUnique_parameter_of_tameJet hC hw hb hx hd.jet ha hj
  obtain ⟨Y, ⟨hY, hm⟩, _⟩ := hy
  let : Algebra k Ω :=
    (Q.closureEquiv.symm.toRingEquiv.toRingHom.comp (algebraMap k K)).toAlgebra
  exact ⟨c, ⟨hc, hi, hs, R.equation_iff_of_match hx hd (RootJetDepth.weyl_orders k hw) hY hm⟩,
    fun _ h => h.1.unique_of_unit hw' hc⟩

end ScalarDiagram

/-- A solution in the prescribed neighbourhood at every sufficiently large
admissible stage suffices to descend the equation to the original parameter. -/
theorem equation_of_nearby_stages (L : E.LocalData A π e) (b : RegularParameter π ρ S)
    (p : ℕ) [Fact p.Prime] [CharP F p] (hw : ¬ p ∣ Nat.card D.datum.weylGroup)
    (hU : L.U.Normalized) (hUi : ∀ i, (L.Ui i).Normalized)
    (hx : toralOrbit S X = b.val) (hd : L.DiagramDepth b X n)
    (N m : ℕ) (hm : 0 < m)
    (large : ∀ (Q : UnramifiedStage F) [CharP Q.K p]
        [Algebra F (SeparableClosure Q.K)] [IsScalarTower F Q.K (SeparableClosure Q.K)]
        (hn : Module.finrank F Q.K ≡ 1 [MOD Nat.card Γ]),
      Module.finrank F Q.K ≡ 1 [MOD L.diagramPeriod b] →
      Module.finrank F Q.K ≡ 1 [MOD m] → N < residueCardinality Q.K →
      InfinityCartan D (ResidueField Q.K) →
      ∃ R : L.ScalarDiagram b Q (Q.parameter hn b), R.NearbySolution X n) :
    L.Equation b := by
  refine L.equation_of_large_stages b p hw hU hUi N m hm ?_
  intro Q _ _ _ hn hr hq hN hi
  obtain ⟨R, hR⟩ := large Q hn hr hq hN hi
  exact ⟨R, R.equation_of_nearbySolution p hw hx hd hR⟩

/-- It suffices to find one upper solution near each integral parameter at
each large admissible stage. The modulus and residue bound can vary with
the parameter and the depth. -/
theorem standard_of_nearby_stages (L : E.LocalData A π e) (p : ℕ) [Fact p.Prime] [CharP F p]
    (large : (¬ p ∣ Nat.card D.datum.weylGroup) → (¬ p ∣ Nat.card Γ) →
      E.HasChamber → InvariantFrame σ e → L.U.Normalized → (∀ i, (L.Ui i).Normalized) →
      ∀ (b : RegularParameter π ρ S), b.Integral → ∀ X : ToralPoint D Ω, toralOrbit S X = b.val →
      ∀ n : ℕ, 0 < n → L.DiagramDepth b X n →
      ∃ N m : ℕ, 0 < m ∧ ∀ (Q : UnramifiedStage F) [CharP Q.K p]
        [Algebra F (SeparableClosure Q.K)] [IsScalarTower F Q.K (SeparableClosure Q.K)]
        (hn : Module.finrank F Q.K ≡ 1 [MOD Nat.card Γ]),
        Module.finrank F Q.K ≡ 1 [MOD L.diagramPeriod b] →
        Module.finrank F Q.K ≡ 1 [MOD m] → N < residueCardinality Q.K →
        InfinityCartan D (ResidueField Q.K) →
        ∃ R : L.ScalarDiagram b Q (Q.parameter hn b), R.NearbySolution X n) :
    StandardLocalIdentity L p := by
  intro hw hg hc hf hu hi b
  obtain ⟨X, hx, _⟩ := b.val.property.1
  obtain ⟨n, hn, hd⟩ :=
    ((Filter.eventually_gt_atTop 0).and (L.eventually_diagramDepth b.val hx)).exists
  obtain ⟨N, m, hm, hs⟩ := large hw hg hc hf hu hi b.val b.property X hx n hn hd
  exact L.equation_of_nearby_stages b.val p hw hu hi hx hd N m hm hs

end RootInduction.LocalData
end Langlands.Endoscopy.Weighted
