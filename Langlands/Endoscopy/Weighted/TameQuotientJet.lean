import Langlands.Endoscopy.Weighted.TameLeviFibre

/-! # Rational parameters from jets under the Weyl order hypothesis -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo LocalField

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

variable {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {P : RootDatum ι U V}
  {D : BasedDatum} {S : Set D.I} {Γ : Type*} [Group Γ] [Finite Γ]
  {ρ : Γ →* D.datum.Aut} {δ : Γ →* P.Aut} {C : LeviQuotientChart D S P}
  {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ} {k : Type*} [Field k]

local notation "Ω" => SeparableClosure F
local notation "ν" => algebraicExtensionAddValuation F Ω

namespace LeviQuotientChart
variable [Algebra k (SeparableClosure F)]

/-- Evaluation on every vector of the parameter gives the specified quotient point. -/
def Represents (C : LeviQuotientChart D S P) (a : toralInvariants k P →ₐ[k] Ω)
    (c : RegularParameter π ρ S) : Prop :=
  ∀ Y, toralOrbit S Y = c.val → C.point k Y = a

variable [Algebra k F] [IsScalarTower k F (SeparableClosure F)] [Finite ι]
  {a : toralInvariants k P →ₐ[k] (SeparableClosure F)}

theorem fixed_of_regularFibres (hf : C.RegularFibres k Ω) (hC : C.MatchesAction ρ δ)
    (ha : RationalQuotient π δ a) (hd : a (rootDiscriminant k P) ≠ 0)
    {Y : ToralPoint D Ω} (hy : C.point k Y = a) (τ : Gal(Ω/F)) :
    (toralOrbit S Y).IsFixedBy (ρ (π.proj τ)).weightEquiv (galoisValues τ) := by
  intro Z hz
  have he := (C.point_eq k hz).trans hy
  refine (hf a hd).2 _ _ ?_ hy
  apply AlgHom.ext
  intro f
  let d := δ (π.proj τ)
  let g := invariantTransport k P d⁻¹ f
  have hg : invariantTransport k P (δ (π.proj τ)) g = f := by
    change (invariantTransport k P d * invariantTransport k P d⁻¹) f = f
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [← hg, point_change hC, he, ha τ]

omit [Algebra k F] [IsScalarTower k F (SeparableClosure F)] in
theorem Represents.unique (hf : C.RegularFibres k Ω) (hd : a (rootDiscriminant k P) ≠ 0)
    {c c' : RegularParameter π ρ S} (h : C.Represents a c) (h' : C.Represents a c') : c = c' := by
  obtain ⟨Y, hy, _⟩ := c.property.1
  obtain ⟨Z, hz, _⟩ := c'.property.1
  exact Subtype.ext (hy.symm.trans (((hf a hd).2 Y Z (h Y hy) (h' Z hz)).trans hz))

end LeviQuotientChart

namespace PrimeDescent.UnramifiedStage
variable (Q : UnramifiedStage F) [Algebra F (SeparableClosure Q.K)]
  [IsScalarTower F Q.K (SeparableClosure Q.K)]
  [Finite ι] [Module.Free ℤ U] [Module.Finite ℤ U]
  [Finite k] [Algebra k Q.K] [Algebra k (SeparableClosure Q.K)]
  [IsScalarTower k Q.K (SeparableClosure Q.K)]

local notation "L" => SeparableClosure Q.K
local notation "μ" => algebraicExtensionAddValuation Q.K L

/-- At a tame prime the prescribed invariant jet determines a matching representative
of the unique parameter representing the given rational quotient point. -/
theorem existsUnique_parameter_of_tameJet (hC : C.MatchesAction ρ δ)
    (hw : IsUnit (Nat.card D.datum.weylGroup : Ω))
    {b : RegularParameter π ρ S} (hb : b.Integral) {X : ToralPoint D Ω}
    (hx : toralOrbit S X = b.val) {n : ℕ} (hd : LeviJetDepth S ν X n)
    {hn : Module.finrank F Q.K ≡ 1 [MOD Nat.card Γ]}
    {a : toralInvariants k P →ₐ[k] L} (ha : RationalQuotient (Q.quotient π hn) δ a)
    {T : ToralGenerators k P}
    (hj : SameGeneratorJet T μ (leviJetOrder S n) (C.point k (Q.values.comp X)) a) :
    ∃! c : RegularParameter (Q.quotient π hn) ρ S, C.Represents a c ∧ c.Integral ∧
      RegularParameter.SameJet k (leviJetOrder S n) (Q.parameter hn b) c ∧
      ∃! Y, toralOrbit S Y = c.val ∧ Q.ToralMatch n X Y := by
  have hx' : ∀ χ, 0 ≤ μ ((Q.values.comp X) χ) :=
    fun χ => (Q.integral_value _).mpr ((b.integral_iff hx).mp hb χ)
  have hw' : IsUnit (Nat.card D.datum.weylGroup : L) := by
    simpa using hw.map Q.closureEquiv
  have hjet : JetValues μ (leviJetOrder S n : ℝ) (C.point k (Q.values.comp X)) a :=
    JetValues.of_polynomial (by simp) T.equiv (fun i => C.integral k hx' _) hj
  have hd' := Q.leviJetDepth hd
  have hdisc := C.discriminant_ne_zero hd' hjet
  have hf := C.regularFibres_of_unit k hw'
  obtain ⟨Z, hz⟩ := (hf a hdisc).1
  have hj' := (C.jet_iff k μ (leviJetOrder S n) (Q.values.comp X) Z).mpr (by rwa [hz])
  have hzi : ∀ χ, 0 ≤ μ (Z χ) := by
    rw [← toralValue_integral_iff (k := k) (S := S)]
    exact (InvariantJet.integral_iff hj' (by simp)).mp
      ((toralValue_integral_iff (k := k) (S := S)).mpr hx')
  obtain ⟨w, hnear⟩ := LeviInvariantJet.exists_weylPoint (n := n) hj' hx' hzi hw'
  have he : toralOrbit S (weylPoint w.val Z) = toralOrbit S Z :=
    (toralOrbit_eq_iff.mpr ⟨w.val, w.property, rfl⟩).symm
  let c : RegularParameter (Q.quotient π hn) ρ S :=
    ⟨toralOrbit S Z, ⟨_, he, hd'.roots.regular hnear⟩,
      LeviQuotientChart.fixed_of_regularFibres hf hC ha hdisc hz⟩
  have hc : c.Integral := ⟨Z, rfl, hzi⟩
  have hr : C.Represents a c := fun Y hy => (C.point_eq k hy).trans hz
  have hs : RegularParameter.SameJet k (leviJetOrder S n) (Q.parameter hn b) c :=
    ⟨_, Z, Q.parameter_rep hn hx, rfl, hj'⟩
  exact ⟨c, ⟨hr, hc, hs, Q.existsUnique_match_of_sameJet (n := n) hs hb hc hx hd.roots hw⟩,
    fun _ h => LeviQuotientChart.Represents.unique hf hdisc h.1 hr⟩

end PrimeDescent.UnramifiedStage
end Langlands.Endoscopy.Weighted
