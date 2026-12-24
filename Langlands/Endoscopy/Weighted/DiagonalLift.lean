import Langlands.Endoscopy.Weighted.DiagonalTwist
import Langlands.Endoscopy.Weighted.DiagonalApproximation
import Langlands.Endoscopy.Weighted.TameQuotientJet

/-! # Lifting all sections with a prescribed jet at the twisted fibre -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalTwist
open Nonstandard Ngo InvariantCoordinates DiagonalPencil LocalField PrimeDescent Filter

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 170000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 13000

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {r : ℕ} [NeZero r] {Γ : Type*} [Group Γ] [Finite Γ]
    {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {P : RootDatum ι U V}
    {D : BasedDatum} {S : Set D.I} {C : LeviQuotientChart D S P}
    [Module.Free ℤ U] [Module.Finite ℤ U]
    {δ : Γ →* P.Aut} {ρ : Γ →* D.datum.Aut}
    {L : Type*} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] [Finite L]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

local notation "I" => Fin (Module.finrank ℤ U)
local notation "Ω" => SeparableClosure F
local notation "ν" => algebraicExtensionAddValuation F Ω

section
variable {π : UnramifiedQuotient F Γ} [Algebra k (SeparableClosure F)]
    (W : DiagonalTwist π k K r) (A : RegularData (k := k) C (δ.comp W.d) L)

/-- Prescribed Taylor coefficients with a uniform approximation guarantee for
all sections taking those coefficients. -/
structure Jet (X : ToralPoint D Ω) (N : ℕ) where
  v : Fin (N+1) → I → K
  twisted : TwistedJet A.T (δ.comp W.d) (W.P.multiplier true) v
  approx (x : I → W.P.Pair) : (∀ (j : Fin (N+1)) i,
      (W.P.markedPoint true).atOrder j.val (x i).1 = v j i) →
    SameGeneratorJet A.T ν (N+1) (C.point k X) (W.P.localPoint W.E A.T x)

theorem jet_nonempty [Algebra k F] [IsScalarTower k F Ω]
    (hC : C.MatchesAction ρ δ) {b : RegularParameter π ρ S} (hb : b.Integral)
    {X : ToralPoint D Ω} (hx : toralOrbit S X = b.val) (N : ℕ) :
    Nonempty (W.Jet A X N) := by
  have ha : RationalQuotient π δ (C.point k X) := LeviQuotientChart.rational_of_parameter hC hx
  obtain ⟨v, ht, he⟩ := exists_approximating_jet W.twisted A.linear ha
    (C.integral k ((b.integral_iff hx).mp hb)) (N+1)
  exact ⟨v, ht, he⟩

namespace Jet
variable {W A} {X : ToralPoint D (SeparableClosure F)} {N : ℕ} (J : W.Jet A X N)

/-- Sections with the prescribed jet, split value, auxiliary value and
regularity conditions on the remaining marked branches. -/
def Sections (m : ℕ) (x : I → W.P.Pair) : Prop :=
  W.P.OpenSections A.T (δ.comp W.d) m (C.ambientDiscriminant A.T) J.v A.splitValues A.auxValues x

theorem eventually_sections (hC : C.MatchesAction ρ δ) (hr : 1 < r)
    (hq : r * Nat.card D.I < Nat.card k) :
    ∀ᶠ m : ℕ in atTop, ∃ x, J.Sections m x := by
  have hc : C.MatchesAction (ρ.comp W.d) (δ.comp W.d) := fun ξ => hC (W.d ξ)
  filter_upwards [A.eventually_regularSections W.P N hc hr W.degree hq] with m hm
  exact hm J.v J.twisted

theorem rational_approx [Algebra k F] [IsScalarTower k F Ω]
    {m : ℕ} {x : I → W.P.Pair} (hs : J.Sections m x) :
    RationalQuotient π δ (W.P.localPoint W.E A.T x) ∧
      SameGeneratorJet A.T ν N (C.point k X) (W.P.localPoint W.E A.T x) := by
  refine ⟨rational_localPoint W.twisted A.linear hs.compatible, fun i => ?_⟩
  exact le_trans (by exact_mod_cast Nat.le_succ N) (J.approx x hs.twisted i)

end Jet
end

variable {π : UnramifiedQuotient F Γ} {Q : UnramifiedStage F}
    [Algebra F (SeparableClosure Q.K)] [IsScalarTower F Q.K (SeparableClosure Q.K)]
    [Algebra k Q.K] [Algebra k (SeparableClosure Q.K)] [IsScalarTower k Q.K (SeparableClosure Q.K)]
    [Finite ι] {hn : Module.finrank F Q.K ≡ 1 [MOD Nat.card Γ]}
    {W : DiagonalTwist (Q.quotient π hn) k K r} {A : RegularData (k := k) C (δ.comp W.d) L}

/-- A single prescribed jet gives a uniquely represented nearby parameter for
every choice of interpolating sections at every degree. -/
theorem Jet.existsUnique_lift (hC : C.MatchesAction ρ δ)
    (hw : IsUnit (Nat.card D.datum.weylGroup : Ω))
    {b : RegularParameter π ρ S} (hb : b.Integral) {X : ToralPoint D Ω}
    (hx : toralOrbit S X = b.val) {n : ℕ} (hd : LeviJetDepth S ν X n)
    {J : W.Jet A (Q.values.comp X) (leviJetOrder S n)} {m : ℕ} {x : I → W.P.Pair}
    (hs : J.Sections m x) :
    ∃! c : RegularParameter (Q.quotient π hn) ρ S,
      C.Represents (W.P.localPoint W.E A.T x) c ∧ c.Integral ∧
      RegularParameter.SameJet k (leviJetOrder S n) (Q.parameter hn b) c ∧
      ∃! Y, toralOrbit S Y = c.val ∧ Q.ToralMatch n X Y := by
  obtain ⟨ha, hj⟩ := J.rational_approx hs
  exact Q.existsUnique_parameter_of_tameJet hC hw hb hx hd ha hj

end Langlands.Endoscopy.Weighted.DiagonalTwist
