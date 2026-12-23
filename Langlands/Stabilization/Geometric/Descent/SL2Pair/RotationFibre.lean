import Langlands.Stabilization.Geometric.Descent.SL2Pair.RotationRational
import Langlands.Stabilization.Geometric.Descent.SL2Pair.ModelLabels

/-! # Support of the invariant indicator on the quarter-turn fibre -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

set_option backward.isDefEq.respectTransparency false

/-- Representatives with the prescribed quarter turn in its own rational class. -/
def quarterTurnRep (d : RationalSS (component ℚ)) : rationalPoints (group ℚ) := by
  classical
  exact if d.val = ConjClasses.mk (c ℚ) then c ℚ else d.rep

theorem quarterTurnRep_mk (d : RationalSS (component ℚ)) :
    ConjClasses.mk (quarterTurnRep d) = d.val := by
  unfold quarterTurnRep
  split
  · exact ‹d.val = _›.symm
  · exact d.mk_rep

theorem quarterTurnRep_c (hj : JordanStatement.{0}) :
    quarterTurnRep (RationalSS.ofPoint (c ℚ) (gamma_jordan ℚ hj).1) = c ℚ :=
  ite_eq_left rfl

variable (hc : CentralizerStatement) (h : Hilbert90Statement.{0})
    (hr : RestrictedProductStatement.{0}) (S : Finset (Place ℚ))
    (hj : JordanStatement.{0}) (hS : essentialPlaces ℚ ⊆ S)
    {T : GeometricTests (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S}
    (D : DistributionBasis (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S T)

local notation "G₀" => globalGroup ℚ h hr
local notation "q₀" => TrivialQuotient.globalExtension (globalGroup ℚ h hr)
local notation "γ₀" => D.orbital (RationalOrbit.orbitalClass (quarterTurnOrbit h hr S hj hS))
local notation "I₀" => RationalFibre (q₀) (D.semisimple (γ₀))
local notation "d₀" => quarterTurnFibre hc h hr S hj hS D
local notation "w₀" => invariantWeight (Component.reductive (component ℚ)) S (splitLevels ℚ)

include hc in
theorem quarterTurnFibre_local (d : I₀) (x : rationalPoints (group ℚ))
    (hx : ConjClasses.mk x = d.val.2.val) :
    IsConj ((G₀).rationalAt S () x) ((G₀).rationalAt S () (c ℚ)) := by
  have he := d.property.trans (d₀).property.symm
  have hl : localizeClass (G₀) S () d.val.2 = ConjClasses.mk ((G₀).rationalAt S () (c ℚ)) :=
    eq_of_heq (Sigma.mk.inj he).2
  have hx' : IsConj x d.val.2.rep :=
    ConjClasses.mk_eq_mk_iff_isConj.mp (hx.trans d.val.2.mk_rep.symm)
  exact (((G₀).rationalAt S ()).map_isConj hx').trans
    ((localizeClass_eq_iff (G := G₀) S () d.val.2 _).mp hl)

theorem eq_quarterTurnFibre_of_weight_ne_zero (d : I₀) (x : rationalPoints (group ℚ))
    (hx : ConjClasses.mk x = d.val.2.val) (hw : (w₀) x ≠ 0) : d = d₀ := by
  obtain ⟨_, g, hg⟩ := (invariantWeight_ne_zero_iff _ _ _ _).mp hw
  have he := isConj_c_of_levels h hr S (hS (infinite_mem_essentialPlaces ℚ Rat.infinitePlace)) x
    (quarterTurnFibre_local hc h hr S hj hS D d x hx) g hg
  have hd : d.val.2 = (d₀).val.2 := Subtype.ext
    (hx.symm.trans (ConjClasses.mk_eq_mk_iff_isConj.mpr he))
  exact Subtype.ext (congrArg (fun a => (⟨(), a⟩ : RationalClasses (G₀).toMultipleGroup)) hd)

theorem quarterTurnFibre_weight : (w₀) (quarterTurnRep (d₀).val.2) = 1 := by
  change (w₀) (quarterTurnRep (RationalSS.ofPoint (c ℚ) (gamma_jordan ℚ hj).1)) = 1
  rw [quarterTurnRep_c hj, invariantWeight_c _ S hc]

theorem quarterTurnFibre_finsum (b : (I₀) → ℂ) :
    (∑ᶠ d : I₀, (w₀) (quarterTurnRep d.val.2) * b d) = b (d₀) := by
  rw [finsum_eq_single _ (d₀), quarterTurnFibre_weight, one_mul]
  intro d hd
  have hw : (w₀) (quarterTurnRep d.val.2) = 0 := by
    by_contra hn
    exact hd (eq_quarterTurnFibre_of_weight_ne_zero hc h hr S hj hS D d _
      (quarterTurnRep_mk d.val.2) hn)
  rw [hw, zero_mul]

end Langlands.Stabilization.Geometric.Descent.SL2Pair
