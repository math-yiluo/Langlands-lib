import Langlands.Stabilization.Geometric.Descent.SL2Pair.ModelTerm
import Langlands.Stabilization.Geometric.Descent.SL2Pair.RotationFibre
import Langlands.Stabilization.Geometric.Descent.SingleRational
import Langlands.Stabilization.Geometric.Descent.OrbitSelection

/-! # A rational descent sum supported at the quarter-turn class -/

noncomputable section

open CategoryTheory Langlands.Global Langlands.GroupScheme Filter
open Langlands.Global.AdelicGroupPoints
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

namespace InvariantSum

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q}
    {χ : q.globalKernel.Character} {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {e : A.Γ} {K : ∀ i, Levels (G.component i).G} {a : RationalFibre q (A.semisimple e)}
    {Y : InvariantSum.{u,v,w,r} (q := q) A e K}

theorem supported_at (ha : Y.weight a = 1) (hu : ∀ d, Y.weight d ≠ 0 → d = a)
    (g : RationalFibre q (A.semisimple e) → ℂ) :
    HasRationalSum K (A.semisimple e) g (g a) := by
  intro b hb
  have hz (d) (hd : d ≠ a) :
      fibreWeight q (A.semisimple e) (q.imageLevels K) b d * g d = 0 := by
    rw [← Y.weight_eq_image b hb, not_ne_iff.mp (mt (hu d) hd), zero_mul]
  constructor
  · exact (Set.finite_singleton a).subset fun d hd => by
      by_contra hn
      exact hd (hz d hn)
  · unfold rationalDescentSum
    rw [finsum_eq_single _ a hz, ← Y.weight_eq_image b hb, ha, one_mul]

theorem value_at (ha : Y.weight a = 1) (hu : ∀ d, Y.weight d ≠ 0 → d = a)
    (h : Y.weight a ≠ 0) :
    Y.value = (Y.term a h).value ∧ Y.endoscopicValue = (Y.term a h).endoscopicValue := by
  have hv (g : RationalFibre q (A.semisimple e) → ℂ) :
      rationalDescentSum q (A.semisimple e) Y.levels Y.rep g = g a := by
    rw [Y.levels_eq_image]
    exact ((supported_at ha hu g Y.rep Y.represents).2).symm
  exact ⟨(hv Y.inner).trans (Y.inner_eq a h), (hv Y.endoscopicInner).trans (dite_eq_left h)⟩

theorem endoscopic_at (ha : Y.weight a = 1) (hu : ∀ d, Y.weight d ≠ 0 → d = a)
    {C : CoefficientFamilies.{u,v,w,r} A} (he : C.aEndEll e = Y.endoscopicValue) :
    Y.EndoscopicDescent C := by
  refine ⟨?_, he⟩
  have hf := (supported_at ha hu Y.endoscopicInner Y.rep Y.represents).1
  unfold weight
  rw [Y.levels_eq_image]
  exact hf

end InvariantSum

namespace SL2Pair

variable (hc : CentralizerStatement) (h : Hilbert90Statement.{0})
    (hr : RestrictedProductStatement.{0}) (S : Finset (Place ℚ))
    (hj : JordanStatement.{0}) (hS : essentialPlaces ℚ ⊆ S)
    {T : GeometricTests (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S}
    (D : DistributionBasis (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S T)

local notation "G₀" => globalGroup ℚ h hr
local notation "q₀" => TrivialQuotient.globalExtension (globalGroup ℚ h hr)
local notation "γ₀" => D.orbital (RationalOrbit.orbitalClass (quarterTurnOrbit h hr S hj hS))
local notation "a₀" => quarterTurnFibre hc h hr S hj hS D

theorem split_simplyConnectedDerived : (G₀).toMultipleGroup.SimplyConnectedDerived :=
  fun _ => ⟨group ℚ, 𝟙 _, (component ℚ).derived, simplyConnected ℚ⟩

variable {D} {X : InvariantTerm.{0,v,w,r}
    (q := TrivialQuotient.globalExtension (globalGroup ℚ h hr)) D
    (D.orbital (quarterTurnOrbit h hr S hj hS).orbitalClass)}

/-- A single term for the unique class with nonzero indicator, without
assuming the whole localization fibre to be a singleton. -/
def rationalModelSum (hx : X.AtRep (quarterTurnBounded hc h hr S hj hS D)) :
    InvariantSum.{0,v,w,r} (q := q₀) D (γ₀) (fun _ => splitLevels ℚ) where
  levels _ := splitLevels ℚ
  projects _ := (TrivialQuotient.levels (splitLevels ℚ)).symm
  rep d := quarterTurnRep d.val.2
  represents d := quarterTurnRep_mk d.val.2
  term _ _ := X
  atClass d hd := hx.spec.1.trans
    (eq_quarterTurnFibre_of_weight_ne_zero hc h hr S hj hS D d _
      (quarterTurnRep_mk d.val.2) hd).symm
  bounded _ _ := hx.spec.2
  integral _ _ := by
    have hs : X.s = c ℚ := eq_of_heq (Sigma.mk.inj hx).2
    have he : X.image = c ℚ := (TrivialQuotient.image_id (G := G₀) (i := X.i) X.s).trans hs
    change ∀ᶠ v in cofinite, localSection X.image v ∈ quotientLevels (𝟙 (group ℚ)) (splitLevels ℚ) v
    rw [TrivialQuotient.levels, he]
    exact Eventually.of_forall (c_mem_splitLevels ℚ)

variable {hc h hr S hj hS}

theorem rationalModelSum_spec
    (hx : X.AtRep (quarterTurnBounded hc h hr S hj hS D)) :
    let Y := rationalModelSum hc h hr S hj hS hx
    Y.weight (a₀) = 1 ∧ (∀ d, Y.weight d ≠ 0 → d = (a₀)) ∧
      Y.value = X.value ∧ Y.endoscopicValue = X.endoscopicValue := by
  intro Y
  have ha : Y.weight (a₀) = 1 := quarterTurnFibre_weight hc h hr S hj hS D
  have hu : ∀ d, Y.weight d ≠ 0 → d = (a₀) := fun d hd =>
    eq_quarterTurnFibre_of_weight_ne_zero hc h hr S hj hS D d _ (quarterTurnRep_mk d.val.2) hd
  exact ⟨ha, hu, InvariantSum.value_at ha hu (ha.trans_ne one_ne_zero)⟩

theorem rationalModelSum_descent
    (hx : X.AtRep (quarterTurnBounded hc h hr S hj hS D))
    (C : CoefficientFamilies.{0,v,w,r} D)
    (hv : C.aEll (γ₀) = X.value) (he : C.aEndEll (γ₀) = X.endoscopicValue) :
    let Y := rationalModelSum hc h hr S hj hS hx
    C.aEll (γ₀) = Y.value ∧ Y.EndoscopicDescent C ∧ TrivialQuotient.SingleDescent Y C ∧
      HasRationalSum (q := q₀) (fun _ => splitLevels ℚ) (D.semisimple (γ₀)) Y.inner (C.aEll (γ₀)) ∧
      HasRationalSum (q := q₀) (fun _ => splitLevels ℚ) (D.semisimple (γ₀)) Y.endoscopicInner
        (C.aEndEll (γ₀)) := by
  intro Y
  obtain ⟨ha, hu, hv', he'⟩ := rationalModelSum_spec hx
  have hE := InvariantSum.endoscopic_at ha hu (C := C) (he.trans he'.symm)
  refine ⟨hv.trans hv'.symm, hE,
    (TrivialQuotient.singleDescent_iff Y (split_simplyConnectedDerived h hr)).mpr hE, ?_,
    Y.hasRationalSum _ (fun d hd => dite_eq_left hd) hE⟩
  have heq : C.aEll (γ₀) = Y.inner (a₀) :=
    hv.trans (Y.inner_eq _ (ha.trans_ne one_ne_zero)).symm
  exact heq.symm ▸ InvariantSum.supported_at ha hu Y.inner

end SL2Pair
end Langlands.Stabilization.Geometric.Descent
