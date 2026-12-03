import Langlands.Automorphic.DivisionMemberGammaSplitLevelReductionStatement
import Langlands.Automorphic.DivisionMemberGammaExistsReduction
import Langlands.TraceFormula.L2Factorization.FiniteClauses
import Langlands.Representation.Unitary.FinitePlaceFactorOccurrenceProof
import Langlands.GroupScheme.FiniteAlgebraSplitLocalChart
import Langlands.GroupScheme.FiniteAlgebraUnitPointTopology
import Langlands.Representation.GodementJacquet.CoefficientTransport

/-! # The automorphic split-place bound from the local split-algebra bound -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.GroupScheme Langlands.HarmonicAnalysis
open Langlands.GodementJacquet Langlands.TraceFormula.L2Factorization
open Langlands.TraceFormula.IsotypicTrace

namespace SplitLevelReduction

set_option allowUnsafeReducibility true in
attribute [local irreducible] FiniteAlgebraUnits.groupScheme

local instance unitsIsAffine {k C : Type} [Field k] [Ring C] [Algebra k C]
    {n : ℕ} (b : Module.Basis (Fin n) k C) : IsAffine (FiniteAlgebraUnits.groupScheme b).X.left :=
  FiniteAlgebraUnits.groupScheme_isAffine b

local instance unitsSmooth {k C : Type} [Field k] [Ring C] [Algebra k C]
    {n : ℕ} (b : Module.Basis (Fin n) k C) : Smooth (FiniteAlgebraUnits.groupScheme b).X.hom :=
  FiniteAlgebraUnits.groupScheme_smooth b

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A]

local notation "G'" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)
local notation "L₂" => Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E G')

local instance placeTotallyDisconnected (v : Langlands.Global.FinitePlace E) :
    TotallyDisconnectedSpace (PlaceGroupPoints E G' (.inr v)) :=
  FiniteAlgebraUnits.PlaceChart.totallyDisconnectedSpace A v

variable (w : Langlands.Global.FinitePlace E)

local notation "K" => FiniteCompletion E w
local notation "B" => FiniteCompletion E w ⊗[E] A
local notation "Gv" => PlaceGroupPoints E G' (Sum.inr w)

local instance algebraTopology : TopologicalSpace B := moduleTopology K B
local instance algebraIsModuleTopology : IsModuleTopology K B := ⟨rfl⟩

/-- The continuous unit chart underlies the algebraic chart used in `placeCoefficient`. -/
private def chart : Gv ≃ₜ* Bˣ :=
  FiniteAlgebraUnits.affinePointsContinuousEquiv (Module.finBasis E A) (R := K)

private theorem chart_symm_apply (u : Bˣ) :
    (chart (A := A) w).symm u = (placeUnitChart w).symm u := rfl

variable (hG' : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))

private theorem placeCoefficient_units (y z : L₂) (u : Bˣ) :
    placeCoefficient hG' w y z u = inner ℂ y (αq E G' hG' w ((chart w).symm u) z) := by
  have hu : u.isUnit.unit = u := Units.ext rfl
  simp only [placeCoefficient, dite_eq_left u.isUnit, hu, chart_symm_apply]
  rfl

variable (T : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
    (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))))
  (hT : Langlands.Analysis.IsIrreducibleSubrepresentation
    (RestrictionSplitCentre.canonicalL2RightAction E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter hG') T)

include hT in

/-- One nonzero smooth member coefficient already comes from an occurring local factor.
Every fixed vector of that factor embeds into the summand with the transported invariance. -/
private theorem exists_coefficient_and_transfer :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (π : Representation ℂ Bˣ V),
      IsAdmissible π ∧ π.IsIrreducible ∧
      (∃ f ∈ memberCoefficients hG' w T, f ≠ 0 ∧
        (fun u : Bˣ => f u) ∈ biSmoothMatrixCoefficients π ∧
        (∀ x : B, ¬ IsUnit x → f x = 0)) ∧
      ∀ U : Subgroup Bˣ, (∃ v : V, v ≠ 0 ∧ ∀ u ∈ U, π u v = v) →
        ∃ x ∈ T, x ≠ 0 ∧ ∀ b : Gv, chart w b ∈ U → αq E G' hG' w b x = x := by
  classical
  have : CompleteSpace T := hT.1.completeSpace_coe
  obtain ⟨V, hAdd, hMod, ρ, hAdm, hIrr, j, hj0, hj⟩ :=
    exists_finite_factor E G' hG' T hT finitePlaceFactorOccurrence w
  let : AddCommGroup V := hAdd
  let : Module ℂ V := hMod
  let incl := AdelicGroupPoints.ofPlace E G' (.inr w)
  let action := restrictAction (Rb E G' hG') T (summand_invariant E G' hG' T hT)
  have hj_inj : Function.Injective j :=
    injective_of_isIrreducible (action.comp incl) ρ hIrr j hj hj0
  obtain ⟨v, hv⟩ : ∃ v, j v ≠ 0 := by
    by_contra! h
    exact hj0 (LinearMap.ext fun v => h v)
  let z : L₂ := j v
  have hz : z ≠ 0 := fun h => hv (Subtype.ext h)
  have hj_apply (g : Gv) (x : V) : (j (ρ g x) : L₂) = αq E G' hG' w g (j x) :=
    congrArg Subtype.val (hj g x)
  obtain ⟨H, hH⟩ := hAdm.1 v
  have hHfix (g : Gv) (hg : g ∈ H) : αq E G' hG' w g z = z :=
    (hj_apply g v).symm.trans (congrArg (fun x => (j x : L₂)) (hH ⟨g, hg⟩))
  have hz_smooth : IsPlaceSmooth hG' w z := ⟨H.toSubgroup, H.isOpen, hHfix⟩
  let ℓ : Module.Dual ℂ V := (innerₛₗ ℂ z).comp (T.subtype.comp j)
  have hℓ : IsSmoothVector ρ.dual ℓ := by
    refine ⟨H, fun g => LinearMap.ext fun x => ?_⟩
    change inner ℂ z (j (ρ (g : Gv)⁻¹ x) : L₂) = inner ℂ z (j x : L₂)
    have hinv : ρ (g : Gv) (ρ (g : Gv)⁻¹ x) = x := by
      change (ρ (g : Gv) * ρ (g : Gv)⁻¹) x = x
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    calc
      inner ℂ z (j (ρ (g : Gv)⁻¹ x) : L₂) =
          inner ℂ (αq E G' hG' w g z) (αq E G' hG' w g (j (ρ (g : Gv)⁻¹ x))) :=
        (inner_Rb E G' hG' (incl g) _ _).symm
      _ = inner ℂ z (j x : L₂) := by
        rw [hHfix _ g.property, ← hj_apply, hinv]
  let f := placeCoefficient hG' w z z
  have hf0 : f ≠ 0 := by
    intro hf
    have hf1 : f 1 = inner ℂ z z := by
      change placeCoefficient hG' w z z (↑(1 : Bˣ)) = _
      rw [placeCoefficient_units, map_one, map_one]
      rfl
    exact (inner_self_ne_zero.mpr hz) (hf1.symm.trans (congrFun hf 1))
  let e := (chart (A := A) w).symm
  let π := ρ.comp e.toMonoidHom
  refine ⟨V, hAdd, hMod, π, isAdmissible_comp_continuousMulEquiv ρ e hAdm,
    UnitaryOccurrence.isIrreducible_comp e.toMulEquiv hIrr, ⟨f, ?_, hf0, ?_, ?_⟩, ?_⟩
  · exact ⟨z, (j v).property, z, (j v).property, hz_smooth, hz_smooth, rfl⟩
  · let c := biSmoothCoefficient ρ ⟨ℓ, hℓ⟩ ⟨v, ⟨H, hH⟩⟩
    have hc : c ∈ biSmoothMatrixCoefficients ρ := Submodule.subset_span ⟨_, _, rfl⟩
    have heq : (fun u : Bˣ => f u) = fun u => c (e u) := by
      funext u
      change placeCoefficient hG' w z z u = inner ℂ z (j (ρ (e u) v) : L₂)
      rw [placeCoefficient_units, hj_apply]
    rw [heq]
    exact map_biSmoothMatrixCoefficients_le ρ e.toMonoidHom e.continuous ⟨c, hc, rfl⟩
  · exact fun x hx => dite_eq_right hx
  · rintro U ⟨x, hx, hfixed⟩
    refine ⟨j x, (j x).property, ?_, fun g hg => ?_⟩
    · intro hz'
      apply hx
      apply hj_inj
      rw [map_zero]
      exact Subtype.ext hz'
    · have h := hfixed _ hg
      change ρ (e (chart w g)) x = x at h
      rw [ContinuousMulEquiv.symm_apply_apply] at h
      rw [← hj_apply, h]

end SplitLevelReduction

open SplitLevelReduction in
/-- The split-algebra order and level bound implies the automorphic bound at a split place. -/
theorem divisionMemberGammaSplitLevel_of_local : DivisionMemberGammaSplitLevelReductionStatement := by
  intro hLocal E _ _ r A _ _ _ hcen hrank hdiv hG' w hsplit ψ
  let B := FiniteCompletion E w ⊗[E] A
  let : TopologicalSpace B := moduleTopology (FiniteCompletion E w) B
  have : Nontrivial A := by
    apply Module.nontrivial_of_finrank_pos (R := E)
    rw [hrank]
    positivity
  have : IsSimpleRing A := isSimpleRing_of_forall_ne_zero_isUnit hdiv
  have hsB : IsSimpleRing B := Langlands.CentralSimple.isSimpleRing_baseChange E A _
  have hcB : Algebra.IsCentral (FiniteCompletion E w) B :=
    Langlands.CentralSimple.isCentral_baseChange E A _
  have hrB : Module.finrank (FiniteCompletion E w) B = (r + 1) ^ 2 := by
    rw [Module.finrank_baseChange]
    exact hrank
  obtain ⟨hlower, hupper⟩ := hLocal (CompletionPadic.residuePrime w)
    (CompletionPadic.padicField w) (CompletionPadic.topologicalData w) (r + 1) B hcB hsB hrB hsplit ψ
  constructor
  · obtain ⟨c, hc⟩ := hlower
    refine ⟨c, fun T gam hT hgam hmem => ?_⟩
    obtain ⟨V, hAdd, hMod, π, hAdm, hIrr, ⟨f, hf, hf0, hfcoef, hfzero⟩, -⟩ :=
      exists_coefficient_and_transfer w hG' T hT
    let : AddCommGroup V := hAdd
    let : Module ℂ V := hMod
    obtain ⟨meas, hHaar, hγ⟩ := hmem
    exact hc V π hAdm hIrr f hfcoef hfzero hf0 meas gam hHaar hgam (by
      intro Φ g hg
      rw [Set.mem_singleton_iff.mp hg]
      exact hγ Φ f hf)
  · intro N
    obtain ⟨U, hU, hfixed⟩ := hupper N
    let e := chart (A := A) w
    refine ⟨U.comap e.toMonoidHom, hU.preimage e.continuous, fun T gam hT hgam hmem hN => ?_⟩
    obtain ⟨V, hAdd, hMod, π, hAdm, hIrr, ⟨f, hf, hf0, hfcoef, hfzero⟩, htransfer⟩ :=
      exists_coefficient_and_transfer w hG' T hT
    let : AddCommGroup V := hAdd
    let : Module ℂ V := hMod
    obtain ⟨meas, hHaar, hγ⟩ := hmem
    apply htransfer U
    refine hfixed V π hAdm hIrr f hfcoef hfzero hf0 meas gam hHaar hgam ?_ hN
    intro Φ g hg
    rw [Set.mem_singleton_iff.mp hg]
    exact hγ Φ f hf

end Langlands.Automorphic.DivisionHeckeClass
