import Langlands.Stabilization.Local.WeightedPadic.TemperedInductionReduction
import Langlands.Stabilization.Local.WeightedPadic.TemperedSectionForm
import Langlands.Stabilization.Local.WeightedPadic.TraceOrbitTwist
import Langlands.Stabilization.Local.Weighted.HeightLatticeProof
import Langlands.Representation.Exponents.LeviInductionFiniteLengthProof
import Langlands.Representation.Exponents.LeviInductionNormalizedTemperedProof
import Langlands.Representation.Exponents.NormalizedTemperedSubrepresentation

/-! # Temperedness of the compact picture and induction on compact tests -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral Weighted
open Aubert.General.RepresentedParabolic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

namespace TemperedInduction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {L : SourceLevi X M} {e : HeightImage M.α ≃+ Λ} {τ : TemperedOmega.{u} M}
  {R : ∀ s, sections L e τ 0 ≃ₗ[ℂ] sections L e τ s}
  {P : InducedAction Λ (rationalPoints X.G) (sections L e τ 0)}
  (crit : NormalizedExponentAnalyticTemperedStatement.{u})
  (hX : AdmissibleCharacter X) (hΛ : FullLattice Λ) (hR : SameRestriction L e τ R)
  (hP : Induces L e τ R P) (ν : RealTorus Λ) (σ : TemperedOmega.{u} M) (j : τ.π ≃ₗ[ℂ] σ.π)
  (hj : ∀ m v, j (phase (e ((twistedHeight M.α).height m)) ν • τ.π.representation m v) =
    σ.π.representation m (j v))

include crit hP hj in
private theorem length_tempered (hu : IsUnitarizable (P.ρ ν)) :
    let π := SmoothRep.of (P.ρ ν) (P.admissible ν).1
    π.HasFiniteLength ∧ TemperedConstituents X π := by
  have : NonarchimedeanGroup (rationalPoints X.G) := openBasis X
  have : NonarchimedeanGroup (rationalPoints M.G) := openBasis M
  let π := SmoothRep.of (P.ρ ν) (P.admissible ν).1
  obtain ⟨T, hT⟩ := embedding ν σ j hj hP
  have hB := leviInductionFiniteLength.{0,u} F X.G X.D.reductive L.L.P M.G L.L.U
    L.L.incl L.L.levi L.L.radical L.L.parabolic L.L.rational L.L.unipotent
    L.L.decomposition σ.π σ.length
  have hl : π.HasFiniteLength := IsFiniteLength.of_injective hB
    (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ T) hT
  refine ⟨hl, (crit F X.G X.D.reductive π (P.admissible ν) hl hu).mp ?_⟩
  have hm := (crit F M.G M.D.reductive σ.π σ.admissible σ.length
    ⟨σ.unitary.choose⟩).mpr σ.tempered
  have ht := leviInductionNormalizedTempered.{0,u} F X.G X.D.reductive L.L.P M.G L.L.U
    L.L.incl L.L.levi L.L.radical L.L.parabolic L.L.rational L.L.unipotent
    L.L.decomposition σ.π hm
  exact IsNormalizedExponentTempered.of_injective_intertwining (π := π) ht T hT

/-- A compact picture at an imaginary parameter is tempered when the inducing
height twist is realized by the tempered Levi representation `σ` via `j`. -/
def induced : TemperedOmega.{u} X :=
  let h := (twistedInduction.{u,0,0} L e τ hX hΛ).2 R hR |>.2 P hP
  let hform := common_form ν hX hP (h.1 ν).surjective
  let ht := length_tempered crit hP ν σ j hj ⟨hform.choose⟩
  { π := SmoothRep.of (P.ρ ν) (P.admissible ν).1
    admissible := P.admissible ν
    length := ht.1
    A := LinearEquiv.ofBijective (P.origin ν) (h.1 ν)
    intertwines := h.2.1 ν
    unitary := hform
    tempered := ht.2 }

end TemperedInduction

namespace TraceCriterion

/-- Use the compact picture at zero and specialize the trace identity to the
untwisted inducing parameter. -/
theorem inductionReduction : InductionReduction.{u} := by
  intro crit ht F _ _ _ _ _ X M L hX hM τ
  obtain ⟨hΛ, e, _⟩ := (heightLatticeLaws F M.G M.D.reductive M.α).2.2.2
  have hind := twistedInduction.{u,0,0} L e τ hX hΛ
  obtain ⟨R, hR⟩ := hind.1.exists
  obtain ⟨P, hP⟩ := (hind.2 R hR).1.exists
  let σ := TemperedInduction.induced crit hX hΛ hR hP 0 τ (LinearEquiv.refl ℂ τ.π)
    (by intro m v; simp [TemperedInduction.phase_zero])
  refine ⟨σ, fun f g hg => ?_⟩
  have he := ht L e τ hX hM hΛ R P hR hP 0 f g hg
  rw [TraceOrbitReduction.traceAt_zero] at he
  exact he

end TraceCriterion
end Langlands.Stabilization.Local.WeightedPadic
