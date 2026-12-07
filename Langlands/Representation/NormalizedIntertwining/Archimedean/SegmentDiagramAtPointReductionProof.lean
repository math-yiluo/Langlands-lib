import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagramAtPointReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagramReductionProof

/-!
# Proof of the reduction of the archimedean segment diagram at a point
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

set_option maxHeartbeats 4000000 in
/-- MW §I.11 (ii) at `s` for the archimedean data `S`, from MW Proposition I.10, the
restricted cocycle relation, the realization and the two point inputs. -/
theorem segmentDiagramAtPointFor_of_inputs (hU : UnitaryHolomorphyFor F S)
    (hC : RestrictedCocycleFor F S) (hR : SegmentRealizationFor F S)
    (hI : SegmentImageAtPointFor F S) (hH : SegmentQuotientHolomorphyFor F S) :
    SegmentDiagramAtPointFor F S := by
  intro c m n k π hπ ε hε hpres J hJ σ w' s
    S₀ SJ w π' lam' S₂ ρ lam S₃ wρ wlam H₂ H₃ H₄ H₆ ha hb hc
  have hπia : ∀ i, (π i).IsIrreducibleAdmissible := fun i => (hπ i).1
  have hπ' : ∀ j, (π' j).IsIrreducibleAdmissible := fun j => hπia _
  obtain ⟨hH₂, -⟩ := hR c m n k π hπia J hJ w'
  -- the parameter map `λ'` is entire
  have hlam' : Differentiable ℂ lam' := by
    refine differentiable_pi.2 fun j => ?_
    simp only [lam', permutedParameter, segmentParameter]
    fun_prop
  -- MW Proposition I.10 for the blocks `π'` at `λ'(s)`
  have hI10 : ∀ τ : Equiv.Perm (Fin (permutedShape S₀ w'⁻¹).length),
      IsNormalizedHolomorphicAt S c τ π' (lam' s) := by
    intro τ
    refine (hU c _ (permutedShape S₀ w'⁻¹) π' (fun j => ⟨hπ' j, (hπ _).2.1⟩) ε hε ?_ τ
      (lam' s) ha).1
    intro j
    obtain ⟨C, δ, v, hδ, hv, hP⟩ := hpres ((segmentPosition k).symm (w'⁻¹⁻¹ j)).1
    exact ⟨C, δ, v, hP, fun l => ⟨(hv l).1, (hv l).2, C.size l, 0, C.positive l,
      Nat.one_mul _, δ l, (hδ l).2.choose, (hδ l).1, (hδ l).2.choose_spec,
      isSegmentQuotient_self_zero (δ l) (hδ l).1 (C.positive l) (Nat.one_mul _)⟩⟩
  -- restricted presentations along `λ'`, regular at `s`
  have hres : ∀ τ : Equiv.Perm (Fin (permutedShape S₀ w'⁻¹).length),
      ∃ Q, IsRestrictedPresentation (IsNormalizedPresentation S c τ π') lam' Q ∧
        Q.den s ≠ 0 := by
    intro τ
    obtain ⟨P, hP, hreg⟩ := hI10 τ
    obtain ⟨Q, hQ', hQs, -⟩ :=
      exists_restricted_regular (IsNormalizedPresentation S c τ π') lam' hlam' P hP s hreg
    exact ⟨Q, hQ', hQs⟩
  obtain ⟨Q₁, hQ₁, hQ₁s⟩ := hres w'
  obtain ⟨Q₃, hQ₃, hQ₃s⟩ := hres (w * w')
  obtain ⟨Q₅, hQ₅, hQ₅s⟩ := hres (σ * w * w')
  have hincl := hI c m n k π hπ ε hε hpres w' s ha hc
  obtain ⟨hH₄, hHN⟩ :=
    hH c m n k π hπia J hJ σ w' s hb hH₂ ⟨Q₁, hQ₁, hQ₁s⟩ ⟨Q₃, hQ₃, hQ₃s⟩ ⟨Q₅, hQ₅, hQ₅s⟩ hincl
  refine ⟨fun A₂ A₃ hA₂ hA₃ => ⟨?_, hincl A₂ A₃ hA₂ hA₃⟩, hH₄, hHN⟩
  -- the inclusion of the image of `A₃(s)` in that of `A₂(s)`: `A₃(s) = A₂(s) ∘ A₁(s)`
  obtain ⟨P₂, hP₂, r₂, rfl⟩ := hA₂
  obtain ⟨P₃, hP₃, r₃, rfl⟩ := hA₃
  intro f
  have hcomp :=
    value_comp_of_restrictedCocycle hC hπ' w' w lam' Q₁ P₂ P₃ hQ₁ hP₂ hP₃ s hQ₁s r₂ r₃
  refine ⟨(Q₁.value s).1 f, ?_⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hcomp f).symm

/-- MW §I.11 (ii) at the point `s`, for `GL_N(ℝ)` and `GL_N(ℂ)`, follows from MW Proposition
I.10 and the four inputs of the reduction statement. -/
theorem segmentDiagramAtPointReduction : SegmentDiagramAtPointReductionStatement :=
  fun hU hC hR hI hH =>
    ⟨segmentDiagramAtPointFor_of_inputs hU.1 hC.1 hR.1 hI.1 hH.1,
      segmentDiagramAtPointFor_of_inputs hU.2 hC.2 hR.2 hI.2 hH.2⟩

end Langlands.NormalizedIntertwining.Archimedean
