import Langlands.Endoscopy.TwistedAubert.CuspidalSpanning
import Langlands.Endoscopy.TwistedAubert.CuspidalSteps
import Langlands.Endoscopy.TwistedAubert.IncomingCut
import Langlands.Endoscopy.TwistedAubert.OrbitProjection
import Langlands.Endoscopy.TwistedAubert.WholeAscent
import Langlands.Representation.Geometric.PadicReverseOpenOrbitOrdering

/-! # Open-cell representatives modulo the incoming maps -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear Geometric CuspidalSupport Aubert Aubert.Support Aubert.ActualCutComplex
open OrbitRegrouping
open Induction (eval SmoothFunctions)
set_option backward.isDefEq.respectTransparency.types false
universe u v w a

private theorem add_values {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    {P : Subgroup G} (X : Induction.SmoothRep.{0,u,v} ℂ P)
    {V : Type a} [AddCommGroup V] [Module ℂ V] {τ : Representation ℂ P V}
    (π : SmoothFunctions P X.obj.ρ →ₗ[ℂ] V) {U : Set (Induction.LeftQuotient P)}
    {f f' : SmoothFunctions P τ} (hf : Values X π U f) (hf' : Values X π U f') :
    Values X π U (f + f') := by
  intro g
  obtain ⟨x,hx,h⟩ := hf g
  obtain ⟨y,hy,h'⟩ := hf' g
  refine ⟨x+y, ?_, (map_add π x y).trans (congrArg₂ (· + ·) h h')⟩
  intro z hz
  by_cases he : eval P X.obj.ρ x z = 0
  · apply hy z
    intro he'
    apply hz
    change eval P X.obj.ρ x z + eval P X.obj.ρ y z = 0
    rw [he,he',zero_add]
  · exact hx z he

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} (D : E.TopologicalData) {n : ℕ}

private theorem open_reverse (B : BlockShape n) (hB : B.reverse = B) :
    letI := D.topology
    IsOpen (cosetOrbit (B.parabolic E.Carrier) (B.parabolic E.Carrier)
      (B.reverseMatrix E.Carrier)) := by
  let := D.topology
  have h := isOpen_cosetOrbit_inverseReversal D B
  have he : (inverseReversalMinimal B).val = B.reversePermutation := by
    have e := GeometricExcessBranch.reverse_reversePermutation B
    rw [hB] at e
    exact e.symm
  rw [he,hB] at h
  exact h

private theorem upper_subset (B C : BlockShape n) (h : C.cuts ⊆ B.cuts)
    (θ : Set (Equiv.Perm (Fin n))) :
    correctedQuotientSupport E.Carrier B C θ ⊆ correctedQuotientSupport E.Carrier B B θ :=
  Set.image_mono (bruhatSupport_mono E.Carrier (twoSidedCore_antitone_subgroups _ _
    ((blockWeyl_le_iff_cuts_subset C B).mpr h) le_rfl θ))

set_option maxHeartbeats 3400000 in
private theorem spanning (hn : 0 < n) (B C : BlockShape n) (hB : B.reverse = B) (hC : C = B)
    {Y : Type a} [AddCommGroup Y] [Module ℂ Y] :
    letI := D.topology
    letI := D.valuativeRel
    letI := D.localField
    ∀ A : SmoothRep.{0,u,v} ℂ (B.Levi E.Carrier), IsLeviQuasicuspidal B A.representation →
    let ρ := ((D.normalizedParabolicInductionFunctor B).obj A).representation
    let X := (B.smoothInducingFunctor (D.leviHalfCharacter B)).obj A
    let O := cosetOrbit (B.parabolic E.Carrier) (B.parabolic E.Carrier) (B.reverseMatrix E.Carrier)
    ∀ L : SmoothFunctions (C.parabolic E.Carrier) (Transition.inducing D C ρ) →ₗ[ℂ] Y,
    (∀ i ∈ B.cuts, ∀ h : (shape (B.cuts.erase i)).cuts ⊆ C.cuts,
      ∀ y, L (Transition.cutMap D ρ h y) = 0) →
    ∀ f, ∃ f₀, Values X (C.jacquetMk ρ) O f₀ ∧ L f = L f₀ := by
  subst C
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  let := D.fieldT2
  let := D.generalLinearNonarchimedean n
  let := D.generalLinearLocallyCompactSpace n
  let := D.generalLinearT2Space n
  let := D.generalLinearSigmaCompactSpace n
  let : CompactSpace (Induction.LeftQuotient (B.parabolic E.Carrier)) :=
    Parabolic.parabolicQuotientCompact E D B
  intro A hA ρ X O L hL
  let P := B.parabolic E.Carrier
  let τ := Transition.inducing D B ρ
  let π := B.jacquetMk ρ
  let M := (jacquetInductionFunctor D B B).obj A
  let prop := fun U : Subrepresentation M.ρ =>
    ∀ f : SmoothFunctions P τ, (∀ g, eval P τ f g ∈ U) →
      ∃ f₀ : SmoothFunctions P τ, Values X π O f₀ ∧ L f = L f₀
  suffices ht : prop ⊤ by exact fun f => ht f (fun _ => Submodule.mem_top)
  apply WholeStep.induction D B B hn A hA prop
  · intro f hf
    have hf0 : f = 0 := by
      apply Subtype.ext
      apply Subtype.ext
      funext g
      exact (Submodule.mem_bot ℂ).mp (hf g)
    subst f
    exact ⟨0,fun _ => ⟨0,fun _ h => (h rfl).elim,map_zero _⟩,rfl⟩
  intro s ih f hf
  let S := s.pair D B s.w.property
  have hv : Values X π S.upper f := hf
  have hp := B.isClosed_parabolic E.Carrier
  have hπ : ∀ (p : P) y, τ p (π y) = π (Induction.smoothInduced P X.obj.ρ p.val y) :=
    Transition.inducing_mk D B ρ
  rcases whole_ascent E.Carrier B hB s.w s.unsplit with ho | ⟨i,hi,hm,hs⟩
  · have he : cosetOrbit P P (permutation n E.Carrier s.w.val) = O := by
      apply (cosetOrbit_eq_iff_doubleCoset_eq _ _ _ _).mpr
      exact ((quotientMap_mem_cosetOrbit_iff _ _ _ _).mp
        (ho ((quotientMap_mem_cosetOrbit_iff _ _ _ _).mpr rfl))).symm
    have hop := open_reverse D B hB
    obtain ⟨F,hF,hr⟩ := split_open X hp S π hπ (he.symm ▸ hop) f hv
    obtain ⟨f₀,h₀,heq⟩ := ih (f - F) hr
    rw [he] at hF
    refine ⟨f₀ + F, add_values X π h₀ hF, ?_⟩
    rw [map_add, ← heq, map_sub, sub_add_cancel]
  · let C := shape (B.cuts.erase i)
    have h : C.cuts ⊆ B.cuts := by
      simpa only [C,shape,BlockShape.cuts_cutEquiv_symm] using Finset.erase_subset i B.cuts
    let T := s.pair D C hm
    let m : SmoothFunctions (C.parabolic E.Carrier) (Transition.inducing D C ρ) →
        SmoothFunctions P τ := Transition.cutMap D ρ h
    obtain ⟨F,_,hr⟩ := OrbitRegrouping.reduce (τ := τ)
      (ν := Transition.inducing D C ρ) X hp (C.isClosed_parabolic E.Carrier) S T π hπ
      (parabolic_le_of_cuts_subset h) (fun r => hs r.property)
      (upper_subset (E := E) B C h s.θ) (C.jacquetMk ρ) (Transition.inducing_mk D C ρ)
      m (by
        intro F g y hy
        exact (Transition.quotient_mk ρ (unipotentSubgroup_le_of_cuts_subset h) y).symm.trans
          (congrArg (Transition.quotient ρ (unipotentSubgroup_le_of_cuts_subset h)) hy)) f hv
    obtain ⟨f₀,h₀,heq⟩ := ih (f - m F) hr
    refine ⟨f₀,h₀,?_⟩
    rw [map_sub,show L (m F) = 0 from hL i hi h F, sub_zero] at heq
    exact heq

set_option maxHeartbeats 2400000 in
/-- Apply support induction to the class of the symmetric summand in the
terminal quotient of the pinned cut complex. -/
theorem cuspidalSpanning : CuspidalSpanningStatement.{u,v,w} := by
  intro p hp E K hK hKE σ hσ n k hn W _hr hB D θ hc hI S hs Z C hzero f
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  let := D.generalLinearTopologicalGroup n
  have hA : IsLeviQuasicuspidal W.shape W.tensor.representation :=
    (glCuspidalTensor.{max u v,u} p E D n hn W.shape (fun i => (W.label i).representative)).2.2
  obtain ⟨f₀,h₀,he⟩ := spanning D hn W.shape (shape W.shape.cuts) hB
    ((BlockShape.cutEquiv n).symm_apply_apply W.shape) W.tensor hA
    (Z.termProjection W.shape).toLinearMap
    (fun i hi _ y => Z.projection_insertTerm_map_erase W.shape hzero i hi y) f
  refine ⟨f₀,fun g => ?_,he⟩
  obtain ⟨y,hy,hy'⟩ := h₀ g
  exact ⟨y,hy,hy'.symm⟩

end Langlands.Endoscopy.TwistedAubert
