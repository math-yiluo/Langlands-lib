import Langlands.Endoscopy.CoTempered.SelectedApplication
import Langlands.Representation.CuspidalSupport.CompactRestrictionRealization
import Langlands.Representation.Families.InducedTwistPersistenceAlgebra
import Langlands.Representation.Filtration.MultiplicityAdditivityProof
import Langlands.Representation.Filtration.ObjectTransport
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.Filtration.GluedAtObject
import Langlands.Representation.Whittaker.MixedFunctionalBilinearBoundsProof

/-! # From split component exponents to the selected Jacquet filtration -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered.MainDiagram
universe g r a c d
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 180000

namespace Support
variable {M : Type g} [Group M] [TopologicalSpace M] [LocallyCompactSpace M]
  [NonarchimedeanGroup M] {A : Type a} [Group A] (ι : A →* M)
  {Y : Rep.{r} ℂ M}

/-- A central eigencharacter on any simple grade lifts through the
quotient of its upper step and the inclusion of that step. -/
theorem grade_exponent (had : IsAdmissible Y.ρ) {n : ℕ}
    (t : ObjectRepFiltration Y n) (ht : t.HasSimpleFactors) (j : Fin n)
    (hc : ∀ z, ι z ∈ Subgroup.center M) :
    ∃ θ : A →* ℂˣ, IsGeneralizedEigencharacter (Y.ρ.comp ι) θ ∧
      ∀ z v, (t.gradedRepresentation j).ρ (ι z) v = (θ z : ℂ) • v := by
  let Z := t.gradedRepresentation j
  have hZ : IsAdmissible Z.ρ := t.isAdmissible_gradedRepresentation
    CuspidalSupport.exists_compact_openSubgroup_le had j
  obtain ⟨χ, -, hχ⟩ := (admissibleSchur_centralCharacter Z.ρ hZ (ht j)).exists
  let θ := χ.comp (ι.codRestrict _ hc)
  have scal : ∀ z v, Z.ρ (ι z) v = (θ z : ℂ) • v := fun z => hχ ⟨ι z,hc z⟩
  have hi : Z.ρ.IsIrreducible := ht j
  let : Nontrivial Z := IsSimpleModule.nontrivial (MonoidAlgebra ℂ M) Z.ρ.asModule
  obtain ⟨v,hv⟩ := exists_ne (0 : Z)
  have he := isGeneralizedEigencharacter_of_eigenvector (Z.ρ.comp ι) θ hv (fun z => scal z v)
  let W := t.subrepresentation j.succ
  let f : W.toRepresentation.IntertwiningMap Y.ρ :=
    { toLinearMap := W.toSubmodule.subtype
      isIntertwining' := fun _ => rfl }
  have hW : IsAdmissible W.toRepresentation :=
    InducedTwistExclusion.isAdmissible_subrepresentation had W
  exact ⟨θ, InducedTwistPersistence.isGeneralizedEigencharacter_of_injective ι f
    (Submodule.injective_subtype _) θ
    (InducedTwistExclusion.isGeneralizedEigencharacter_of_surjective ι hc hW hZ.1
      (t.gradedProjection j).hom (t.gradedProjection_surjective j) θ he), scal⟩

variable {H : Type g} [Group H] {X : Rep.{r} ℂ H} (e : M ≃* H)
  (u : Representation.Equiv (X.ρ.comp e.toMonoidHom) Y.ρ)

/-- Evaluate a support filtration in subgroup coordinates. -/
def inLevi {n : ℕ} (s : ObjectRepFiltration X n) : ObjectRepFiltration Y n :=
  LengthTwo.transport u (s.comp e.toMonoidHom)

def onGrade {n : ℕ} (s : ObjectRepFiltration X n) (i : Fin n) :
    ((inLevi e u s).gradedRepresentation i).ρ.Equiv
      ((s.gradedRepresentation i).ρ.comp e.toMonoidHom) :=
  ((s.comp e.toMonoidHom).equivTransportGradedEquiv u i).symm.trans
    (s.compGradedEquiv e.toMonoidHom i)

variable {C : Type c} [Category.{d} C] {F : C ⥤ Rep.{r} ℂ H}
  {m : ℕ} {pieces : Fin m → C ⥤ Rep.{r} ℂ H}

def pieceChart {n : ℕ} (s : ObjectRepFiltration X n) (j : Fin n)
    {B : Rep.{r} ℂ H} (b : (s.gradedRepresentation j).ρ.Equiv B.ρ) :
    ((inLevi e u s).gradedRepresentation j).ρ.Equiv (B.ρ.comp e.toMonoidHom) :=
  (onGrade e u s j).trans (Representation.Equiv.mk b.toLinearEquiv (fun x => b.isIntertwining' (e x)))

/-- Pass from a functorial filtration to the two layers needed for the
selected summand. Finiteness and admissibility are only used on the
whole Jacquet module. The character test is on the geometric pieces. -/
theorem of_glued (glue : IsGluedFrom F pieces) (W : C) (i : Fin m)
    (chart : Representation.Equiv ((F.obj W).ρ.comp e.toMonoidHom) Y.ρ)
    (had : IsAdmissible Y.ρ) (hfin : IsFiniteLength (MonoidAlgebra ℂ M) Y.ρ.asModule)
    (B T : Rep.{r} ℂ M)
    (openPiece : Representation.Equiv (((pieces i).obj W).ρ.comp e.toMonoidHom) B.ρ)
    (shape : Nonempty (B.ρ.Equiv T.ρ) ∨
      ∃ U : Rep.{r} ℂ M, U.ρ.IsIrreducible ∧ ¬ Nonempty (U.ρ.Equiv T.ρ) ∧
        Nonempty (B.ρ.Equiv (T.ρ.prod U.ρ)))
    (hc : ∀ z, ι z ∈ Subgroup.center M)
    (χ : A →* ℂˣ) (acts : ∀ z v, T.ρ (ι z) v = (χ z : ℂ) • v)
    (away : ∀ b, b ≠ i → ∀ θ : A →* ℂˣ,
      IsGeneralizedEigencharacter (((pieces b).obj W).ρ.comp (e.toMonoidHom.comp ι)) θ →
      ∃ z, ‖(θ z : ℂ)‖ ≠ ‖(χ z : ℂ)‖) : SeparatedJacquetPieces Y T := by
  obtain ⟨n, α, s, hs⟩ := glue.exists_selected_filtration W (fun _ => True) (fun _ h => (h trivial).elim)
  let a := α.symm ⟨i,trivial⟩
  let S := inLevi e chart s
  refine ⟨n, S, a, ?_, ?_⟩
  · have h : (α a).val = i := by simp [a]
    have ha := hs a
    rw [h] at ha
    let f := (pieceChart e chart s a ha.some).trans openPiece
    rcases shape with b | ⟨U,hU,hne,⟨b⟩⟩
    · exact .inl ⟨f.trans b.some⟩
    · exact .inr ⟨U,hU,hne,⟨f.trans b⟩⟩
  · intro b hb
    have hbi : (α b).val ≠ i := by
      intro h
      apply hb
      exact α.injective ((Subtype.ext h : α b = ⟨i,trivial⟩).trans (α.apply_symm_apply _).symm)
    have hle : repLength (S.gradedRepresentation b).ρ ≤ repLength Y.ρ := by
      rw [repLength_eq_sum_of_filtration S]
      exact Finset.single_le_sum (f := fun j => repLength (S.gradedRepresentation j).ρ)
        (fun _ _ => zero_le) (Finset.mem_univ b)
    have hlen : IsFiniteLength (MonoidAlgebra ℂ M) (S.gradedRepresentation b).ρ.asModule :=
      Module.length_ne_top_iff.mp (ne_top_of_le_ne_top (Module.length_ne_top_iff.mpr hfin) hle)
    have hA := S.isAdmissible_gradedRepresentation
      CuspidalSupport.exists_compact_openSubgroup_le had b
    obtain ⟨k,t,ht⟩ := MultiplicityAdditivityProof.exists_series hlen
    refine ⟨k,t,ht,?_⟩
    intro j
    obtain ⟨θ,hθ,hj⟩ := grade_exponent ι hA t ht j hc
    let d := pieceChart e chart s b (hs b).some
    obtain ⟨z,hz⟩ := away _ hbi θ
      (InducedTwistPersistence.isGeneralizedEigencharacter_of_injective ι
        d.toIntertwiningMap d.injective θ hθ)
    exact ⟨ι z, θ z, χ z, hz, hj z, acts z⟩

end Support
end Langlands.Endoscopy.CoTempered.MainDiagram
