import Langlands.Representation.Aubert.General.FaceTerminal

/-! # Support under the inverse term comparison -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
open CategoryTheory
universe uI uG uV

namespace Langlands.Aubert.General.FaceStage
open CutComplex
variable {ι κ : Type uI} [LinearOrder ι] [Fintype ι] [LinearOrder κ] [Fintype κ]
  {G B : Type uG} [Group G] [Group B] [TopologicalSpace G] [TopologicalSpace B]
  [LocallyCompactSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace B] [NonarchimedeanGroup B]

section
variable {Q M N : Subgroup G} (h : IsSemidirectDecomposition Q M N)
  (hc : IsClosed (N : Set G)) (b : B ≃ₜ* M)

omit [LocallyCompactSpace B] [NonarchimedeanGroup B] in
theorem coarseEval_levi (Y : SmoothRep.{0,uG,max uG uV} ℂ B)
    (f : (coarseInduction.{uG,uV} h hc b).obj Y) (y : G) (z : B) :
    coarseEval.{uG,uV} h hc b Y f ((b z : G) * y) =
      (HaarModulus.closedHalfCharacter N hc Q h.le_normalizer (sectionHom h b z) : ℂ) •
        Y.representation z (coarseEval.{uG,uV} h hc b Y f y) := by
  have he := normalizedInductionFunctor_covariant h hc (SmoothRep.pullback b.symm Y) f
    (sectionHom h b z) y
  change coarseEval.{uG,uV} h hc b Y f ((b z : G) * y) =
    (HaarModulus.closedHalfCharacter N hc Q h.le_normalizer (sectionHom h b z) : ℂ) •
      Y.representation (project h b (sectionHom h b z)) (coarseEval.{uG,uV} h hc b Y f y) at he
  rw [project_section] at he
  exact he

/-- To test vanishing at an outer point it suffices to evaluate the inner section
at the identity over all Levi translates of that point. -/
theorem coarseEval_zero {R L V : Subgroup B} (hR : IsSemidirectDecomposition R L V)
    (hcR : IsClosed (V : Set B)) (n : G) (A : SmoothRep.{0,uG,max uG uV} ℂ G)
    (f : (stagedTerm.{uG,uV} h hc b hR hcR).obj A) (y : G)
    (hf : ∀ z : B, stagedEval.{uG,uV} h hc b n hR hcR A f (n⁻¹ * ((b z : G) * y)) = 0) :
    coarseEval.{uG,uV} h hc b
      ((inductionJacquetFunctor.{uG,uV} hR hcR).obj ((coarseJacquet h hc b).obj A)) f y = 0 := by
  let X := (coarseJacquet h hc b).obj A
  let Y := (inductionJacquetFunctor.{uG,uV} hR hcR).obj X
  apply Subtype.ext
  apply Subtype.ext
  funext z
  specialize hf z
  unfold stagedEval at hf
  rw [mul_inv_cancel_left, coarseEval_levi.{uG,uV}] at hf
  let c := HaarModulus.closedHalfCharacter N hc Q h.le_normalizer (sectionHom h b z)
  change (c : ℂ) • termEval.{uG,uV} hR hcR X (coarseEval.{uG,uV} h hc b Y f y) (1 * z) = 0 at hf
  rw [one_mul] at hf
  exact (smul_eq_zero.mp hf).resolve_left c.ne_zero

end

namespace Comparison
variable {C : Complex.ParabolicFamily ι B} {D : Complex.ParabolicFamily κ G} (E : Comparison C D)
  (A : SmoothRep.{0,uG,max uI uG uV} ℂ G)

omit [LinearOrder ι] in
/-- An ambient section supported over a left Levi-stable set pulls back to a
staged section supported in that set, after translation by the fixed lift. -/
theorem component_inv_support (s : Finset ι) (S : Set G)
    (hS : ∀ (z : B) (y : G), y ∈ S → (E.b z : G) * y ∈ S)
    (F : (E.targetTerm.{uI,uG,uV} s).obj A)
    (hF : ∀ g : G, E.n * g ∉ S →
      termEval.{uG,max uI uV} (D.dec (face E.e s)) (D.closed (face E.e s)) A F g = 0)
    (y : G) (hy : y ∉ S) :
    coarseEval.{uG,max uI uV} E.dec E.closed E.b
      ((inductionJacquetFunctor.{uG,max uI uV} (C.dec s) (C.closed s)).obj
        (E.restrict.{uI,uG,uV}.obj A)) (SmoothRep.hom ((E.component.{uI,uG,uV} s).inv.app A) F) y = 0 := by
  let f := SmoothRep.hom ((E.component.{uI,uG,uV} s).inv.app A) F
  have hcomp : SmoothRep.hom ((E.component.{uI,uG,uV} s).hom.app A) f = F := by
    exact (SmoothRep.equivOfIso ((E.component.{uI,uG,uV} s).app A)).toLinearEquiv.apply_symm_apply F
  apply coarseEval_zero.{uG,max uI uV} E.dec E.closed E.b (C.dec s) (C.closed s) E.n A f y
  intro z
  let g := E.n⁻¹ * ((E.b z : G) * y)
  have hg : E.n * g ∉ S := by
    unfold g
    rw [mul_inv_cancel_left]
    intro h
    apply hy
    simpa using hS z⁻¹ _ h
  have he := E.component_eval.{uI,uG,uV} A s f g
  rw [hcomp, hF g hg] at he
  apply (collapseEquiv E.dec E.closed E.b E.n (C.U s) (D.U (face E.e s))
    (E.limit s) (E.radical s) A).injective
  rw [map_zero]
  exact he.symm

variable {k : ℕ} (s : {s : Finset ι // s.card = k})

/-- Lift a section in the ambient summand to the inverse staged term, then pass
to the inner terminal quotient inside coarse induction. -/
def sectionLift (F : (E.targetTerm.{uI,uG,uV} s.val).obj A) :
    E.induce.{uI,uG,uV}.obj ((terminal.{uI,uG,uV} C k).obj (E.restrict.{uI,uG,uV}.obj A)) :=
  SmoothRep.hom (E.induce.{uI,uG,uV}.map
      ((intoTerminal.{uI,uG,uV} C s).app (E.restrict.{uI,uG,uV}.obj A)))
    (SmoothRep.hom ((E.component.{uI,uG,uV} s.val).inv.app A) F)

theorem sectionLift_support (S : Set G)
    (hS : ∀ (z : B) (y : G), y ∈ S → (E.b z : G) * y ∈ S)
    (F : (E.targetTerm.{uI,uG,uV} s.val).obj A)
    (hF : ∀ g : G, E.n * g ∉ S →
      termEval.{uG,max uI uV} (D.dec (face E.e s.val)) (D.closed (face E.e s.val)) A F g = 0)
    (y : G) (hy : y ∉ S) :
    coarseEval.{uG,max uI uV} E.dec E.closed E.b
      ((terminal.{uI,uG,uV} C k).obj (E.restrict.{uI,uG,uV}.obj A))
      (E.sectionLift.{uI,uG,uV} A s F) y = 0 := by
  let φ := SmoothRep.hom ((intoTerminal.{uI,uG,uV} C s).app (E.restrict.{uI,uG,uV}.obj A))
  exact (congrArg φ (E.component_inv_support.{uI,uG,uV} A s.val S hS F hF y hy)).trans (map_zero φ)

end Comparison
end Langlands.Aubert.General.FaceStage
