import Langlands.Stabilization.Geometric.Descent.FibreMass
import Langlands.Stabilization.Geometric.Descent.ProjectedSystem
import Langlands.Stabilization.Geometric.Descent.NoncentralRational

/-! # The function on rational classes given by the raw projections -/

noncomputable section

open Langlands.Global Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G} {C : CoefficientFamilies.{u,v,w,r} A}
    {d : RationalFibre q (A.semisimple e)} {p : RationalFibre.BoundedRep K d}

namespace RawInvariant

variable {f : RawInvariant χ S} (hp : e ∈ A.Γell → f.Projection (q := q) C e K)

/-- Use the mass in the ambient expansion for an elliptic label and extend
by zero. This definition involves no choice of descendant. -/
def fibreValue (d : RationalFibre q (A.semisimple e)) : ℂ :=
  if he : e ∈ A.Γell then (hp he).finite.choose.fibreMass d else 0

theorem fibreValue_eq (he : e ∈ A.Γell) (Y : InvariantExpansion A e K)
    (hy : ∀ j, f.Realized (Y.row j)) : fibreValue hp = Y.fibreMass := by
  funext c
  rw [fibreValue, dite_eq_left he,
    (hp he).finite.choose.fibreMass_eq rationalComponentRatio (hp he)
      (hp he).finite.choose_spec Y hy]

theorem fibreValue_zero (he : e ∉ A.Γell) : fibreValue hp = 0 := by
  funext c
  exact dite_eq_right he

theorem support_fibreValue : (Function.support (fibreValue hp)).Finite := by
  by_cases he : e ∈ A.Γell
  · rw [fibreValue_eq hp he _ (hp he).finite.choose_spec]
    exact InvariantExpansion.support_fibreMass _
  · simp [fibreValue_zero hp he]

theorem boundedRep_of_fibreValue_ne_zero (hd : fibreValue hp d ≠ 0) :
    Nonempty (RationalFibre.BoundedRep K d) := by
  unfold fibreValue at hd
  split at hd
  · rename_i he
    exact (hp he).finite.choose.boundedRep_of_ne_zero (hp he) (hp he).finite.choose_spec hd
  · exact (hd rfl).elim

theorem weight_mul_fibreValue
    (b : ∀ c : RationalFibre q (A.semisimple e), (Q.component c.val.1).points)
    (hb : ∀ c, ConjClasses.mk (b c) = c.val.2.val) :
    (fun c => fibreWeight q (A.semisimple e) (q.imageLevels K) b c * fibreValue hp c) =
      fibreValue hp := by
  funext c
  by_cases hz : fibreValue hp c = 0
  · rw [hz, mul_zero]
  obtain ⟨a⟩ := boundedRep_of_fibreValue_ne_zero hp hz
  have hw := a.weight_ne_zero rationalComponentRatio
  rw [RationalFibre.fibreWeight_eq b hb]
  have h : fibreWeight q (A.semisimple e) (q.imageLevels K) (fun t => t.val.2.rep) c = 1 := by
    exact ite_eq_left ((invariantWeight_ne_zero_iff _ _ _ _).mp hw)
  rw [h, one_mul]

theorem sum_fibreValue (hi : C.EllipticInputs)
    (b : ∀ c : RationalFibre q (A.semisimple e), (Q.component c.val.1).points)
    (hb : ∀ c, ConjClasses.mk (b c) = c.val.2.val) :
    C.aEll e = rationalDescentSum q (A.semisimple e) (q.imageLevels K) b (fibreValue hp) := by
  refine Eq.trans ?_ (congrArg finsum (weight_mul_fibreValue hp b hb).symm)
  by_cases he : e ∈ A.Γell
  · obtain ⟨Y, hy⟩ := (hp he).finite
    rw [fibreValue_eq hp he Y hy]
    exact Y.sum_fibreMass ((hp he).projects Y hy)
  · have h : C.aEll e = 0 := by_contra fun hn => he (hi.1 e hn).1
    rw [h, fibreValue_zero hp he]
    change 0 = ∑ᶠ _ : RationalFibre q (A.semisimple e), (0 : ℂ)
    simp

theorem fibreValue_of_rows (W : InvariantSliceRows.{u,v,w,r} f T.arch p)
    (hK : HyperspecialOutside S (K p.i)) (hint : ∀ᶠ v in cofinite, G.integralLevels p.i v ≤ K p.i v) :
    fibreValue hp d = W.data.term.value := by
  by_cases he : e ∈ A.Γell
  · obtain ⟨Y, hy⟩ := (hp he).finite
    rw [fibreValue_eq hp he Y hy]
    exact Y.fibreMass_eq_value rationalComponentRatio (hp he) hy W hK hint
  · rw [fibreValue, dite_eq_right he, W.rows.value_zero p.elliptic he]

end RawInvariant

namespace SystemSlice

variable {P : CoefficientSystem.{u,v,w,r} F} {X : P.Resolved}
    (B : X.RawFamilies)
    (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ X.cases)
    (hp : (B.a h).ProjectsOver (q := q) C e (B.K h))
    {p : RationalFibre.BoundedRep (B.K h) d} (Y : SystemSlice X T.arch p)

include B in
theorem endoscopicValue_eq (hdim : DescendantDimensionStatement.{u}) (hn : ¬ CentralΓ q A e)
    (ih : InductionHypothesis G (EllipticCase.toCoefficientCase ⁻¹' X.cases)) :
    Y.data.term.endoscopicValue = Y.data.term.value := by
  have hs : InductionStep Y.H G := Or.inl (hdim rationalComponentRatio F G Q Y.H q p.i p.s
    Y.l Y.E (fun hs => hn (p.central_iff.mpr fun _ => hs)))
  obtain ⟨R, r, hr, _⟩ := (B.source Y.mem).throughQuotient Y.l
  have hc := ih.of_kernel (B := Y.data.term.problem) Y.mem hs ⟨R, r, hr⟩
  exact Y.data.term.endoscopicValue_eq_value
    (Y.data.term.C.eqOn_unipotent coefficientRecursion Y.elliptic
      (fun a ha _ hadm => hc.1 a ha hadm))

theorem fibreValue_eq (hl : DescendantLevelsStatement.{u})
    (hu : UnipotentRawProjectionStatement.{u,v,w,r,u}) (ha : A.admissibleΓ e)
    (I : Y.ComparisonInputs B (B.a h) ((B.source h).good p.i)) :
    RawInvariant.fibreValue (fun he => hp e he rfl) d = Y.data.term.value := by
  have hi := integral_of_adelicLevels (H := G) (i := p.i) ((B.source h).adelic p.i)
  let M := Y.measuredOfProjection B hl hu (B.source h).unramified ha
    ((B.source h).adelic p.i) hp I
  let W := M.sliceRows hi unipotentOutside rationalUnipotentRatio (B.source h).unramified
    unipotentCentralProjection unipotentClass Y.elliptic
  exact RawInvariant.fibreValue_of_rows _ W ((B.source h).good p.i) hi

end SystemSlice
end Langlands.Stabilization.Geometric.Descent
