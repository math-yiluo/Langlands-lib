import Langlands.Stabilization.Geometric.Descent.InnerSlice

/-! # Independence of the single unipotent coefficient at each rational class -/

noncomputable section

open Langlands.Global Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent.InnerSlice

private theorem replace_one {I : Type*} (w f : I → ℂ) (R : I → ℂ → Prop)
    (hf : ∀ i, w i ≠ 0 → R i (f i)) (c : ℂ)
    (hs : ∀ g : I → ℂ, (∀ i, w i ≠ 0 → R i (g i)) →
      (Function.support fun i => w i * g i).Finite ∧ c = ∑ᶠ i, w i * g i)
    (i : I) (hi : w i ≠ 0) (z : ℂ) (hz : R i z) : f i = z := by
  let g := Function.update f i z
  have hg (j : I) (hj : w j ≠ 0) : R j (g j) := by
    by_cases h : j = i
    · subst j
      simpa only [g, Function.update_self] using hz
    · simpa only [g, Function.update_of_ne h] using hf j hj
  obtain ⟨h₁, e₁⟩ := hs f hf
  obtain ⟨h₂, e₂⟩ := hs g hg
  have he : ∑ᶠ j, (w j * f j - w j * g j) = 0 := by
    rw [finsum_sub_distrib h₁ h₂, ← e₁, ← e₂, sub_self]
  rw [finsum_eq_single _ i] at he
  · simpa only [g, Function.update_self] using mul_left_cancel₀ hi (sub_eq_zero.mp he)
  · intro j hj
    simp only [g, Function.update_of_ne hj, sub_self]

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {C : CoefficientFamilies.{u,v,w,r} A}
    {P : CoefficientSystem.{u,v,w,r} F} {X : P.Resolved}
    (B : X.RawFamilies)
    (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ X.cases)
    (hsc : Q.toMultipleGroup.SimplyConnectedDerived)

/-- The value `z` comes from some bounded lift with a valid comparison. -/
def Realizes (d : RationalFibre q (A.semisimple e)) (z : ℂ) : Prop :=
  ∃ (p : RationalFibre.BoundedRep (B.K h) d) (Y : InnerSlice X p),
    Y.Compares hsc B ((B.source h).good p.i) (B.a h) ∧ z = Y.C.aEll (Y.coordinate hsc).val

section Descent

variable (hl : DescendantLevelsStatement.{u}) (hp : UnipotentRawProjectionStatement.{u,v,w,r,u})
    (ha : A.admissibleΓ e)
    (hproj : e ∈ A.Γell → e ∉ A.Γunip → (B.a h).Projection (q := q) C e (B.K h))

include hl hp ha hproj in
theorem descent (f : RationalFibre q (A.semisimple e) → ℂ)
    (hf : ∀ d, fibreWeight q (A.semisimple e) (q.imageLevels (B.K h)) (fun a => a.val.2.rep) d ≠ 0 →
      Realizes B h hsc d (f d))
    (b : ∀ d : RationalFibre q (A.semisimple e), (Q.component d.val.1).points)
    (hb : ∀ d, ConjClasses.mk (b d) = d.val.2.val) :
    (Function.support fun d => fibreWeight q (A.semisimple e) (q.imageLevels (B.K h)) b d *
      f d).Finite ∧ C.aEll e = rationalDescentSum q (A.semisimple e) (q.imageLevels (B.K h)) b f := by
  unfold Realizes at hf
  choose R W hW using hf
  let Z := MeasuredSystem.ofSimplyConnectedDerived B h hl hp hsc ha hproj R
    (fun d hd => (W d hd).toSystemSlice hsc) (fun d hd => (hW d hd).1)
  have hd := Z.descent unipotentOutside rationalUnipotentRatio unipotentCentralProjection
    unipotentClass invariantDescent ha
  have he : (fun d => Z.sum.weight d * Z.sum.inner d) =
      fun d => fibreWeight q (A.semisimple e) (q.imageLevels (B.K h)) b d * f d := by
    funext d
    change _ = fibreWeight q (A.semisimple e) (q.imageLevels Z.K) b d * f d
    rw [← Z.sum.weight_eq_image b hb d, Z.sum.inner_eq_singleInvariant hsc]
    by_cases hw : Z.sum.weight d ≠ 0
    · rw [InvariantSum.singleInvariant, dite_eq_left hw, (hW d hw).2]
      apply congrArg (Z.sum.weight d * ·)
      exact congrArg (W d hw).C.aEll (congrArg Subtype.val ((W d hw).term_coordinate hsc))
    · rw [not_ne_iff.mp hw, zero_mul, zero_mul]
  refine ⟨he ▸ hd.1, hd.2.trans ?_⟩
  exact congrArg finsum he

include hl hp ha hproj in
theorem independent (f : RationalFibre q (A.semisimple e) → ℂ)
    (hf : ∀ d, fibreWeight q (A.semisimple e) (q.imageLevels (B.K h)) (fun a => a.val.2.rep) d ≠ 0 →
      Realizes B h hsc d (f d))
    (d : RationalFibre q (A.semisimple e)) (p : RationalFibre.BoundedRep (B.K h) d)
    (Y : InnerSlice X p) (hY : Y.Compares hsc B ((B.source h).good p.i) (B.a h)) :
    f d = Y.C.aEll (Y.coordinate hsc).val :=
  replace_one _ f (Realizes B h hsc) hf (C.aEll e)
    (fun g hg => descent B h hsc hl hp ha hproj g hg (fun a => a.val.2.rep)
      (fun a => a.val.2.mk_rep))
    d (p.weight_ne_zero rationalComponentRatio) _ ⟨p, Y, hY, rfl⟩

end Descent

include B in
theorem endoscopic_eq {K : ∀ i, Levels (G.component i).G}
    {d : RationalFibre q (A.semisimple e)} {p : RationalFibre.BoundedRep K d}
    (Y : InnerSlice X p) (hdim : DescendantDimensionStatement.{u}) (hn : ¬ CentralΓ q A e)
    (ih : InductionHypothesis G (EllipticCase.toCoefficientCase ⁻¹' X.cases)) :
    Y.C.aEndEll (Y.coordinate hsc).val = Y.C.aEll (Y.coordinate hsc).val := by
  have hs : InductionStep Y.H G :=
    Or.inl (hdim rationalComponentRatio F G Q Y.H q p.i p.s Y.l Y.E
      (fun h => hn (p.central_iff.mpr fun _ => h)))
  obtain ⟨R, r, hr, _⟩ := (B.source Y.mem).throughQuotient Y.l
  have hc := ih.of_kernel (B := (Y.toSystemSlice hsc).data.term.problem)
    Y.mem hs ⟨R, r, hr⟩
  exact Y.C.eqOn_unipotent coefficientRecursion (Y.toSystemSlice hsc).elliptic
    (fun a ha _ hadm => hc.1 a ha hadm) (Y.D.ΓunipAt_subset _ (Y.coordinate hsc).property)

end Langlands.Stabilization.Geometric.Descent.InnerSlice
