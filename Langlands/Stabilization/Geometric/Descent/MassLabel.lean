import Langlands.Stabilization.Geometric.Descent.LiftMass
import Langlands.Stabilization.Geometric.Descent.MeasuredComponentSum

/-! # Class mass descent on the extended distribution basis -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent.MeasuredOrbit

open SimultaneousClass

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {C : CoefficientFamilies.{u,v,w,r} A} {P : CoefficientSystem.{u,v,w,r} F} {W : P.Resolved}

/-- The class sum is needed only at the label under consideration.
A measured presentation supplies the ordinary inputs on each bounded fibre. -/
structure MassLabel (B : W.RawFamilies)
    (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases)
    (e : A.Γ) : Prop where
  admissible : A.admissibleΓ e
  agrees : (B.a h).AgreesOver (q := q) e (B.K h)
  cover : ∀ d : RationalFibre q (A.semisimple e), Nonempty (RationalFibre.BoundedRep (B.K h) d) →
    Nonempty (Presentation B h d)
  expansion : ∃ m : ↥(SimultaneousClass.atLabel q e (B.K h)) → ℂ,
    (B.a h).ClassMass m ∧ (Function.support m).Finite ∧ C.aEll e = ∑ᶠ c, m c

variable {B : W.RawFamilies}
    {h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases}
    {a : χ.OrbitalClass S} {d : RationalFibre q (A.semisimple e)}

private theorem zero_expansion (hn : e ∉ A.Γorb) :
    ∃ m : ↥(SimultaneousClass.atLabel q e (B.K h)) → ℂ, (B.a h).ClassMass m ∧
      (Function.support m).Finite ∧ C.aEll e = ∑ᶠ c, m c := by
  have hz : C.aEll e = 0 := by
    by_contra he
    obtain ⟨b, _, hb⟩ := ((W.elliptic h).1 e he).1
    exact hn ⟨b, hb⟩
  refine ⟨fun _ => 0, ⟨fun _ _ => rfl, ?_⟩, by simp, by simp [hz]⟩
  exact fun y he _ _ _ => (hn ⟨y.rep.orbitalClass, he⟩).elim

theorem LabelData.massLabel (O : LabelData B h e) : MassLabel B h e := by
  refine ⟨O.admissible, O.projectsOver.agreesOver, O.cover, ?_⟩
  by_cases he : e ∈ A.Γorb
  · obtain ⟨b, rfl⟩ := he
    exact (O.systemData (a := b) rfl).massData.expansion
  exact zero_expansion he

theorem SystemCover.presentation (U : SystemCover B h a)
    (hs : A.semisimple (A.orbital a) = A.semisimple e)
    (d : RationalFibre q (A.semisimple e)) (hd : Nonempty (RationalFibre.BoundedRep (B.K h) d)) :
    Nonempty (Presentation B h d) := by
  let t : RationalFibre q (A.semisimple (A.orbital a)) := ⟨d.val, by rw [hs]; exact d.property⟩
  obtain ⟨p, X, I⟩ := U t ⟨hd.some.reindex (d' := t) rfl⟩
  exact ⟨⟨a, hs, t, rfl, p, X, I⟩⟩

theorem systemCover_of_presentations (U : ∀ d : RationalFibre q (A.semisimple e),
    Nonempty (RationalFibre.BoundedRep (B.K h) d) → Nonempty (Presentation B h d))
    (hs : A.semisimple (A.orbital a) = A.semisimple e) : SystemCover B h a := by
  intro t ht
  let d : RationalFibre q (A.semisimple e) := ⟨t.val, by rw [← hs]; exact t.property⟩
  obtain ⟨Y⟩ := U d ⟨ht.some.reindex (d' := d) rfl⟩
  have hi : Y.t.val = t.val := Y.index
  let X := Y.X.relabel (b := a) (d := t) (Y.same.trans hs.symm) hi
  exact ⟨Y.p.reindex hi, X, Y.input.mem, Y.input.finite, Y.input.descent⟩


theorem massLabel_iff (hp : UnipotentRawProjectionStatement.{u,v,w,r,u}) :
    MassLabel B h e ↔ A.admissibleΓ e ∧ (B.a h).AgreesOver (q := q) e (B.K h) ∧
      SystemCover B h (A.semisimple e).asOrbital ∧
      ∀ a : χ.OrbitalClass S, A.orbital a = e → LiftSum B h a := by
  have hs := (A.semisimple e).semisimple_asOrbital A
  constructor
  · intro O
    refine ⟨O.admissible, O.agrees, systemCover_of_presentations O.cover hs, ?_⟩
    rintro b rfl
    have U := systemCover_of_presentations (a := b) O.cover rfl
    exact ((U.massData_iff hp).mp ⟨O.admissible, O.agrees, O.expansion⟩).2.2
  · rintro ⟨ha, hg, U, hl⟩
    have hcov := U.presentation hs
    refine ⟨ha, hg, hcov, ?_⟩
    by_cases he : e ∈ A.Γorb
    · obtain ⟨b, rfl⟩ := he
      have V := systemCover_of_presentations (a := b) hcov rfl
      exact ((V.massData_iff hp).mpr ⟨ha, hg, hl b rfl⟩).expansion
    exact zero_expansion he

namespace MassLabel

variable (O : MassLabel B h e) (hl : DescendantLevelsStatement.{u})
    (hp : UnipotentRawProjectionStatement.{u,v,w,r,u})
    (hdim : DescendantDimensionStatement.{u}) (hn : ¬ CentralΓ q A e)
    (ih : SmallerUnipotentComparison W G)

/-- The fibre sums of a finite class expansion. -/
def values : RationalFibre q (A.semisimple e) → ℂ := fibreSum O.expansion.choose

theorem support : (Function.support O.values).Finite :=
  support_fibreSum O.expansion.choose_spec.2.1

theorem zero (d : RationalFibre q (A.semisimple e))
    (hd : IsEmpty (RationalFibre.BoundedRep (B.K h) d)) : O.values d = 0 :=
  O.expansion.choose_spec.1.zero_of_no_lift d (not_nonempty_iff.mpr hd)

theorem nonelliptic (he : e ∉ A.Γell) : O.values = 0 := by
  funext d
  refine finsum_eq_zero_of_forall_eq_zero fun c => O.expansion.choose_spec.1.zero c.val ?_
  by_contra hw
  obtain ⟨x, hx, _, hrep⟩ := c.val.property
  rw [← hrep] at hw
  have hell := ((invariantWeight_ne_zero_iff (G.component x.i).reductive S
    (B.K h x.i) x.s).mp hw).1
  exact he (hx ▸ x.mem_Γell A ((elliptic_iff_isElliptic _ _ x.jordan.1).mpr hell))

include O hl hp in
private theorem zero_unrepresented (Y : Presentation B h d) (hne : e ∉ A.Γorb) :
    Y.X.atLabel e Y.X.C.aEll = 0 := by
  let X := Y.X
  have hpart : e.1 = (A.orbital Y.a).1 := GlobalCentralTorus.Character.part_eq_of_mem
    (A.liesOver e) (Y.same ▸ A.liesOver (A.orbital Y.a))
  have hadm : A.admissibleΓ (A.orbital Y.a) := by
    rw [DistributionBasis.admissibleΓ, Y.same]
    exact O.admissible
  have hag : (B.a h).AgreesOver (q := q) (A.orbital Y.a) (B.K h) :=
    fun y z hs => O.agrees y z (hs.trans Y.same)
  obtain ⟨s, _, _, _, hs, w, ⟨_, hw, I⟩, _⟩ := X.measured.normalize
  obtain ⟨Z⟩ := X.rows_of_agrees hs hw I hl hp (B.source h).unramified hadm ((B.source h).good _)
    ((B.source h).adelic _) hag Y.input.inputs
  change X.atLabel e X.C.aEll = 0
  unfold atLabel JordanSlice.GermTransport.lineOrbitSum
  have hz (b : ↥(X.D.ΓunipAt (X.H.indices S X.l))) :
      X.R.lineScalar (A.invariant e) b * X.C.aEll b.val = 0 :=
    by_contra fun h => hne (X.orbital_of_contributes hs hw I Z hpart b h)
  simp only [hz, finsum_zero, mul_zero]

include hl hp in
theorem eq_value (Y : Presentation B h d) : O.values d = Y.X.atLabel e Y.X.C.aEll := by
  by_cases he : e ∈ A.Γorb
  · obtain ⟨b, rfl⟩ := he
    let X := Y.X.relabel (b := b) (d := d) Y.same Y.index
    have J : X.SystemInput B (B.a h) := ⟨Y.input.mem, Y.input.finite, Y.input.descent⟩
    have H : MassData B h b := ⟨O.admissible, O.agrees, O.expansion⟩
    have heq := H.eq_value hl hp O.expansion.choose_spec.1 (X := X) J.inputs
    exact heq
  · have hne : e ∉ A.Γell := fun ⟨b, _, hb⟩ => he ⟨b, hb⟩
    rw [O.nonelliptic hne, Pi.zero_apply, O.zero_unrepresented hl hp Y he]

include hl hp hdim hn ih in
theorem eq_endoscopic (Y : Presentation B h d) : O.values d = Y.X.atLabel e Y.X.C.aEndEll := by
  have hnc : ¬ CentralΓ q A (A.orbital Y.a) := by rw [CentralΓ, Y.same]; exact hn
  have hs := hdim rationalComponentRatio F G Q Y.X.H q Y.p.i Y.p.s Y.X.l Y.X.E
    (fun hc => hnc (Y.p.central_iff.mpr fun _ => hc))
  have he := Y.X.C.eqOn_unipotent coefficientRecursion (W.elliptic Y.input.mem)
    (ih _ Y.input.mem hs)
  rw [O.eq_value hl hp Y]
  unfold atLabel JordanSlice.GermTransport.lineOrbitSum
  congr 1
  apply congrArg finsum
  funext b
  exact congrArg (_ * ·) (he (Y.X.D.ΓunipAt_subset _ b.property)).symm

include hl hp hdim hn ih in
theorem selection_iff (g : RationalFibre q (A.semisimple e) → ℂ) :
    LabelSelection B h e g ↔
      ∀ d, Nonempty (RationalFibre.BoundedRep (B.K h) d) → O.values d = g d := by
  constructor
  · intro hg d hd
    obtain ⟨Y, he⟩ := hg d hd
    exact (O.eq_endoscopic hl hp hdim hn ih Y).trans he
  · intro hg d hd
    obtain ⟨Y⟩ := O.cover d hd
    exact ⟨Y, (O.eq_endoscopic hl hp hdim hn ih Y).symm.trans (hg d hd)⟩


include hl hp hdim hn ih in
theorem componentSum_iff (Y : Presentation B h d) (x y : ℂ) :
    Y.X.ComponentSum e x y ↔ x = O.values d ∧ y = O.values d := by
  rw [Y.X.componentSum_iff, ← O.eq_value hl hp Y, ← O.eq_endoscopic hl hp hdim hn ih Y]

include O in
theorem sum_of_eq
    (hr : ∀ d : RationalFibre q (A.semisimple e),
      fibreWeight q (A.semisimple e) (q.imageLevels (B.K h)) (fun u => u.val.2.rep) d ≠ 0 →
        Nonempty (RationalFibre.BoundedRep (B.K h) d))
    {g : RationalFibre q (A.semisimple e) → ℂ}
    (hg : ∀ d, Nonempty (RationalFibre.BoundedRep (B.K h) d) → O.values d = g d) :
    HasRationalSum (B.K h) (A.semisimple e) g (C.aEll e) := by
  obtain ⟨hm, hf, he⟩ := O.expansion.choose_spec
  rw [he]
  exact hm.rationalSum hf hr hg

end MassLabel
end Langlands.Stabilization.Geometric.Descent.MeasuredOrbit
