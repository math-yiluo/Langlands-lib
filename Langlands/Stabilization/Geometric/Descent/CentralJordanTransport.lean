import Langlands.Stabilization.Geometric.Descent.CentralCovariance
import Langlands.Stabilization.Geometric.Descent.CentralFibre

/-! # Identifying a translated unipotent coordinate in rational descent -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open GeometricRange

variable {F : Type} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {ζ : q.globalKernel.Character}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T} {e : D.Γ}
    {M : CoefficientSystem.{0,0,0,0} F} {b : ∀ i, M.Lower i}

/-- Equality with an admissible basis distribution determines the entire
index, including its part. -/
theorem label_of_evaluation (hw : ζ.WeylConstant S) (hv : D.LocalVariation elliptic)
    (a d : D.Γ) (ha : D.admissibleΓ a) (h : D.invariant a = D.invariant d) : a = d := by
  obtain ⟨p, i⟩ := a
  obtain ⟨r, j⟩ := d
  by_cases hpr : p = r
  · subst r
    exact congrArg (Sigma.mk p) ((D.A p).injective (Subtype.ext h))
  obtain ⟨f, hf⟩ : ∃ f, D.invariant ⟨p, i⟩ f ≠ 0 := by
    by_contra! hn
    exact (D.A p).ne_zero i (Subtype.ext (LinearMap.ext hn))
  have hp := (((localization D).2.2 hw).1 _).mp ha
  obtain ⟨_, _, hs⟩ := hv p hp f
  let s : Finset D.Γ := {⟨p, i⟩, ⟨r, j⟩}
  obtain ⟨g, _, _, _, hg⟩ := hs s
  have hi := hg ⟨p, i⟩ (by simp [s])
  have hj := hg ⟨r, j⟩ (by simp [s])
  rw [ite_eq_left rfl] at hi
  rw [ite_eq_right (Ne.symm hpr)] at hj
  exact (hf (hi.symm.trans ((congrArg (fun l => l g) h).trans hj))).elim

theorem BasisTransport.eq_of_shift {H : GlobalKGroup F} {Z : GlobalCentralTorus H}
    {ξ : Z.Character} {U : GeometricTests ξ S} {A : DistributionBasis ξ S U}
    (L : BasisTransport A D) (B : BasisTransport D D) (a : A.Γ) (d : D.Γ)
    (h : ∀ f, D.invariant d f = A.invariant a (L.test.symm (B.test f))) :
    D.invariant (L.invariant a) = D.invariant (B.invariant d) := by
  apply LinearMap.ext
  intro g
  obtain ⟨f, rfl⟩ := B.test.surjective g
  have hl : D.invariant (L.invariant a) (L.test (L.test.symm (B.test f))) =
      A.invariant a (L.test.symm (B.test f)) := L.ordinary a.1 a.2 _
  rw [LinearEquiv.apply_symm_apply] at hl
  exact hl.trans ((h f).symm.trans (B.ordinary d.1 d.2 f).symm)

theorem EllipticTransport.shift_unip {H : GlobalKGroup F} {Z : GlobalCentralTorus H}
    {ξ : Z.Character} {U : GeometricTests ξ S} {A : DistributionBasis ξ S U}
    (L : EllipticTransport M A D) (B : BasisTransport D D)
    (hw : ζ.WeylConstant S) (hv : D.LocalVariation elliptic)
    (a : A.Γ) (d : D.Γ) (hu : a ∈ A.Γunip)
    (h : ∀ f, D.invariant d f = A.invariant a (L.basis.test.symm (B.test f))) :
    L.basis.invariant a = B.invariant d := by
  have ha := A.admissibleΓ_of_identity a ((A.mem_Γunip_iff_part a).mp hu)
  obtain ⟨f, hf⟩ : ∃ f, A.invariant a f ≠ 0 := by
    by_contra! hn
    exact (A.A a.1).ne_zero a.2 (Subtype.ext (LinearMap.ext hn))
  have hp := (((localization A).2.2 L.weyl).1 a).mp ha
  obtain ⟨_, _, hs⟩ := L.variation a.1 hp f
  obtain ⟨g, hg, _, _, hg'⟩ := hs {a}
  have hi := hg' a (Finset.mem_singleton_self _)
  rw [ite_eq_left rfl] at hi
  have hn : (D.A (L.basis.part a.1) (L.basis.gamma _ a.2)).val (L.basis.test g) ≠ 0 :=
    fun h' => hf (hi.symm.trans ((L.basis.ordinary a.1 a.2 g).symm.trans h'))
  have hr := PeriodTransfers.allowed_of_eval (D := D) hw _ (L.basis.adm g hg) hn
  exact label_of_evaluation (q := q) (D := D) hw hv (L.basis.invariant a) (B.invariant d)
    ((((localization D).2.2 hw).1 _).mpr hr) (L.basis.eq_of_shift (q := q) B a d h)

namespace InvariantTerm

variable {R : CentralTransfers M} {C : CoefficientFamilies.{0,0,0,0} D}
    {Y : InvariantTerm.{0,0,0,0} D e}

/-- Identification of the central descendant with the ambient setting.
The test map is directed from the descendant to the ambient group.
The regular germ is compared after translation by the actual lift. -/
structure CentralPresentation (R : CentralTransfers M) (b : ∀ i, M.Lower i)
    (C : CoefficientFamilies.{0,0,0,0} D) (Y : InvariantTerm.{0,0,0,0} D e) where
  transport : EllipticTransport M Y.D D
  left : Y.C = transport.left b
  right : C = transport.right b
  shift : CentralShift ⟨G, q.globalKernel, ζ, S, T, D⟩
  member : shift ∈ R.shifts ⟨_, transport.tgt⟩
  point : shift.centre.onPoints Y.i shift.z.val = Y.s
  germs : ∀ f, Y.J.ambientGerm D .ordinary f =
    Y.J.descendantGerm Y.D .ordinary (transport.basis.test.symm (shift.basis.test f))

namespace CentralPresentation

variable (P : CentralPresentation R b C Y)

theorem jordan_test (f : T.space) :
    D.invariant e f = Y.D.invariant Y.coordinate.val
      (P.transport.basis.test.symm (P.shift.basis.test f)) := by
  rw [Y.jordan]
  exact Y.R.transport_eval (E := Y.D.invariant Y.coordinate.val)
    (show Y.D.invariant Y.coordinate.val ∈ Set.range (Y.D.invariantUnipAt (Y.H.indices S Y.l))
      from ⟨Y.coordinate, rfl⟩) (P.germs f)

theorem coordinate_eq :
    P.transport.basis.invariant Y.coordinate.val = P.shift.basis.invariant e := by
  exact P.transport.shift_unip (q := q) P.shift.basis
    (R.weyl ⟨_, P.transport.tgt⟩ P.shift P.member)
    (R.variation ⟨_, P.transport.tgt⟩ P.shift P.member) Y.coordinate.val e
    (Y.D.ΓunipAt_subset (Y.H.indices S Y.l) Y.coordinate.property) P.jordan_test

include P in
/-- For the non-quasi-split group the change of presentation requires
only the proper contribution. -/
theorem nonquasi (hb : M.IsSolution b) (hI : R.InvariantForms b)
    (hg : ¬ G.toMultipleGroup.IsQuasiSplit) (ha : D.admissibleΓ e) :
    C.aEndEll e = Y.C.aEndEll Y.coordinate.val := by
  have hcov : (P.transport.right b).aEndEll e =
      (P.transport.right b).aEndEll (P.shift.basis.invariant e) :=
    CentralTransfers.endoscopic P.transport.inputs hb hI P.member e ha
  rw [P.right, P.left, hcov, ← P.coordinate_eq]
  have hu := Y.D.ΓunipAt_subset _ Y.coordinate.property
  have had := Y.D.admissibleΓ_of_identity _ ((Y.D.mem_Γunip_iff_part _).mp hu)
  have hp := (((localization Y.D).2.2 P.transport.weyl).1 _).mp had
  have he := P.transport.basis.repr_A Y.coordinate.val.1
    ((P.transport.right b).properSum elliptic (P.transport.basis.part Y.coordinate.val.1))
    Y.coordinate.val.2
  rw [← P.transport.proper_eq hb _ hp] at he
  simp only [CoefficientFamilies.aEndEll, CoefficientFamilies.endoscopicCoordinates,
    CoefficientFibre.endoscopicCoeff, decide_eq_false hg,
    decide_eq_false (mt P.transport.quasi.mp hg), Bool.false_eq_true, ite_false, add_zero]
  exact he.symm

end CentralPresentation
end InvariantTerm
end Langlands.Stabilization.Geometric.Descent
