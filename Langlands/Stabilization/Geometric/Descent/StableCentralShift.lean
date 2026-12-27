import Langlands.Stabilization.Geometric.Descent.StableCentralFibre
import Langlands.Stabilization.Geometric.Descent.CentralJordanTransport
import Langlands.Stabilization.Geometric.Descent.NoncentralTransport
import Langlands.Stabilization.Geometric.Descent.CentralQuotientProduct
import Langlands.Stabilization.Geometric.Descent.MapUnipotentOrbit

/-! # Stable descent by central translation of regular test germs -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open GeometricRange

variable {F : Type} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved}

section General

variable {Z : GlobalCentralTorus G} {ξ : Z.Character} {U : GeometricTests ξ S}
    {D : DistributionBasis ξ S U}

private theorem sum_invariant {p : ξ.Part S} (b : D.U p) (f : U.space) :
    b.val f = ∑ i ∈ ((D.A p).repr b).support, (D.A p).repr b i * (D.A p i).val f := by
  have h := congrArg (fun x : D.U p => x.val f) ((D.A p).repr.symm_apply_apply b).symm
  simpa only [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Submodule.coe_sum, Submodule.coe_smul_of_tower, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul] using h

/-- Ordinary variation isolates finitely many extended labels at the same time. -/
theorem extended_variation (hv : D.LocalVariation elliptic) (p : ξ.Part S)
    (hp : elliptic.allowed p) (f : U.space) (s : Finset D.ΔE) :
    ∃ g ∈ U.adm, ∀ a ∈ s, D.endoscopic a g = if a.1 = p then D.endoscopic a f else 0 := by
  obtain ⟨_, _, hs⟩ := hv p hp f
  obtain ⟨g, h, _, _, hg⟩ := hs (s.biUnion fun a => (D.transfer a).support)
  refine ⟨g, h, ?_⟩
  rintro ⟨t, k⟩ hk
  have hcoord : ∀ i ∈ ((D.A t).repr (D.B t k)).support,
      (D.A t i).val g = if t = p then (D.A t i).val f else 0 := by
    intro i hi
    apply hg ⟨t, i⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨⟨t, k⟩, hk, ?_⟩
    rw [DistributionBasis.transfer, Finsupp.support_embDomain]
    exact Finset.mem_map.mpr ⟨i, hi, rfl⟩
  change (D.B t k).val g = if t = p then (D.B t k).val f else 0
  rw [sum_invariant _ g, sum_invariant _ f]
  split_ifs with he
  · exact Finset.sum_congr rfl fun i hi => congrArg (_ * ·) ((hcoord i hi).trans (ite_eq_left he))
  · exact Finset.sum_eq_zero fun i hi => mul_eq_zero_of_right _ ((hcoord i hi).trans (ite_eq_right he))

/-- Even across distinct semisimple parts, equality of distributions with an
admissible extended basis vector determines its label. -/
theorem extended_label_of_evaluation (hw : ξ.WeylConstant S) (hv : D.LocalVariation elliptic)
    (a b : D.ΔE) (ha : D.admissibleΔE a) (he : D.endoscopic a = D.endoscopic b) : a = b := by
  obtain ⟨p, i⟩ := a
  obtain ⟨r, j⟩ := b
  by_cases hpr : p = r
  · subst r
    exact congrArg (Sigma.mk p) ((D.B p).injective (Subtype.ext he))
  obtain ⟨f, hf⟩ : ∃ f, D.endoscopic ⟨p, i⟩ f ≠ 0 := by
    by_contra! hn
    exact (D.B p).ne_zero i (Subtype.ext (LinearMap.ext hn))
  have hp := (((localization D).2.2 hw).2.1 _).mp ha
  let s : Finset D.ΔE := {⟨p, i⟩, ⟨r, j⟩}
  obtain ⟨g, _, hg⟩ := extended_variation hv p hp f s
  have hi := hg ⟨p, i⟩ (by simp [s])
  have hj := hg ⟨r, j⟩ (by simp [s])
  rw [ite_eq_left rfl] at hi
  rw [ite_eq_right (Ne.symm hpr)] at hj
  exact (hf (hi.symm.trans ((congrArg (fun l => l g) he).trans hj))).elim

/-- Recover the actual lower solution used at a resolved setting. -/
theorem families_of_mem {C : CoefficientFamilies.{0,0,0,0} D}
    (h : (⟨G, Z, ξ, S, U, D, C⟩ : CoefficientCase F) ∈ W.cases)
    (hi : (⟨G, Z, ξ, S, U, D⟩ : GeometricSetting F) ∈ M.settings) :
    C = M.families ⟨_, hi⟩ (W.b ⟨_, hi⟩) := by
  have he := W.eq_of_setting h (B := (⟨G, Z, ξ, S, U, D,
    M.families ⟨_, hi⟩ (W.b ⟨_, hi⟩)⟩ : CoefficientCase F)) ⟨⟨_, hi⟩, rfl⟩ rfl
  exact eq_of_heq (CoefficientCase.mk.inj he).2.2.2.2.2.2

end General

variable {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.ΔE}
    {B : StableBase A e} {C : CoefficientFamilies.{0,0,0,0} A}
    {R : CentralTransfers M} {d : B.Fibre} {p : B.Representative d}

namespace StableBase.Term

/-- A comparison of test spaces in which the central representative acts by
translation and the two resulting stable germs agree on regular elements. -/
structure CentralPresentation (R : CentralTransfers M) (Y : Term W p) where
  transport : EllipticTransport M Y.slice.D A
  shift : CentralShift ⟨G, q.globalKernel, χ, S, T, A⟩
  member : shift ∈ R.shifts ⟨_, transport.tgt⟩
  point : shift.centre.onPoints B.i shift.z.val = p.s
  germs : ∀ f, Y.slice.J.ambientGerm A .stable f = Y.slice.J.descendantGerm Y.slice.D .stable
    (transport.basis.test.symm (shift.basis.test f))

namespace CentralPresentation

variable {Y : Term W p} (P : CentralPresentation R Y)

/-- Project the point defining the translation to the rational stable fibre. -/
def origin : B.CentralOrigin where
  x := p.image
  central := by
    apply (q.toCentralExtension.componentQuotient B.i).central_map
    rw [← P.point]
    unfold CentralSection
    rw [← (P.shift.centre.represents B.i).2]
    exact ⟨_, rfl⟩
  bounded := by
    apply (Q.boundedOutside_iff (q.index B.i)).mp
    apply GlobalKGroup.BoundedOutside.map (q.map B.i)
    rw [← P.point]
    exact P.shift.centre.boundedOutside_onPoints P.shift.z.property B.i
  localizes := p.matchesAt

theorem jordan_test (f : T.space) :
    A.endoscopic e f = Y.slice.D.endoscopic Y.a.val
      (P.transport.basis.test.symm (P.shift.basis.test f)) := by
  rw [Y.decomposition]
  exact Y.slice.R.transport_eval (E := Y.slice.D.endoscopic Y.a.val)
    (show Y.slice.D.endoscopic Y.a.val ∈ Set.range Y.slice.D.stableUnip from ⟨Y.a, rfl⟩)
    (P.germs f)

theorem coordinate_eq :
    P.transport.basis.endoscopic Y.a.val = P.shift.basis.endoscopic e := by
  have hw := R.weyl ⟨_, P.transport.tgt⟩ P.shift P.member
  have hv := R.variation ⟨_, P.transport.tgt⟩ P.shift P.member
  have ha := Y.slice.D.admissibleΔE_of_identity _
    ((Y.slice.D.mem_ΔEunipSupport_iff_part _).mp Y.a.property.1)
  apply extended_label_of_evaluation (D := A) hw hv _ _
    (P.transport.admissible_extended (q := QuotientFrame.globalExtension Y.E.center) (r := q) hw _ ha)
  apply LinearMap.ext
  intro g
  obtain ⟨f, rfl⟩ := P.shift.basis.test.surjective g
  have hl := P.transport.basis.extended Y.a.val.1 Y.a.val.2
    (P.transport.basis.test.symm (P.shift.basis.test f))
  rw [LinearEquiv.apply_symm_apply] at hl
  exact hl.trans ((P.jordan_test f).symm.trans (P.shift.basis.extended e.1 e.2 f).symm)

end CentralPresentation
end StableBase.Term

namespace StableSum

variable (Y : StableSum W C B)

/-- Central descent of the quotient coefficient by covariance and transport. -/
theorem quotientFormula_central (L : QuotientChoices Q)
    (d : B.Fibre) (hd : (Y.rep d).indicator ≠ 0) (P : (Y.term d hd).CentralPresentation R)
    (hR : R.InvariantForms W.b) (ha : A.admissibleΔE e)
    (hI : ∀ f ∈ (Y.term d hd).slice.U.adm, (P.transport.left W.b).invariantForm elliptic f =
      (P.transport.right W.b).invariantForm elliptic (P.transport.basis.test f)) :
    Y.QuotientFormula L := by
  have hcov : (P.transport.right W.b).bEll ⟨B.i, B.ambient⟩ e =
      (P.transport.right W.b).bEll ⟨B.i, B.ambient⟩ (P.shift.basis.endoscopic e) :=
    CentralTransfers.stable P.transport.inputs W.solves hR P.member ⟨B.i, B.ambient⟩ e ha
  apply (P.origin.quotientFormula_iff Y L d hd).mpr
  refine (congrArg (fun c => c.bEll ⟨B.i, B.ambient⟩ e)
    (families_of_mem Y.ambient P.transport.tgt)).trans ?_
  rw [families_of_mem (Y.term d hd).mem P.transport.src, hcov, ← P.coordinate_eq]
  exact (P.transport.stable W.solves hI ⟨_, (Y.term d hd).slice.descendant⟩ _
    ((Y.term d hd).slice.D.admissibleΔE_of_identity _
      (((Y.term d hd).slice.D.mem_ΔEunipSupport_iff_part _).mp (Y.term d hd).a.property.1))).symm

end StableSum
end Langlands.Stabilization.Geometric.Descent
