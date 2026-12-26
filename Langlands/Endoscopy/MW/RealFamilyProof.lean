import Langlands.Endoscopy.MW.RealFamily
import Langlands.Endoscopy.MW.KSpaceRestrictionProof
import Langlands.Endoscopy.MW.PureFrameProof
import Langlands.GroupScheme.SimplyConnected.DerivedCoverProof

/-! # Choosing forms with the given component at the neutral class -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW
namespace RealFamily

variable (A : Component ℝ)

private abbrev RepCocycle := FixedCocycle A (Iso.refl _)
private abbrev Classes := FixedClasses A (Iso.refl _)

private def neutral : RepCocycle A :=
  ⟨fun _ => 1, ⟨IsLocallyConstant.const _, fun _ _ => by rw [MonObj.comp_one, one_mul]⟩,
    fixedImage_id A _⟩

private def trivial : PureChart A (neutral A).val where
  B := A
  e := ⟨fun _ => MulEquiv.refl _, fun _ _ _ => rfl⟩
  s := ⟨fun _ => MulEquiv.refl _, fun _ _ _ => rfl⟩
  lift _ _ := rfl
  inner σ {_} a x := by
    change x = MulAut.conj (A.project (a ≫ (1 : barSpec ℝ ⟶ A.sc.X))) x
    rw [MonObj.comp_one, Component.project, MonObj.one_comp, MulAut.conj_apply,
      one_mul, inv_one, mul_one]
  innerSC σ {_} a x := by
    change x = MulAut.conj (a ≫ (1 : barSpec ℝ ⟶ A.sc.X)) x
    rw [MonObj.comp_one, MulAut.conj_apply, one_mul, inv_one, mul_one]

private def cl (c : RepCocycle A) : Classes A :=
  Quotient.mk (projectedSetoid A (Iso.refl _)) c

private theorem choice (h : RealPureChartStatement) (i : Classes A) :
    ∃ (p : RepCocycle A) (C : PureChart A p.val),
      cl A p = i ∧ (i = cl A (neutral A) → C.B = A) := by
  by_cases hi : i = cl A (neutral A)
  · exact ⟨neutral A, trivial A, hi.symm, fun _ => rfl⟩
  · obtain ⟨p, hp⟩ := Quotient.exists_rep i
    obtain ⟨C⟩ := h A p.val p.property.1
    exact ⟨p, C, hp, fun h' => (hi h').elim⟩

private theorem frame_refl {I : Type} {B : I → Component ℝ} (f : Frame B) : f.Equivalent f := by
  refine ⟨fun _ _ => 1, ?_, ?_⟩
  · intro i j T a x
    rw [MonObj.comp_one, Component.project, MonObj.one_comp, MulAut.conj_apply, one_mul,
      inv_one, mul_one]
  · intro i j σ
    rw [MonObj.comp_one, one_mul, inv_one, mul_one]

theorem existence (h : RealPureChartStatement) (hf : Finite (Classes A)) :
    ∃ (H : LocalKGroup ℝ) (i : H.Index), H.component i = A := by
  choose p C hp using choice A h
  let b := cl A (neutral A)
  have hen (c : Cochain A) (hc : Frame.IsCocycle A c) :
      ∃! i, Frame.SameImage A c (p i).val := by
    let t : RepCocycle A := ⟨c, hc, fixedImage_id A _⟩
    refine ⟨cl A t, Quotient.exact (hp (cl A t)).1.symm, ?_⟩
    intro i hi
    exact (hp i).1.symm.trans (Quotient.sound (show Frame.SameImage A t.val (p i).val from hi)).symm
  obtain ⟨f, _, _, _, hK⟩ :=
    pureFrame ℝ A (Classes A) (fun i => (p i).val) (fun i => (p i).property.1) hen C
  let M : MultipleGroup ℝ := {
    Index := Classes A
    nonempty := ⟨b⟩
    finite := hf
    component i := (C i).B
    frames := {e | f.Equivalent e}
    isClass := ⟨f, frame_refl f, fun _ => Iff.rfl⟩ }
  exact ⟨⟨M, isK_of_member (G := M) (f := f) (frame_refl f) hK⟩, b, (hp b).2 rfl⟩

theorem finiteImage (h : RealComponentExistenceStatement) : RealImageFiniteStatement := by
  intro A
  obtain ⟨H, i, hi⟩ := h A
  subst A
  obtain ⟨f, hf, _⟩ := H.isClass
  let := H.finite
  exact Finite.of_equiv H.Index ((ofOrdinary H f hf).indexEquiv i)

theorem ordinary (h : RealComponentExistenceStatement) : OrdinaryFamilyExistenceStatement := by
  intro G hG
  obtain ⟨D, S, d, π, hd⟩ := simplyConnectedDerivedCoverExistence ℝ G hG
  let A : Component ℝ := ⟨G, hG, D, d, hd.isDerivedSubgroup, S, π, hd.isSimplyConnectedCover⟩
  obtain ⟨H, i, hi⟩ := h A
  exact ⟨H, i, congrArg Component.G hi⟩

end RealFamily

theorem realFamily : RealFamilyStatement :=
  ⟨fun h => ⟨RealFamily.finiteImage, fun hf A => RealFamily.existence A h (hf A)⟩,
    fun hc => ⟨RealFamily.ordinary hc, kSpaceExistenceReduction.2 (RealFamily.ordinary hc)⟩⟩

end Langlands.Endoscopy.MW
