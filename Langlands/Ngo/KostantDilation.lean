import Langlands.Ngo.KostantOrbitClosure
import Langlands.GroupScheme.SplitExistence.LieWeights

/-! # Dilations of the section orbit -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Opposite
open Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Ngo.KostantDilation

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 6144

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (p : SplitPinning G)

/-- Point of the positive cocharacter at a unit of an extension field. -/
def scalePoint (a : Kˣ) : AffinePoints G K :=
  (Gm.affinePointsEquiv ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))).hom).symm a ≫
    p.positiveGm.hom.hom

theorem scale_grade (a : Kˣ) {n : ℤ} {v : Additive (lieKernel G k)}
    (hv : v ∈ principalGrade p n) :
    adjoint G K (scalePoint p a) (lieKernelMapLinear G (Algebra.ofId k K) v) =
      ((a ^ (p.positiveScale * n) : Kˣ) : K) • lieKernelMapLinear G (Algebra.ofId k K) v := by
  rw [principalGrade_eq_weightSpace_positiveGm] at hv
  let s := (Gm.affinePointsEquiv ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))).hom).symm a
  have h := mem_weightSpace.mp hv K s
  rw [SplitExistence.ChevalleyData.ChevGroup.characterValue_powerHom, show
    Gm.affinePointsEquiv ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))).hom s = a
      from MulEquiv.apply_symm_apply _ _] at h
  exact h

private theorem scale_centralizer (h : PrincipalGradingStatement.{u}) (hc : GoodCharacteristic k p.base)
    (a : Kˣ) {v : Additive (lieKernel G K)}
    (hv : v ∈ Submodule.span K (lieKernelMapLinear G (Algebra.ofId k K) '' (principalCentralizer p : Set _))) :
    adjoint G K (scalePoint p a) v ∈
      Submodule.span K (lieKernelMapLinear G (Algebra.ofId k K) '' (principalCentralizer p : Set _)) := by
  let φ := lieKernelMapLinear G (Algebra.ofId k K)
  let W := Submodule.span K (φ '' (principalCentralizer p : Set _))
  let ρ := adjoint G K (scalePoint p a)
  have := p.isConnectedReductive.smooth
  have hg := (h k G p hc).2.2.1
  have hc' : ringChar k = 0 ∨ 2 * (coxeterBound p.base - 1) < ringChar k :=
    hc.imp_right fun _ => by omega
  change ρ v ∈ W
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨v, hv, rfl⟩ := hu
    rw [principalCentralizer, hg.ker_raise_eq_iSup hc'] at hv
    refine Submodule.iSup_induction _ (motive := fun z => ρ (φ z) ∈ W) hv ?_ ?_ ?_
    · intro i z hz
      rw [show ρ (φ z) = _ from scale_grade p a hz.1]
      exact W.smul_mem _ (Submodule.subset_span ⟨z, hz.2, rfl⟩)
    · rw [map_zero, map_zero]; exact W.zero_mem
    · intro u v hu hv
      rw [map_add, map_add]
      exact W.add_mem hu hv
  | zero => rw [map_zero]; exact W.zero_mem
  | add u v _ _ hu hv => rw [map_add]; exact W.add_mem hu hv
  | smul r u _ hu => rw [map_smul]; exact W.smul_mem r hu

/-- Conjugation corrects the dilation on the lowering vector, while preserving
the direction space of the slice. -/
private theorem scale_slice (h : PrincipalGradingStatement.{u}) (hc : GoodCharacteristic k p.base)
    (a : Kˣ) {x : Additive (lieKernel G K)} (hx : InKostantSlice p x) :
    InKostantSlice p (adjoint G K (scalePoint p a) (((a ^ p.positiveScale : Kˣ) : K) • x)) := by
  let f := lieKernelMapLinear G (Algebra.ofId k K) (principalMinus p)
  let ρ := adjoint G K (scalePoint p a)
  have hf : ρ f = (↑((a ^ p.positiveScale)⁻¹) : K) • f := by
    simpa only [mul_neg_one, zpow_neg] using scale_grade p a (h k G p hc).2.1
  have hv := scale_centralizer p h hc a hx
  let c := (a ^ p.positiveScale : Kˣ)
  have he : ρ ((c : K) • x) - f = (c : K) • ρ (x - f) := by
    rw [map_smul, map_sub, hf, smul_sub, smul_smul]
    rw [show (c : K) * ↑((a ^ p.positiveScale)⁻¹) = 1 from c.mul_inv, one_smul]
  unfold InKostantSlice
  exact he.symm ▸ (Submodule.smul_mem _ (c : K) hv)

variable {p} {b : SchemeAction G (vectorScheme G)}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum} {ε : toralBase k p.rootDatum ⟶ vectorScheme G}

/-- Membership in the orbit of the section on geometric Lie points. -/
def InImage (b : SchemeAction G (vectorScheme G)) (ε : toralBase k p.rootDatum ⟶ vectorScheme G)
    (x : Additive (lieKernel G K)) : Prop :=
  (vectorPoints G K x).left (IsLocalRing.closedPoint K) ∈ Set.range (sectionOrbit b ε).left

lemma mem_slice_image (hε : IsKostantSection p χ ε) {x : Additive (lieKernel G K)}
    (hx : InKostantSlice p x) : InImage (p := p) b ε x := by
  have he := act_mem_sectionOrbit b ε 1 (vectorPoints G K x ≫ χ)
  rw [b.act_one, (hε.2 K x).mp hx] at he
  exact he

variable [IsAlgClosed K]

theorem act_image_iff (hb : RepresentsAdjoint G b) (hχ : IsCharacteristicMap p χ)
    (hε : IsKostantSection p χ ε) (hs : Smooth (sectionOrbit b ε).left)
    (g : AffinePoints G K) (x : Additive (lieKernel G K)) :
    InImage (p := p) b ε (adjoint G K g x) ↔ InImage (p := p) b ε x := by
  unfold InImage
  rw [← hb]
  exact act_mem_sectionOrbit_iff (hχ.adjoint_hom b hb) hε.1 _ _

/-- The open image is stable under all nonzero homotheties. -/
theorem smul_image (h : PrincipalGradingStatement.{u}) (hc : GoodCharacteristic k p.base)
    (hb : RepresentsAdjoint G b) (hχ : IsCharacteristicMap p χ)
    (hε : IsKostantSection p χ ε) (hs : Smooth (sectionOrbit b ε).left)
    {x : Additive (lieKernel G K)} (hx : InImage (p := p) b ε x) (c : K) (hc₀ : c ≠ 0) :
    InImage (p := p) b ε (c • x) := by
  have hd : 0 < p.positiveScale.toNat := by have := p.positiveScale_pos; omega
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq c hd
  have ha₀ : a ≠ 0 := fun e => hc₀ (by rw [← ha, e, zero_pow hd.ne'])
  let u := Units.mk0 a ha₀
  have hu : ((u ^ p.positiveScale : Kˣ) : K) = c := by
    rw [← Int.toNat_of_nonneg p.positiveScale_pos.le, zpow_natCast, Units.val_pow_eq_pow_val]
    exact ha
  let z := (vectorPoints G K x ≫ χ) ≫ ε
  let y := (vectorPoints G K).symm z
  have hy : InKostantSlice p y := hε.mem _
  obtain ⟨g, hg⟩ := exists_act_section_of_mem (hχ.adjoint_hom b hb) hε.1 (vectorPoints G K x) hx
  have hg' : adjoint G K g y = x := by
    apply (vectorPoints G K).injective
    rw [← hb, show vectorPoints G K y = z by exact Equiv.apply_symm_apply _ _]
    exact hg
  rw [← hg', ← map_smul, act_image_iff hb hχ hε hs, ← hu]
  exact (act_image_iff hb hχ hε hs (scalePoint p u) _).mp
    (mem_slice_image hε (scale_slice p h hc u hy))

end Langlands.Ngo.KostantDilation
