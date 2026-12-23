import Langlands.Endoscopy.Weighted.PinnedLift
import Langlands.Endoscopy.Weighted.KostantCorrectionWords

/-! # Relative transport between two pinned cells -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.Ngo
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Endoscopy.Weighted.PinnedTransition
open KostantTransition
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} {c : p.base.support → ℤ}
  (r : KostantRootMaps p c) (a : p.base.support)

local instance : p.rootDatum.IsReduced := p.isReduced

/-- A square root of the ratio of corresponding root values, even in the root. -/
structure SquareRatio (z y : RegularCartan p) (t : p.rootIndex → kˣ) : Prop where
  sq (i : p.rootIndex) : t i ^ 2 = y.value i / z.value i
  opposite (i j : p.rootIndex) : p.rootDatum.root i = -p.rootDatum.root j → t i = t j

def positive (p : SplitPinning G) : Finset p.rootIndex :=
  letI := Fintype.ofFinite p.rootIndex
  Finset.univ.filter p.base.IsPos

theorem mem_positive (i : p.rootIndex) : i ∈ positive p ↔ p.base.IsPos i := by
  simp [positive]

/-- Evaluate the positive coroots at the given roots of the ratios. -/
def ratio (p : SplitPinning G) (t : p.rootIndex → kˣ) : Lie.AffinePoints G k :=
  (∏ i ∈ positive p, cartanCoroot p i (t i)) ≫ p.inclusion.hom.hom

private theorem reflect_mem (i : p.rootIndex) (hi : i ∈ (positive p).erase a.val) :
    p.rootDatum.reflectionPerm a i ∈ (positive p).erase a.val := by
  rw [Finset.mem_erase, mem_positive] at hi ⊢
  refine ⟨fun e => ?_, hi.2.reflectionPerm a.property hi.1⟩
  have he : i = p.rootDatum.reflectionPerm a a := by
    exact (p.rootDatum.reflectionPerm_self a i).symm.trans (congrArg (p.rootDatum.reflectionPerm a) e)
  have h := hi.2
  rw [he] at h
  exact (RootPairing.Base.IsPos.neg_iff_not p.base a).mp h
    (p.base.isPos_of_mem_support a.property)

private theorem coroot_neg (t : kˣ) :
    cartanCoroot p (p.rootDatum.reflectionPerm a a) t = (cartanCoroot p a t)⁻¹ := by
  unfold cartanCoroot
  rw [RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_self,
    ← neg_one_zsmul, comp_groupHom_zsmul, zpow_neg_one]

private theorem coroot_mul (i : p.rootIndex) (x y : kˣ) :
    cartanCoroot p i (x * y) = cartanCoroot p i x * cartanCoroot p i y := by
  unfold cartanCoroot
  rw [map_mul, MonObj.mul_comp]

private theorem conjugate_product (s : Finset p.rootIndex) (t : p.rootIndex → kˣ) :
    representative r a * ((∏ i ∈ s, cartanCoroot p i (t i)) ≫ p.inclusion.hom.hom) =
      ((∏ i ∈ s, cartanCoroot p (p.rootDatum.reflectionPerm a i) (t i)) ≫ p.inclusion.hom.hom) *
        representative r a := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, MonObj.one_comp, mul_one, one_mul]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, MonObj.mul_comp, MonObj.mul_comp,
      ← mul_assoc, mul_inv_eq_iff_eq_mul.mp (conjugate_coroot r a i (t i)), mul_assoc, ih, mul_assoc]

variable {z y : RegularCartan p} {t : p.rootIndex → kˣ}

private theorem simple_ratio (h : SquareRatio z y t) :
    cartanCoroot p a (y.value a) * (cartanCoroot p a (t a))⁻¹ =
      cartanCoroot p a (t a) * cartanCoroot p a (z.value a) := by
  have e := eq_div_iff_mul_eq'.mp (h.sq a)
  rw [← e, sq, coroot_mul, coroot_mul]
  simp only [mul_right_comm _ (cartanCoroot p a (z.value a)), mul_inv_cancel_right]

/-- The simultaneous reflection changes the two lifts by steps intertwined
by the product of coroots. -/
theorem step_ratio (h : SquareRatio z y t) :
    step r a (y.value a) * ratio p (t ∘ p.rootDatum.reflectionPerm a) =
      ratio p t * step r a (z.value a) := by
  let s := (positive p).erase a.val
  let f := p.rootDatum.reflectionPerm a
  have ha : a.val ∈ positive p := (mem_positive _).mpr (p.base.isPos_of_mem_support a.property)
  have hn : t (f a) = t a :=
    h.opposite _ _ (by rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self])
  have he : ∏ i ∈ s, cartanCoroot p (f i) (t (f i)) = ∏ i ∈ s, cartanCoroot p i (t i) :=
    Finset.prod_nbij' f f (reflect_mem a) (reflect_mem a)
      (fun _ _ => p.rootDatum.reflectionPerm_self _ _) (fun _ _ => p.rootDatum.reflectionPerm_self _ _)
      (fun _ _ => rfl)
  unfold step ratio
  rw [mul_assoc, conjugate_product, ← mul_assoc, ← mul_assoc, ← MonObj.mul_comp, ← MonObj.mul_comp]
  congr 2
  rw [← Finset.mul_prod_erase _ _ ha, ← Finset.mul_prod_erase (positive p)
    (fun i => cartanCoroot p i (t i)) ha, Function.comp_apply, hn, coroot_neg]
  dsimp only [Function.comp_apply]
  rw [he, ← mul_assoc, simple_ratio a h, mul_right_comm]

theorem SquareRatio.translate (h : SquareRatio z y t) (w : p.rootDatum.weylGroup)
    {z' y' : RegularCartan p}
    (hz : z'.x = z.x.comp (toralAction k p.rootDatum w))
    (hy : y'.x = y.x.comp (toralAction k p.rootDatum w)) :
    SquareRatio z' y' (t ∘ w.val.indexEquiv) where
  sq i := by
    rw [Function.comp_apply, h.sq, translated_value w hz, translated_value w hy]
  opposite i j he := by
    apply h.opposite
    rw [RootPairing.Equiv.root_indexEquiv_eq_smul, RootPairing.Equiv.root_indexEquiv_eq_smul,
      he, smul_neg]

variable {X Y : Additive (lieKernel G k)} {C D : Lie.AffinePoints G k}

private theorem word_ratio (hw : IsUnit (Nat.card p.rootDatum.weylGroup : k))
    (hc : ∀ i, IsUnit (c i : k)) (h : SquareRatio z y t)
    (hC : CellLift r z X C) (hD : CellLift r y Y D) (l : List p.base.support) :
    ∃ (z' y' : RegularCartan p) (C' D' : Lie.AffinePoints G k),
      z'.x = z.x.comp (toralAction k p.rootDatum (simpleWord p l)) ∧
      y'.x = y.x.comp (toralAction k p.rootDatum (simpleWord p l)) ∧
      CellLift r z' X C' ∧ CellLift r y' Y D' ∧
      D' * ratio p (t ∘ (simpleWord p l).val.indexEquiv) * C'⁻¹ = D * ratio p t * C⁻¹ := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨z, y, C, D, ?_, ?_, hC, hD, ?_⟩
    · apply AlgHom.ext
      intro u
      rw [show simpleWord p [] = 1 from rfl, map_one, AlgHom.comp_apply, AlgHom.one_apply]
    · apply AlgHom.ext
      intro u
      rw [show simpleWord p [] = 1 from rfl, map_one, AlgHom.comp_apply, AlgHom.one_apply]
    · rfl
  | append_singleton l a ih =>
    obtain ⟨z', y', C', D', hz, hy, hC', hD', e⟩ := ih
    obtain ⟨z'', hz', hC''⟩ := reflect r a hw hc hC'
    obtain ⟨y'', hy', hD''⟩ := reflect r a hw hc hD'
    refine ⟨z'', y'', _, _, ?_, ?_, hC'', hD'', ?_⟩
    · rw [hz', hz, word_snoc, map_mul]
      apply AlgHom.ext
      intro u
      simp only [AlgHom.comp_apply, AlgHom.mul_apply]
    · rw [hy', hy, word_snoc, map_mul]
      apply AlgHom.ext
      intro u
      simp only [AlgHom.comp_apply, AlgHom.mul_apply]
    · have hi : (simpleWord p (l ++ [a])).val.indexEquiv =
          (simpleWord p l).val.indexEquiv * p.rootDatum.reflectionPerm a := by
        rw [word_snoc]
        exact (RootPairing.Equiv.indexHom p.rootDatum).map_mul _ _
      rw [hi, ← e]
      change D' * step r a (y'.value a) *
        ratio p ((t ∘ (simpleWord p l).val.indexEquiv) ∘ p.rootDatum.reflectionPerm a) * _ = _
      rw [mul_assoc D', step_ratio r a (h.translate _ hz hy), ← mul_assoc D', mul_inv_rev,
        ← mul_assoc, mul_inv_cancel_right]

/-- The relative transporter is independent of a simultaneous Weyl change of
the two sources. The new transporters only need to be normalized lifts. -/
theorem ratio_invariant (hw : IsUnit (Nat.card p.rootDatum.weylGroup : k))
    (hc : ∀ i, IsUnit (c i : k)) (h : SquareRatio z y t)
    (hC : CellLift r z X C) (hD : CellLift r y Y D) (w : p.rootDatum.weylGroup)
    {z' y' : RegularCartan p} {C' D' : Lie.AffinePoints G k}
    (hz : z'.x = z.x.comp (toralAction k p.rootDatum w))
    (hy : y'.x = y.x.comp (toralAction k p.rootDatum w))
    (hC' : IsNormalizedKostantLift p z'.vector X C')
    (hD' : IsNormalizedKostantLift p y'.vector Y D') :
    D' * ratio p (t ∘ w.val.indexEquiv) * C'⁻¹ = D * ratio p t * C⁻¹ := by
  obtain ⟨l, rfl, _⟩ := reduced_exists p w
  obtain ⟨z'', y'', C'', D'', hz'', hy'', hC'', hD'', e⟩ := word_ratio r hw hc h hC hD l
  rw [vector_eq (hz.trans hz''.symm)] at hC'
  rw [vector_eq (hy.trans hy''.symm)] at hD'
  rw [normalized_unique hw hC' hC''.normalized, normalized_unique hw hD' hD''.normalized, e]

end Langlands.Endoscopy.Weighted.PinnedTransition
