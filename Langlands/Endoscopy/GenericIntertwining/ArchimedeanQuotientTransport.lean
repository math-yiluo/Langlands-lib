import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFieldQuotient
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLifts

/-! # Conjugation of the radical quotient along a square of Weyl representatives -/

noncomputable section
set_option autoImplicit false

open Langlands.LinearLieGroup Langlands.RealReductive Module MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q P' Q' S : ParabolicPair R} {w : WeylLift P Q} {w' : WeylLift P' Q'}

namespace Carries

variable (h : w.Carries)
include h

theorem empty_inverse : w.inverseLift.inversions = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro β hβ
  have hu := w.subsingleton_domain h
  apply hβ.1.1.2
  apply eq_bot_iff.mpr
  intro X hx
  let Y : w.reverseSpace := ⟨X,w.rootSpace_le_reverse hβ hx⟩
  have hy : Y = 0 := w.expDomain.injective (hu.elim _ _)
  exact congrArg Subtype.val hy

theorem push_positive {α : Dual ℝ P.splitPart} (hα : α ∈ P.positiveRoots) :
    w.split.dualMap α ∈ Q.positiveRoots := by
  have hr : Q.IsRoot (w.split.dualMap α) := w.inverseLift.isRoot_split hα.1
  refine ⟨hr, (Q.isRoot_apply_regularElement_ne_zero hr).lt_or_gt.resolve_left fun hn => ?_⟩
  have hm : -(w.split.dualMap α) ∈ w.inverseLift.inversions := by
    refine ⟨⟨Q.isRoot_neg hr, neg_pos.mpr hn⟩, ?_⟩
    change -α (w.split (w.split.symm P.regularElement)) < 0
    rw [LinearEquiv.apply_symm_apply]
    exact neg_neg_of_pos hα.2
  rw [h.empty_inverse] at hm
  exact hm

theorem empty : w.inversions = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  exact fun _ hi => (h.push_positive hi.1).2.not_gt hi.2

theorem push_radical (n : SmoothModel.radical P) :
    w.rep * (n : G) * w.rep⁻¹ ∈ SmoothModel.radical Q := by
  have he := w.inverseLift.class_eq_one w.inverseLift.hasOppositeRepresentatives h.empty_inverse
    (Quotient.mk _ n)
  have hm := (w.inverseLift.class_eq_iff _ _).mp he.symm
  simpa only [inverseLift, OneMemClass.coe_one, inv_one, mul_one, inv_inv] using hm

theorem inverse : w.inverseLift.Carries := w.carries_inverseLift h h.push_radical

theorem push_nil : P.nilradical ≤ Q.nilradical.comap (R.ad w.rep) := by
  refine iSup₂_le fun α hα => ?_
  exact (w.ad_rootSpace_le α).trans
    (Submodule.comap_mono (Q.rootSpace_le_nilradical (h.push_positive hα)))

theorem push_opposite : P.oppositeNilradical ≤ Q.oppositeNilradical.comap (R.ad w.rep) := by
  refine iSup₂_le fun α hα => ?_
  have hm := h.push_positive (α := -α) ⟨P.isRoot_neg hα.1,neg_pos.mpr hα.2⟩
  have hn : w.split.dualMap α ∈ Q.negativeRoots := by
    refine ⟨w.inverseLift.isRoot_split hα.1, ?_⟩
    exact neg_pos.mp (show 0 < -(w.split.dualMap α) Q.regularElement from hm.2)
  exact (w.ad_rootSpace_le α).trans (Submodule.comap_mono (le_biSup Q.rootSpace hn))

end Carries

/-- The vertical lifts carry both parabolics and the square commutes on representatives. -/
structure TransportSquare (w : WeylLift P Q) (w' : WeylLift P' Q') where
  left : WeylLift P P'
  right : WeylLift Q Q'
  source : left.Carries
  target : right.Carries
  comm : w'.rep * left.rep = right.rep * w.rep

namespace TransportSquare

variable (t : TransportSquare w w')

/-- Transport a lift by independent changes of the two parabolics. -/
def move (w : WeylLift P Q) (l : WeylLift P P') (k : WeylLift Q Q') : WeylLift P' Q' :=
  (l.ratio w).inverseLift.ratio k

theorem move_rep (w : WeylLift P Q) (l : WeylLift P P') (k : WeylLift Q Q') :
    (move w l k).rep = k.rep * w.rep * l.rep⁻¹ := by
  simp only [move, ratio, inverseLift, inv_inv, mul_assoc]

def ofCarries (w : WeylLift P Q) {l : WeylLift P P'} {k : WeylLift Q Q'}
    (hl : l.Carries) (hk : k.Carries) : TransportSquare w (move w l k) where
  left := l
  right := k
  source := hl
  target := hk
  comm := by rw [move_rep, inv_mul_cancel_right]

/-- This also applies to compact representatives outside the identity component. -/
def ofCompact (w : WeylLift P Q) (k : R.maximalCompact) :
    TransportSquare w (move w (compact P k) (compact Q k)) :=
  ofCarries w (carries_compact P k) (carries_compact Q k)

def symm : TransportSquare w' w where
  left := t.left.inverseLift
  right := t.right.inverseLift
  source := t.source.inverse
  target := t.target.inverse
  comm := by
    change w.rep * t.left.rep⁻¹ = t.right.rep⁻¹ * w'.rep
    rw [eq_mul_inv_iff_mul_eq.mpr t.comm]
    group

theorem ad_reverse : w.reverseSpace ≤ w'.reverseSpace.comap (R.ad t.right.rep) := by
  rintro X ⟨hx,hy⟩
  refine ⟨t.target.push_nil hx, ?_⟩
  change R.ad w'.rep⁻¹ (R.ad t.right.rep X) ∈ P'.oppositeNilradical
  have he : w'.rep⁻¹ * t.right.rep = t.left.rep * w.rep⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq.mpr t.comm]
    group
  rw [← R.ad_mul, he, R.ad_mul]
  exact t.source.push_opposite hy

/-- Linear restriction of conjugation on the target algebra. -/
def linear : w.reverseSpace ≃L[ℝ] w'.reverseSpace :=
  let f := (R.ad t.right.rep).restrict t.ad_reverse
  let g := (R.ad t.right.rep⁻¹).restrict t.symm.ad_reverse
  LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofLinearMap f g (by
    ext X
    change R.ad t.right.rep (R.ad t.right.rep⁻¹ (X : 𝔸)) = (X : 𝔸)
    rw [← R.ad_mul, mul_inv_cancel, R.ad_one]) (by
    ext X
    change R.ad t.right.rep⁻¹ (R.ad t.right.rep (X : 𝔸)) = (X : 𝔸)
    rw [← R.ad_mul, inv_mul_cancel, R.ad_one]))

theorem coe_linear (X : w.reverseSpace) : (t.linear X : 𝔸) = R.ad t.right.rep X := rfl

def radicalConj (n : radical Q) : radical Q' := ⟨_,t.target.push_radical n⟩

theorem class_congr {m n : radical Q} (he : (Quotient.mk _ m : w.domain) = Quotient.mk _ n) :
    (Quotient.mk _ (t.radicalConj m) : w'.domain) = Quotient.mk _ (t.radicalConj n) := by
  apply (w'.class_eq_iff _ _).mpr
  have hh := t.source.push_radical ⟨_,(w.class_eq_iff _ _).mp he⟩
  convert hh using 1
  change w'.rep⁻¹ * (t.right.rep * (n : G) * t.right.rep⁻¹ *
    (t.right.rep * (m : G) * t.right.rep⁻¹)⁻¹) * w'.rep = t.left.rep *
    (w.rep⁻¹ * ((n : G) * (m : G)⁻¹) * w.rep) * t.left.rep⁻¹
  rw [eq_mul_inv_iff_mul_eq.mpr t.comm]
  group

/-- In exponential coordinates the conjugation homeomorphism is linear. -/
def domain : w.domain ≃ₜ w'.domain :=
  w.expDomain.symm.trans (t.linear.toHomeomorph.trans w'.expDomain)

theorem domain_exp (X : w.reverseSpace) : t.domain (w.expDomain X) = w'.expDomain (t.linear X) := by
  change w'.expDomain (t.linear (w.expDomain.symm (w.expDomain X))) = _
  rw [Homeomorph.symm_apply_apply]

theorem domain_mk (n : radical Q) :
    t.domain (Quotient.mk _ n) = Quotient.mk _ (t.radicalConj n) := by
  obtain ⟨X,hx⟩ := w.expDomain.surjective (Quotient.mk _ n)
  refine (congrArg t.domain hx.symm).trans ((t.domain_exp X).trans ?_)
  refine Eq.trans ?_ (t.class_congr (m := (w.reverseExpHomeomorph X).val) hx)
  apply congrArg (Quotient.mk _ : radical Q' → w'.domain)
  apply Subtype.ext
  apply R.isEmbedding.injective
  change R.toUnits ((w'.reverseExpHomeomorph (t.linear X)).val : G) = R.toUnits
    (t.right.rep * ((w.reverseExpHomeomorph X).val : G) * t.right.rep⁻¹)
  rw [w'.toUnits_reverseExpHomeomorph, t.coe_linear, R.ad_apply, expUnit_conj, map_mul, map_mul,
    map_inv, w.toUnits_reverseExpHomeomorph]

variable [MeasurableSpace w.domain] [BorelSpace w.domain]
  [MeasurableSpace w'.domain] [BorelSpace w'.domain]

/-- Moving the target frame together with the parabolic preserves the specified measure. -/
theorem measurePreserving (B : RootBases S) (r : ℝ≥0) (b : WeylLift S Q) (c : WeylLift S Q')
    (hc : c.rep = t.right.rep * b.rep) :
    MeasurePreserving t.domain (B.rootVolume r b w) (B.rootVolume r c w') := by
  let : MeasurableSpace w.reverseSpace := borel _
  let : BorelSpace w.reverseSpace := ⟨rfl⟩
  let : MeasurableSpace w'.reverseSpace := borel _
  let : BorelSpace w'.reverseSpace := ⟨rfl⟩
  have hm := t.domain.measurable
  have hl := t.linear.continuous.measurable
  have he : t.domain ∘ w.expDomain = w'.expDomain ∘ t.linear := funext t.domain_exp
  have hv : ((B.inversionBasis b w).map t.linear.toLinearEquiv).addHaar =
      (B.inversionBasis c w').addHaar := by
    apply RootBases.addHaar_eq_of_subset
    intro i
    obtain ⟨j,hj⟩ := (B.mem_inversionBasis b w _).mp (Set.mem_range_self i)
    rw [Basis.map_apply, B.mem_inversionBasis]
    refine ⟨j, ?_⟩
    rw [hc, R.ad_mul, hj]
    rfl
  refine ⟨hm, ?_⟩
  rw [RootBases.rootVolume, RootBases.rootVolume, Measure.map_map hm w.expDomain.measurable,
    he, ← Measure.map_map w'.expDomain.measurable hl, Measure.map_smul _ hl.aemeasurable,
    Basis.map_addHaar, hv, t.linear.toLinearEquiv.finrank_eq]

theorem measurePreserving_ratio (B : RootBases S) (r : ℝ≥0) (b : WeylLift S Q) :
    MeasurePreserving t.domain (B.rootVolume r b w)
      (B.rootVolume r (b.inverseLift.ratio t.right) w') :=
  t.measurePreserving B r b _ (by simp only [ratio, inverseLift, inv_inv])

end TransportSquare
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
