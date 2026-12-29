import Langlands.Endoscopy.Weighted.FacetMotionDirections
import Langlands.Endoscopy.Weighted.FacetSubsystemMotion
import Langlands.Endoscopy.Weighted.LeadingOrbitLevi
import Langlands.Endoscopy.Weighted.FacetSpecialTameProof
import Langlands.Endoscopy.Weighted.FacetPositionDescentReduction
import Langlands.Endoscopy.Weighted.FacetShiftProof

/-! # Extending paired motion from a single move -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie GeometricLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {t : Transport R k} {g : rationalPoints C.G}
  {v w x y v₁ w₁ x₁ y₁ : ToralPoint D ℚ} {N : ℕ}

/-- A direction on the apartment of the transport. -/
def Transport.FixedDirection (t : Transport R k) (x : ToralPoint D ℚ) : Prop :=
  ∀ τ χ, x (t.weight τ χ) = x χ

/-- Agreement on roots and on all fixed characters, the two kinds of
coordinates used to define motion. -/
structure Transport.SameEvaluations (t : Transport R k) (x x₁ : ToralPoint D ℚ) : Prop where
  root (a : R) : x (D.datum.root a) = x₁ (D.datum.root a)
  fixed (χ : D.X) : (∀ τ, t.weight τ χ = χ) → x χ = x₁ χ

omit [Finite k] in
theorem Transport.Position.sub_root (hv : t.Position v) (hv₁ : t.Position v₁)
    (τ : TameOperator k) (a : R) :
    (v₁ - v) (D.datum.root (t.index τ a)) = (v₁ - v) (D.datum.root a) := by
  simp only [LinearMap.sub_apply]
  linarith only [hv τ a, hv₁ τ a]

/-- Averaging a displacement between positions does not alter the evaluations
needed for either Lie bounds or height. -/
theorem Chart.Realizes.average_sub (ht : C.Realizes t) (hv : t.Position v)
    (hv₁ : t.Position v₁) :
    ∃ x, t.FixedDirection x ∧ t.SameEvaluations x (v₁ - v) ∧
      ∀ {N}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
        TamePoint (ringChar k) (v₁ - v) → TamePoint (ringChar k) x := by
  classical
  obtain ⟨H, hH, hfin⟩ := weightImageStatement ht
  let _ := Fintype.ofFinite H
  let x : ToralPoint D ℚ := (Fintype.card H : ℚ)⁻¹ •
    ∑ g : H, (v₁ - v).comp g.val.toLinearMap
  have hx (χ : D.X) : x χ = (Fintype.card H : ℚ)⁻¹ * ∑ g : H, (v₁ - v) (g.val χ) := by
    simp [x, LinearMap.sum_apply]
  have agree (χ : D.X) (hχ : ∀ τ, (v₁ - v) (t.weight τ χ) = (v₁ - v) χ) :
      x χ = (v₁ - v) χ := by
    have he (g : H) : (v₁ - v) (g.val χ) = (v₁ - v) χ := by
      obtain ⟨τ, hτ⟩ : g.val ∈ Set.range t.weight := hH ▸ g.property
      rw [← hτ, hχ τ]
    have hn : (Fintype.card H : ℚ) ≠ 0 := by positivity
    rw [hx]
    simp_rw [he]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hn]
  refine ⟨x, ?_, ⟨fun a => agree _ ?_, fun χ hχ => agree χ (fun τ => by rw [hχ τ])⟩, ?_⟩
  · intro τ χ
    let g : H := ⟨t.weight τ, show t.weight τ ∈ (H : Set _) by rw [hH]; exact ⟨τ, rfl⟩⟩
    rw [hx, hx]
    congr 1
    exact Equiv.sum_comp (Equiv.mulRight g) (fun a : H => (v₁ - v) (a.val χ))
  · intro τ
    rw [t.root, hv.sub_root hv₁]
  · intro N hp hr hv' χ
    have hcard : ¬ ringChar k ∣ Fintype.card H := by
      rw [← Nat.card_eq_fintype_card]
      exact not_dvd_card_of_lattice hp.1 ((Nat.add_le_add_right hr 2).trans hp.2.1)
        H.subtype Subtype.val_injective
    rw [hx]
    apply primeDen_mul hp.1 (primeDen_inv_nat hcard)
    exact primeDen_sum hp.1 _ _ (fun g _ => hv' _)

namespace Chart

theorem directionProjection_congr (C : Chart R P) (h : t.SameEvaluations x x₁)
    (q : ℚ) (X : Additive (lieKernel C.G (SeparableClosure F))) :
    C.directionProjection x q X = C.directionProjection x₁ q X := by
  simp only [directionProjection, weightSlice, h.root]

theorem MovesDirection.congr (hm : C.MovesDirection g x y) (ht : C.Realizes t)
    (hx : t.SameEvaluations x x₁) (hy : t.SameEvaluations y y₁) :
    C.MovesDirection g x₁ y₁ where
  height χ := by
    have hχ := fun τ => ht.weight_character τ χ
    rw [← hy.fixed _ hχ, ← hx.fixed _ hχ, hm.height]
  project q X := by
    rw [← C.directionProjection_congr hx, ← C.directionProjection_congr hy, hm.project]

/-- Uniqueness of an invariant image direction, given a second move. -/
theorem Carries.target_direction (hg : C.Carries v w g) (hg₁ : C.Carries v₁ w₁ g)
    (ht : C.Realizes t) (hw : t.Position w) (hw₁ : t.Position w₁)
    (hm : C.MovesDirection g x y) (hy : t.FixedDirection y)
    (hx : t.SameEvaluations x (v₁ - v)) : t.SameEvaluations y (w₁ - w) := by
  obtain ⟨z, hz, hz', -⟩ := ht.average_sub hw hw₁
  suffices y - z = 0 by rwa [sub_eq_zero.mp this]
  have he := hg.translate hm
  have hi : ∀ d X, C.splitBound (v + x) d X ↔ C.splitBound v₁ d X := by
    apply C.splitBound_eq_iff.mpr
    intro a
    rw [LinearMap.add_apply, hx.root, LinearMap.sub_apply, add_sub_cancel]
  have ho : ∀ d X, C.splitBound (w + y) d X ↔ C.splitBound w₁ d X :=
    fun d X => (he.symm.bounds d X).symm.trans ((hi d _).trans (hg₁.symm.bounds d X))
  apply SubsystemMotion.eq_zero_of_invariant C ht
  · intro a
    have h := C.splitBound_eq_iff.mp ho a
    rw [LinearMap.add_apply] at h
    rw [LinearMap.sub_apply, hz'.root, LinearMap.sub_apply]
    linarith only [h]
  · intro τ χ
    rw [LinearMap.sub_apply, LinearMap.sub_apply, hy τ χ, hz τ χ]
  · intro χ
    have hχ := fun τ => ht.weight_character τ χ
    have h := (he.height χ).symm.trans (hg₁.height χ)
    have h' := Rat.cast_injective (α := ℝ) h
    rw [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.add_apply,
      hx.fixed _ hχ, LinearMap.sub_apply, LinearMap.sub_apply] at h'
    rw [LinearMap.sub_apply, hz'.fixed _ hχ, LinearMap.sub_apply]
    linarith only [h']

open SpecialTame in
/-- Subtracting the invariant average leaves tame root values. -/
theorem Realizes.exists_tame_translate (ht : C.Realizes t)
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hv : t.Position v) :
    ∃ x, t.FixedDirection x ∧ ∀ a : R, ¬ ringChar k ∣ ((v + x) (D.datum.root a)).den := by
  classical
  obtain ⟨f⟩ := coordinatesStatement ht
  obtain ⟨e, -, hpe, hshift, -, -⟩ := denominatorStatement ht f
  have htame : ∀ τ a, Tame (ringChar k) (t.shift τ a) := fun τ a => by
    obtain ⟨n, hn⟩ := hshift τ a
    exact ⟨e, hpe, n, hn⟩
  obtain ⟨H, hH, hfin⟩ := weightImageStatement ht
  let _ : Fintype H := Fintype.ofFinite H
  have hcard : ¬ ringChar k ∣ Fintype.card H := by
    rw [← Nat.card_eq_fintype_card]
    exact not_dvd_card_of_lattice hp.1 ((Nat.add_le_add_right hr 2).trans hp.2.1)
      H.subtype Subtype.val_injective
  obtain ⟨u, hu, hu'⟩ := exists_average hp.1 t hv H hH htame
  refine ⟨-((Fintype.card H : ℚ)⁻¹ • u), ?_, fun a => ?_⟩
  · intro τ χ
    simp only [LinearMap.neg_apply, LinearMap.smul_apply, hu]
  · apply Tame.not_dvd_den
    apply Tame.of_natCast_mul hp.1 hcard
    have hn : (Fintype.card H : ℚ) ≠ 0 := by positivity
    rw [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul,
      ← sub_eq_add_neg, mul_sub, mul_inv_cancel_left₀ hn]
    exact hu' a

open PositionDescent in
/-- Motion by a rational point preserves tameness of all root values. -/
theorem Carries.tame_roots (hg : C.Carries v w g) (ht : C.Realizes t)
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hv : ∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) :
    ∀ a : R, ¬ ringChar k ∣ (w (D.datum.root a)).den := by
  obtain ⟨z, hz, he⟩ := exists_tamePoint_of_tame_roots hp hr hv
  intro a
  refine tame_of_fixed_bound ht hz
    (Z := adjoint C.G (SeparableClosure F) (Lie.affineMap C.G (Algebra.ofId F (SeparableClosure F))
      (AffineWeil.sectionsCoeffEquiv F C.G g⁻¹)) (C.root a)) ?_ fun d => ?_
  · intro σ hσ
    have hσ' : ∀ x : B.tameField, σ x.val = x.val :=
      fun x => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ x.val x.property
    rw [smul_adjoint, ht.tame σ hσ' a, smul_rational]
  · rw [C.splitBound_eq_iff.mpr he, hg.symm.bounds, C.splitBound_root_iff]

/-- If the action on directions is defined, any move between positions
can be translated to one with tame root values at both ends. -/
theorem Carries.exists_tame_move (hg : C.Carries v w g) (ht : C.Realizes t)
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hv : t.Position v) (hw : t.Position w)
    (hm : ∀ x, t.FixedDirection x → ∃ y, t.FixedDirection y ∧ C.MovesDirection g x y) :
    ∃ v' w', t.Position v' ∧ t.Position w' ∧ C.Carries v' w' g ∧
      (∀ a : R, ¬ ringChar k ∣ (v' (D.datum.root a)).den) ∧
      (∀ a : R, ¬ ringChar k ∣ (w' (D.datum.root a)).den) := by
  obtain ⟨x, hx, hxt⟩ := ht.exists_tame_translate hp hr hv
  obtain ⟨y, hy, he⟩ := hm x hx
  have hg' := hg.translate he
  exact ⟨v + x, w + y, SubsystemMotion.position_add hv hx,
    SubsystemMotion.position_add hw hy, hg', hxt, hg'.tame_roots ht hp hr hxt⟩

/-- A move with tame root values has representatives tame on all characters,
with displacement fixed on all characters. The common central offset is free. -/
theorem Carries.tame_representatives (hg : C.Carries v w g) (ht : C.Realizes t)
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hT : FacetTameRepresentativeStatement.{i,x,y,r,u}) (hv : t.Position v) (hw : t.Position w)
    (hvr : ∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den)
    (hwr : ∀ a : R, ¬ ringChar k ∣ (w (D.datum.root a)).den) :
    ∃ v' w', t.Position v' ∧ t.Position w' ∧ C.Carries v' w' g ∧
      TamePoint (ringChar k) v' ∧ TamePoint (ringChar k) w' ∧ t.FixedDirection (w' - v') := by
  obtain ⟨v', hv', hv'r⟩ := exists_tamePoint_of_tame_roots hp hr hvr
  have hd (a : R) : ¬ ringChar k ∣ ((w - v) (D.datum.root a)).den := by
    rw [LinearMap.sub_apply]
    exact primeDen_sub hp.1 (hwr a) (hvr a)
  have hc (χ : rationalCharacters C.G) :
      ¬ ringChar k ∣ ((w - v) (LeviHeight.restrict C.p C.L χ)).den := by
    obtain ⟨n, hn⟩ : ∃ n : ℤ, valuationHeight C.G g χ = (n : ℝ) :=
      ⟨_, by simp [valuationHeight]; exact (Int.cast_neg _).symm⟩
    rw [hg.height] at hn
    have h : (w - v) (LeviHeight.restrict C.p C.L χ) = (n : ℚ) := by exact_mod_cast hn
    rw [h, Rat.den_intCast]
    exact hp.1.not_dvd_one
  obtain ⟨u, hu, hur, huc⟩ := hT hp hr C (w - v) hd hc
  have hw'r (a : R) : (v' + u) (D.datum.root a) = w (D.datum.root a) := by
    rw [LinearMap.add_apply, hv'r, hur, LinearMap.sub_apply, add_sub_cancel]
  have hvp : t.Position v' := fun τ a => by rw [hv'r, hv'r, hv τ a]
  have hwp : t.Position (v' + u) := fun τ a => by rw [hw'r, hw'r, hw τ a]
  obtain ⟨x, hx, he, hxt⟩ := ht.average_sub hvp hwp
  rw [add_sub_cancel_left] at he hxt
  have hxt' := hxt hp hr hu
  have hroot (a : R) : (v' + x) (D.datum.root a) = w (D.datum.root a) := by
    rw [← hw'r a, LinearMap.add_apply, LinearMap.add_apply, he.root]
  refine ⟨v', v' + x, hvp, SubsystemMotion.position_add hvp hx, ⟨?_, ?_⟩, hv', ?_, ?_⟩
  · intro χ
    rw [hg.height, add_sub_cancel_left, he.fixed _ (fun τ => ht.weight_character τ χ), huc]
  · intro d X
    rw [C.splitBound_eq_iff.mpr hroot, C.splitBound_eq_iff.mpr hv'r, hg.bounds]
  · intro χ
    rw [LinearMap.add_apply]
    exact primeDen_add hp.1 (hv' χ) (hxt' χ)
  · rwa [add_sub_cancel_left]

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F']
  {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
  {E : Chart R P'} {g' : rationalPoints E.G} {f : C.Coordinates} {b : E.Coordinates}

/-- The two actions carry each fixed rational direction to a common fixed
rational direction. -/
def MatchingDirections (C : Chart R P) (E : Chart R P') (t : Transport R k)
    (g : rationalPoints C.G) (g' : rationalPoints E.G) : Prop :=
  ∀ x, t.FixedDirection x → ∃ y, t.FixedDirection y ∧
    C.MovesDirection g x y ∧ E.MovesDirection g' x y

theorem Coordinates.MatchesMotion.extend (h : f.MatchesMotion b v w g g')
    (ht : C.Realizes t) (ht' : E.Realizes t)
    (hv : t.Position v) (hw : t.Position w)
    (hg : C.Carries v w g) (hg' : E.Carries v w g') (hm : C.MatchingDirections E t g g')
    (hv₁ : t.Position v₁) (hw₁ : t.Position w₁) (hg₁ : C.Carries v₁ w₁ g) :
    E.Carries v₁ w₁ g' ∧ f.MatchesMotion b v₁ w₁ g g' := by
  obtain ⟨x, hx, hx', -⟩ := ht.average_sub hv hv₁
  obtain ⟨y, hy, he, he'⟩ := hm x hx
  have hy' := hg.target_direction hg₁ ht hw hw₁ he hy hx'
  have h₁ := he.congr ht hx' hy'
  have h₂ := he'.congr ht' hx' hy'
  exact ⟨by simpa only [add_sub_cancel] using hg'.translate h₂,
    by simpa only [add_sub_cancel] using h.translate ht ht' hg hg' (hv.sub_root hv₁) h₁ h₂⟩

end Chart
end Langlands.Endoscopy.Weighted.Facet
