import Langlands.Endoscopy.Real.ProductRealRotationTraceSimple

/-! # Isotropic subspaces and simple twisted rotations -/
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan
open EllipticPlanes EllipticCohomology EvenOrthogonal
open private Frame.RotationModel.mirror_ordinary from Langlands.Endoscopy.Real.ProductRealRotationTraceSimple
open private eq_or_inv_of_traceCoord from Langlands.Endoscopy.Real.ProductRealRotationTraceSquares

variable {m : ℕ} {d : ℝˣ} {s : PairSigns m} {e : Chart d s} {u : CompactElliptic m}
local notation "V" => Space m ℝ

/-- Every totally isotropic real subspace stabilized by this isometry is zero. -/
def HasNoInvariantIsotropicSubspace (x : full m d) : Prop :=
  ∀ W : Submodule ℝ (Space m ℝ), (form m d).IsTotallyIsotropic W →
    W.map x.val.toLinearMap = W → W = ⊥

private def planeTrace (u : CompactElliptic m) (i : Fin m) : ℝ := 2 * (u (some i) : ℂ).re

private theorem planeTrace_coe (u : CompactElliptic m) (i : Fin m) :
    (planeTrace u i : ℂ) = traceCoord (includeCircle m u (some i)) := by
  change ((2 * (u (some i) : ℂ).re : ℝ) : ℂ) =
    (u (some i) : ℂ) + (((u (some i))⁻¹ : Circle) : ℂ)
  rw [Circle.coe_inv_eq_conj,Complex.add_conj]

private theorem planeTrace_injective (hu : u ∈ simpleCoordinates m) :
    Function.Injective (planeTrace u) := by
  intro i j hij
  change Function.Injective (eigenvalues (includeCircle m u)) at hu
  have h := congrArg Complex.ofReal hij
  rw [planeTrace_coe,planeTrace_coe] at h
  rcases eq_or_inv_of_traceCoord h with h|h
  · have he : Sum.inl (some i) = (Sum.inl (some j) : EvenOrthogonal.Index m) := hu (congrArg Units.val h)
    exact Option.some.inj (Sum.inl.inj he)
  · have he : Sum.inl (some i) = (Sum.inr (some j) : EvenOrthogonal.Index m) := hu (congrArg Units.val h)
    cases he

private theorem definite {a : ℂ} (b : ℤˣ) (h : 2 * ((b : ℤ) : ℝ) * (a * star a).re = 0) :
    a = 0 := by
  have hb : ((b : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr b.ne_zero
  rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (by positivity)))

private theorem vanish_ordinary (hu : u ∈ simpleCoordinates m) (W : Submodule ℝ V)
    (hW : (form m d).IsTotallyIsotropic W) (z : V) (hz : z ∈ W) (h₀ : e.coord z none = 0)
    (hp : ∀ n : ℕ, ∃ w ∈ W, ∀ i : Fin m,
      e.coord w (some i) = ((planeTrace u i ^ n : ℝ) : ℂ) * e.coord z (some i)) :
    ∀ i : Fin m, e.coord z (some i) = 0 := by
  let b (i : Fin m) := 2 * ((s (some i) : ℤ) : ℝ) *
    (e.coord z (some i) * star (e.coord z (some i))).re
  have hb : b = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (planeTrace_injective hu) ?_
    intro n
    obtain ⟨w,hw,he⟩ := hp n.val
    have h := (e.isometry w z).trans (hW w hw z hz)
    rw [signed,Fintype.sum_option,h₀,star_zero,mul_zero,Complex.zero_re,mul_zero,zero_add] at h
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro i _
    rw [he,mul_assoc (↑(planeTrace u i ^ n.val) : ℂ),Complex.re_ofReal_mul]
    unfold b
    ring
  exact fun i => definite _ (congrFun hb i)

private theorem sum_coord (E : ComplexChart e) (u : CompactElliptic m) (w : V) (i : Fin m) :
    e.coord ((e.rotate u * E.realMirror).val w + ((e.rotate u * E.realMirror)⁻¹).val w) (some i) =
      (planeTrace u i : ℂ) * e.coord w (some i) := by
  rw [mul_inv_rev,show E.realMirror⁻¹ = E.realMirror from inv_eq_of_mul_eq_one_right E.realMirror_sq,
    ← map_inv,E.realMirror_rotate,map_add,Pi.add_apply]
  change e.coord ((e.rotate u).val (E.realMirror.val w)) (some i) +
    e.coord ((e.rotate (compactReflection m u⁻¹)).val (E.realMirror.val w)) (some i) = _
  rw [e.rotate_apply,e.rotate_apply,Frame.RotationModel.mirror_ordinary E,← add_mul,planeTrace_coe]
  rfl

private theorem difference_coord (E : ComplexChart e) (u : CompactElliptic m) (w : V) (i : Half m) :
    e.coord ((e.rotate u * E.realMirror).val w - ((e.rotate u * E.realMirror)⁻¹).val w) i =
      ((u i : ℂ) - (compactReflection m u⁻¹ i : ℂ)) * e.coord (E.realMirror.val w) i := by
  rw [mul_inv_rev,show E.realMirror⁻¹ = E.realMirror from inv_eq_of_mul_eq_one_right E.realMirror_sq,
    ← map_inv,E.realMirror_rotate,map_sub,Pi.sub_apply]
  change e.coord ((e.rotate u).val (E.realMirror.val w)) i -
    e.coord ((e.rotate (compactReflection m u⁻¹)).val (E.realMirror.val w)) i = _
  rw [e.rotate_apply,e.rotate_apply,sub_mul]

theorem hasNoInvariantIsotropicSubspace_twisted (E : ComplexChart e)
    (hu : u ∈ simpleCoordinates m) : HasNoInvariantIsotropicSubspace (e.rotate u * E.realMirror) := by
  let x := e.rotate u * E.realMirror
  intro W hW hx
  have hf (w : V) (hw : w ∈ W) : x.val w ∈ W := hx ▸ (show x.val w ∈ W.map x.val.toLinearMap from
    ⟨w,hw,rfl⟩)
  have hi (w : V) (hw : w ∈ W) : (x⁻¹).val w ∈ W := by
    have hm : w ∈ W.map x.val.toLinearMap := hx.symm ▸ hw
    obtain ⟨v,hv,rfl⟩ := hm
    exact (x.val.symm_apply_apply v).symm ▸ hv
  apply eq_bot_iff.mpr
  intro w hw
  let z := x.val w - (x⁻¹).val w
  have hz : z ∈ W := W.sub_mem (hf w hw) (hi w hw)
  have h₀ : e.coord z none = 0 := by
    unfold z x
    rw [difference_coord,show compactReflection m u⁻¹ none = u none from inv_inv _,sub_self,zero_mul]
  have h := vanish_ordinary hu W hW z hz h₀ (by
    intro n
    induction n with
    | zero => exact ⟨z,hz,fun i => by simp⟩
    | succ n ih =>
      obtain ⟨v,hv,he⟩ := ih
      refine ⟨_,W.add_mem (hf v hv) (hi v hv),fun i => ?_⟩
      unfold x
      rw [sum_coord,he,pow_succ',Complex.ofReal_mul,mul_assoc])
  have hw' (i : Fin m) : e.coord w (some i) = 0 := by
    have he := h i
    unfold z x at he
    rw [difference_coord,Frame.RotationModel.mirror_ordinary E] at he
    refine (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr ?_)
    intro hh
    change Function.Injective (eigenvalues (includeCircle m u)) at hu
    have hh' : Sum.inl (some i) = (Sum.inr (some i) : EvenOrthogonal.Index m) := hu hh
    cases hh'
  have hd := (e.isometry w w).trans (hW w hw w hw)
  simp only [signed,Fintype.sum_option,hw',zero_mul,Complex.zero_re,mul_zero,Finset.sum_const_zero,
    add_zero] at hd
  change w = 0
  apply e.coord.injective
  rw [map_zero]
  funext i
  cases i with
  | none => exact definite _ hd
  | some i => exact hw' i

theorem hasNoInvariantIsotropicSubspace_of_regularChartSet {x : full m d}
    (hx : x ∈ regularChartSet d s) : HasNoInvariantIsotropicSubspace x := by
  obtain ⟨e,E,u,he,hu⟩ := hx
  rw [(E.realizes_iff_realMirror _ _).mp he]
  exact hasNoInvariantIsotropicSubspace_twisted E hu

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
