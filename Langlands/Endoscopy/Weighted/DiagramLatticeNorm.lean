import Langlands.Endoscopy.Weighted.DiagramPrimitiveLabels
import Langlands.Endoscopy.Weighted.DiagramAmbientRegularProof
import Langlands.Endoscopy.Weighted.DiagramFolding

/-! # Orbit sums in the root and coroot lattices of a based diagram -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramAmbient
open Nonstandard DiagramRootSymmetry DiagramCentersProof DiagramAmbientRegular
  Langlands.LinearAlgebra.RootDatumEllipticDescent Function
open scoped Classical

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} (C : DiagramAmbient P H G)
  (hb : T.θ.indexEquiv '' D.simple = D.simple)

/-- Choose a lift and form its diagram orbit, deriving the period condition. -/
def orbitAt (hb : T.θ.indexEquiv '' D.simple = D.simple) (r : Roots C) : DiagramRootOrbit C where
  α := r.property.choose
  indivisible := r.property.choose_spec.1
  χ := (existsUnique_norm T r.property.choose).exists.choose
  norm := (existsUnique_norm T r.property.choose).exists.choose_spec
  period _ := C.double_period hb

include hb in
theorem orbitAt_val (r : Roots C) : diagramRestriction C (C.orbitAt hb r).α = r.val :=
  r.property.choose_spec.2

theorem multiple_iff {r : Roots C} {o : DiagramRootOrbit C} (h : diagramRestriction C o.α = r.val) :
    C.multiple r ↔ o.Multipliable := by rw [multiple,DiagramRootOrbit.Multipliable,h]

include hb in
theorem norm_eq_of_over {r : Roots C} {i : D.I} (hi : C.Over i r) {χ : D'.X}
    (hχ : IsDiagramNorm T i χ) : (C.orbitAt hb r).χ = χ := by
  rcases hi with hi|hi
  · have e := (C.orbitAt_val hb r).trans hi.symm
    apply (((C.orbitAt hb r).norm.eq_iff C hχ)).mpr
    intro y
    rw [C.period_eq hb e,e]
  · apply (C.orbitAt hb r).norm_double _ hχ
    rw [C.orbitAt_val hb]
    exact hi

variable [Fintype D.I]

/-- The root sum with values in the root lattice. -/
def rootNorm (r : Roots C) : D.datum.rootSpan ℤ := ∑ i ∈ C.lifts r, D.datum.rootSpanMem ℤ i

/-- The coroot sum with values in the coroot lattice. -/
def corootNorm (r : Roots C) : D.datum.flip.rootSpan ℤ :=
  ∑ i ∈ C.lifts r, D.datum.flip.rootSpanMem ℤ i

theorem rootNorm_val (r : Roots C) : (C.rootNorm r).val = ∑ i ∈ C.lifts r, D.datum.root i := by
  rw [rootNorm,Submodule.coe_sum]

theorem corootNorm_val (r : Roots C) : (C.corootNorm r).val = ∑ i ∈ C.lifts r, D.datum.coroot i := by
  rw [corootNorm,Submodule.coe_sum]; rfl

theorem rootNorm_fixed (r : Roots C) (x : D.Y) :
    D.datum.toLinearMap (C.rootNorm r).val (diagramTwist (D := D) T.θ x) =
      D.datum.toLinearMap (C.rootNorm r).val x := by
  rw [C.rootNorm_val,map_sum,LinearMap.sum_apply,LinearMap.sum_apply]
  symm
  refine Finset.sum_equiv T.θ.indexEquiv ?_ ?_
  · intro i
    rw [mem_lifts,mem_lifts,show diagramRestriction C (T.θ.indexEquiv i) =
      diagramRestriction C i from C.restrict_iterate i 1]
  · intro i _
    exact (T.θ.root'_coweightEquiv i x).symm

include hb

theorem rootNorm_apply {r : Roots C} {i : D.I} (h : diagramRestriction C i = r.val)
    {χ : D'.X} (hχ : IsDiagramNorm T i χ) (x : D.Y) :
    D.datum.toLinearMap (C.rootNorm r).val x = D'.datum.toLinearMap χ (T.π x) := by
  let f := D.datum.toLinearMap (C.rootNorm r).val
  have hf (n : ℕ) : f ((diagramTwist (D := D) T.θ ^ n) x) = f x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', LinearEquiv.mul_apply, show ∀ z, f (diagramTwist (D := D) T.θ z) =
        f z from C.rootNorm_fixed r,ih]
  have he : f (diagramNorm (D := D) T.θ T.n x) =
      D'.datum.toLinearMap χ (T.π (diagramNorm (D := D) T.θ T.n x)) := by
    obtain ⟨y,hy⟩ := (C.fixed _).mpr (twist_diagramNorm T.quotient x)
    rw [← hy, hχ.on_fixed C]
    unfold f
    rw [C.rootNorm_val, C.lifts_eq h, map_sum, LinearMap.sum_apply]
    calc
      _ = ∑ _ ∈ C.fibre i, diagramRestriction C i y := Finset.sum_congr rfl fun j hj =>
        DFunLike.congr_fun (C.mem_fibre.mp hj) y
      _ = _ := by rw [Finset.sum_const,C.card_fibre hb,nsmul_eq_mul]
  rw [pi_diagramNorm T.quotient, map_nsmul, diagramNorm, map_sum] at he
  simp only [hf,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at he
  exact mul_left_cancel₀ (Int.ofNat_ne_zero.mpr T.quotient.positive.ne') he

theorem corootNorm_eq {r : Roots C} {o : DiagramRootOrbit C} (h : diagramRestriction C o.α = r.val) :
    (C.corootNorm r).val = o.normCoroot := by
  rw [C.corootNorm_val, C.lifts_eq h, fibre, C.fibre_sum hb, DiagramRootOrbit.normCoroot, diagramNorm]
  refine Finset.sum_congr rfl fun n hn => ?_
  clear hn
  rw [LinearEquiv.pow_apply]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', coroot_indexEquiv, ih]
    rfl

theorem norm_pair (r : Roots C) :
    (C.corootNorm r).val = (C.orbitAt hb r).normCoroot ∧
    ∀ x, D.datum.toLinearMap (C.rootNorm r).val x =
      D'.datum.toLinearMap (C.orbitAt hb r).χ (T.π x) := by
  have h := C.orbitAt_val hb r
  exact ⟨C.corootNorm_eq hb h, C.rootNorm_apply hb h (C.orbitAt hb r).norm⟩

end Langlands.Endoscopy.Weighted.DiagramAmbient
