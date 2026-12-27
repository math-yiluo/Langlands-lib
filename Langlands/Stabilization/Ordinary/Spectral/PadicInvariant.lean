import Langlands.Stabilization.Ordinary.Spectral.PadicTraceGeometry
import Langlands.Stabilization.Local.WeightedCharacters.GeometricStabilizationProof

/-! From shifted height coefficients to the invariant comparison on a p-adic Levi interval. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 220000

open MeasureTheory Finset Filter Langlands.TraceFormula.Ordinary.WeightedFourier
open Langlands.Stabilization.Local.Weighted Langlands.Stabilization.Local.WeightedCharacters
open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral

universe u v w r i b e z j d

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]

/-- A single shifted height coefficient in compact descent. -/
structure PadicHeightPiece where
  H : LocalComparison.{u,v,w,0,r,i} (WeilAt F)
  geometry : PadicTraceGeometry.{u,v,w,r,i,b,e,z,j,d} F H
  M : Type
  [group : Group M]
  E : Type
  [add : AddCommGroup E]
  [top : TopologicalSpace E]
  [meas : MeasurableSpace E]
  [moduleE : Module ℝ E]
  ht : M →* Multiplicative E
  Z : Subgroup M
  X : Heights ht
  [axis : MeasurableSpace (Axis ht Z)]
  dξ : Measure (Axis ht Z)
  μ : Measure E
  ball : Set E
  I : Type
  [finite : Fintype I]
  chamber : I → Set E
  ε : I → E →ₗ[ℝ] ℝ
  line : I → Axis ht Z → TraceLine H
  s : I → Axis ht Z → ℂ
  regular : ∀ c, ∀ᵐ ξ ∂dξ, (line c ξ).Regular (s c ξ)
  integrable : ∀ c a, Integrable (fun ξ =>
    PadicTraceGeometry.summand (line c ξ) (s c ξ) a * phase ht Z X ξ) dξ

attribute [instance] PadicHeightPiece.group PadicHeightPiece.add PadicHeightPiece.top
  PadicHeightPiece.meas PadicHeightPiece.moduleE PadicHeightPiece.axis PadicHeightPiece.finite

namespace PadicHeightPiece
variable {F} (P : PadicHeightPiece F)

def original : ℂ := shifted P.ht P.Z P.dξ P.μ P.ball P.chamber P.ε P.X
  (fun c ξ => (P.line c ξ).ordinary (P.s c ξ))

def stable (a : ↥P.H.P.upper) : ℂ := shifted P.ht P.Z P.dξ P.μ P.ball P.chamber P.ε P.X
  (fun c ξ => PadicTraceGeometry.summand (P.line c ξ) (P.s c ξ) a)

theorem expansion (h : P.geometry.Regular) :
    P.original = ∑ a, (P.H.P.G a).weight P.H.P.M * P.stable a :=
  P.geometry.shifted_eq P.ht P.Z P.dξ P.μ P.ball P.chamber P.ε h P.X
    P.line P.s P.regular P.integrable

variable {H : LocalComparison.{u,v,w,0,r,i} (WeilAt F)}
    (parent : ↥P.H.P.upper → ↥H.P.upper)

/-- The height coefficient contributing to one ambient translate,
before the ambient elliptic weight. -/
def fibre (a : ↥H.P.upper) : ℂ :=
  ∑ t ∈ univ.filter (fun s => parent s = a),
    H.P.M.weight P.H.P.M * (P.H.P.G t).weight (H.P.G a) * P.stable t

theorem regroup (h : P.geometry.Regular) :
    (∑ a, (H.P.G a).weight H.P.M * P.fibre (H := H) parent a) = P.original := by
  rw [P.expansion h, ← sum_fiberwise univ parent]
  refine sum_congr rfl fun a _ => ?_
  rw [fibre, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Elliptic.weight_factor (P.H.P.G t) (H.P.G a) P.H.P.M,
    Elliptic.weight_factor (H.P.G a) H.P.M P.H.P.M]
  ring

end PadicHeightPiece

/-- The ambient test, ordinary recursion and stable compact expansions. -/
structure PadicInvariant where
  H : LocalComparison.{u,v,w,0,r,i} (WeilAt F)
  geometry : PadicTraceGeometry.{u,v,w,r,i,b,e,z,j,d} F H
  J : ∀ g, (H.B g).Test →ₗ[ℂ] ℂ
  recursion : H.D.ordinary.Recursion J (H.D.invariant J)
  expands : ∀ s, H.C.Expands H.f s
  stable : ∀ l t, LinearMap.ker (H.R.ordinary.proj (H.C.mid l t)) ≤
    LinearMap.ker (H.R.SI (H.C.mid l t))

namespace PadicInvariant

variable {F} (A : PadicInvariant.{u,v,w,r,i,b,e,z,j,d} F)

def comparison : SpectralComparison (WeilAt F) where
  H := A.H
  G := A.geometry.G
  comparison := A.geometry.theta
  J := A.J
  recursion := A.recursion
  expands := A.expands
  stable := A.stable

/-- The two descent formulas, with the endoscopic one specified separately
for every ambient translate, and absolute convergence on the height fibres. -/
structure Descent where
  I : Type
  [finite : Fintype I]
  coeff : I → ℂ
  Y : I → Type
  [measurable : ∀ k, MeasurableSpace (Y k)]
  ν : ∀ k, Measure (Y k)
  piece : ∀ k, Y k → PadicHeightPiece.{u,v,w,r,i,b,e,z,j,d} F
  parent : ∀ k y, ↥(piece k y).H.P.upper → ↥A.H.P.upper
  integrable : ∀ k a, Integrable (fun y => (piece k y).fibre (H := A.H) (parent k y) a) (ν k)
  ordinary : A.comparison.compact = ∑ k, coeff k * ∫ y, (piece k y).original ∂ν k
  transferred : ∀ a, A.H.R.cSI (A.H.C.top a) ((A.H.C.ambient a).lift A.H.f) =
    ∑ k, coeff k * ∫ y, (piece k y).fibre (H := A.H) (parent k y) a ∂ν k

attribute [instance] Descent.finite Descent.measurable

namespace Descent

variable {A} (D : A.Descent)

def Regular : Prop := A.geometry.Regular ∧ ∀ k, ∀ᵐ y ∂D.ν k, (D.piece k y).geometry.Regular

theorem compact (h : D.Regular) : A.H.C.compactE A.H.f = A.comparison.compact := by
  rw [D.ordinary, ComparisonMaps.compactE]
  simp_rw [D.transferred, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  let term := fun a y => (D.piece k y).fibre (H := A.H) (D.parent k y) a
  calc
    _ = D.coeff k * ∑ a, ∫ y, (A.H.P.G a).weight A.H.P.M * term a y ∂D.ν k := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [integral_const_mul, mul_left_comm]
    _ = _ := by
      rw [← integral_finsetSum _ (fun a _ => (D.integrable k a).const_mul
        ((A.H.P.G a).weight A.H.P.M))]
      refine congrArg (D.coeff k * ·) (integral_congr_ae ?_)
      filter_upwards [h.2 k] with y hy
      exact (D.piece k y).regroup (H := A.H) (D.parent k y) hy

theorem invariant (h : D.Regular)
    (ih : ∀ l, l ≠ ⊤ → A.comparison.endoscopic l = A.comparison.ordinary l) :
    A.comparison.endoscopic ⊤ = A.comparison.ordinary ⊤ :=
  (A.comparison.compact_iff (A.geometry.stabilized h.1) ih).mp (D.compact h)

end Descent

variable {κ : Type*} (term : κ → PadicInvariant.{u,v,w,r,i,b,e,z,j,d} F)
    (D : ∀ k, (term k).Descent) (h : ∀ k, (D k).Regular) (rank : κ → ℕ)
    (lower : ∀ k (l : (term k).H.Λ), l ≠ ⊤ → ∃ m, rank m < rank k ∧
      (term k).comparison.endoscopic l = (term m).comparison.endoscopic ⊤ ∧
      (term k).comparison.ordinary l = (term m).comparison.ordinary ⊤)

include D h rank lower in
theorem invariant_eq (k : κ) :
    (term k).comparison.endoscopic ⊤ = (term k).comparison.ordinary ⊤ := by
  induction k using (measure rank).wf.induction with
  | h k ih =>
    apply (D k).invariant (h k)
    intro l hl
    obtain ⟨m,hm,he,ho⟩ := lower k l hl
    exact he.trans ((ih m hm).trans ho.symm)

include D h rank lower in
theorem on_test (k : κ) (f : ((term k).H.A ⊤).Test)
    (hf : ((term k).H.A ⊤).classOf f = (term k).H.f) :
    (term k).H.C.invariantE ⊤ (((term k).H.B ⊤).classOf ((term k).H.D.incl ⊤ f)) =
    (term k).H.D.invariant (term k).J ⊤ (((term k).H.B ⊤).classOf ((term k).H.D.incl ⊤ f)) := by
  have hx : (term k).H.x ⊤ = ((term k).H.B ⊤).classOf ((term k).H.D.incl ⊤ f) := by
    unfold LocalComparison.x
    rw [← hf]
    exact (compactComparison (term k).H.D (term k).H.θ (term k).H.recθ).2.2.1 ⊤ f
  rw [← hx]
  exact invariant_eq term D h rank lower k

/-- Subtract the designated proper terms from the ordinary invariant form. -/
def residual (proper : Finset ↥(A.H.P.lower ⊤)) : (A.H.B ⊤).Q →ₗ[ℂ] ℂ :=
  A.H.D.invariant A.J ⊤ -
    ∑ t ∈ proper, (A.H.P.L ⊤ t).weight A.H.P.M •
      (A.H.R.SI (A.H.C.mid ⊤ t)).comp (A.H.C.levi ⊤ t).lift

theorem residual_eq (proper : Finset ↥(A.H.P.lower ⊤)) (x : (A.H.B ⊤).Q)
    (hx : A.H.C.invariantE ⊤ x = A.H.D.invariant A.J ⊤ x) :
    A.residual proper x = ∑ t ∈ univ \ proper, (A.H.P.L ⊤ t).weight A.H.P.M *
      A.H.R.SI (A.H.C.mid ⊤ t) ((A.H.C.levi ⊤ t).lift x) := by
  simp only [residual, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, smul_eq_mul, ← hx, ComparisonMaps.invariantE,
    sum_sdiff_eq_sub (subset_univ proper)]

include D h rank lower in
theorem residual_zero (k : κ) (proper : Finset ↥((term k).H.P.lower ⊤))
    (f : ((term k).H.A ⊤).Test) (hf : ((term k).H.A ⊤).classOf f = (term k).H.f)
    (hz : ∀ t ∉ proper, ∀ a, ((term k).H.C.levi ⊤ t).rows.row a ((term k).H.D.incl ⊤ f) = 0) :
    (term k).residual proper (((term k).H.B ⊤).classOf ((term k).H.D.incl ⊤ f)) = 0 := by
  rw [(term k).residual_eq proper _ (on_test term D h rank lower k f hf)]
  refine sum_eq_zero fun t ht => mul_eq_zero_of_right _ ?_
  apply LinearMap.mem_ker.mp
  apply (term k).stable ⊤ t
  apply LinearMap.mem_ker.mpr
  have hm := (term k).geometry.theta ((term k).geometry.stabilized (h k).1) ⊤ t
  apply hm.1.eq_of_eval_eq
  intro a
  rw [map_zero]
  exact (((term k).H.C.levi ⊤ t).transfer ((term k).H.D.incl ⊤ f) a).trans
    (hz t (mem_sdiff.mp ht).2 a)

end PadicInvariant
end Langlands.Stabilization.Ordinary.Spectral
