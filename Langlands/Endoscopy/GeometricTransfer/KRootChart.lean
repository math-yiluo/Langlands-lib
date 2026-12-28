import Langlands.Endoscopy.GeometricTransfer.KRootTerms
import Langlands.Endoscopy.GeometricTransfer.KRelativeFlow
import Langlands.Endoscopy.GeometricTransfer.RayBound

/-! # From relative elliptic factors to the local inversion chart -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealRoot
open RealPhase Filter SimultaneousTransfer
open scoped _root_.Topology ContDiff

private theorem sign_square (x : ℝ) (hx : x ≠ 0) :
    (Real.sign x : ℂ) * (Real.sign x : ℂ) = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero x hx with e | e <;> simp [e]

theorem Root.target_square (r : Root) {x : ℝ} (hx : r.Regular x) :
    r.targetSign x * r.targetSign x = 1 := by
  have hn : 0 < (r.n : ℝ) := by exact_mod_cast r.pos
  cases hk : r.kind with
  | one =>
    simp only [targetSign, hk]
    split
    · rename_i h
      exact sign_square _ (mul_ne_zero hn.ne' (Root.avoids hx (.inl h.2)))
    · exact one_mul _
  | two =>
    simp only [targetSign, hk]
    split
    · rename_i h
      have hw : r.wall := h.2.imp_right (fun e => ⟨hk, e⟩)
      exact sign_square _ (mul_ne_zero (by positivity) (Root.avoids hx hw))
    split
    · rename_i h
      exact sign_square _ (mul_ne_zero hn.ne' (Root.avoids hx (.inl h.2)))
    · exact one_mul _

namespace Branch
universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M N : Type} [CommGroup M] [CommGroup N]
  [Module.Free ℤ (Additive M)] [Module.Finite ℤ (Additive M)]
  [Module.Free ℤ (Additive N)] [Module.Finite ℤ (Additive N)]
  {P : Arrow M N} (b : Branch.{u,v} E) (A : P.Arc E)

/-- Factor of a regular point relative to fixed reference roots. -/
def ratio (h : b.Valid) (ref : RootProduct ℝ) (x : E) (hx : b.Regular x) : ℂˣ :=
  (b.product h x hx).deltaII / ref.deltaII * (A.joint x).term.value⁻¹

/-- Keep the original branch and fill its smooth entry by the relative pairing
and the constant coming from the reference point. -/
def withPairing (ref : RootProduct ℝ) (c : ℂˣ) : Branch.{u,v} E :=
  { b with imp := fun x => ((c : ℂ)⁻¹ * (ref.deltaII : ℂ)) * ((A.joint x).term.value : ℂ) }

/-- Coordinates and the relative factor identity on regular points near the base. -/
structure Expansion (R : Set E) (σ : E → ℂ) (ref : RootProduct ℝ) (c : ℂˣ) : Prop where
  valid : b.Valid
  regular : ∀ᶠ x in 𝓝 (0 : E), x ∈ R → b.lift x ∈ b.targetRegular
  walls : ∀ᶠ x in 𝓝 (0 : E), x ∈ R → ∀ i, (b.root i).wall → b.coord i x ≠ 0
  source : ∀ᶠ x in 𝓝 (0 : E), x ∈ R → σ x = ∏ i, (b.root i).sourceSign (b.coord i x)
  target : ∀ᶠ x in 𝓝 (0 : E), x ∈ R →
    b.targetSign (b.lift x) = ∏ i, (b.root i).targetSign (b.coord i x)
  relative : ∀ᶠ x in 𝓝 (0 : E), x ∈ R → ∀ hx : b.Regular x,
    b.factor x = (↑(c * b.ratio A valid ref x hx) : ℂ)

variable {b A} {ref : RootProduct ℝ} {c : ℂˣ} {R : Set E} {σ : E → ℂ}

theorem Expansion.chart (h : b.Expansion A R σ ref c) : (b.withPairing A ref c).Chart R σ := by
  have hr : ∀ᶠ x in 𝓝 (0 : E), x ∈ R → b.Regular x := by
    filter_upwards [h.walls, b.regular_iff] with x hw he hx
    exact he.mpr (hw hx)
  refine ⟨h.regular, fun i => ?_, h.source, ?_, ?_, ?_⟩
  · filter_upwards [h.walls] with x hw hx
    exact hw hx i
  · filter_upwards [hr, h.target] with x hr' ht hx
    change (∏ i, (b.root i).targetSign (b.coord i x)) * b.targetSign (b.lift x) = 1
    rw [ht hx, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => (b.root i).target_square (hr' hx i)
  · filter_upwards [hr, h.relative] with x hr' he hx
    change (b.factor x)⁻¹ = ((c : ℂ)⁻¹ * (ref.deltaII : ℂ)) * ((A.joint x).term.value : ℂ) *
      ∏ i, (b.root i).inverseII (b.coord i x)
    rw [he hx (hr' hx), ← b.inverse_product h.valid x (hr' hx), ratio]
    simp only [div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv, inv_inv]
    ac_rfl
  · refine ⟨_, Eventually.of_forall (fun x => ?_), Eventually.of_forall (fun _ _ => rfl)⟩
    exact contDiffAt_const.mul (A.smooth.contDiffAt (x := x))

theorem Expansion.summand (h : b.Expansion A R σ ref c) {v : b.Target → ℂ}
    (hv : SmoothAlong b.targetRegular (fun y => b.targetSign y * v y)) :
    SmoothAlong R (fun x => σ x * ((b.factor x)⁻¹ * v (b.lift x))) :=
  h.chart.summand (v := v) hv

theorem Expansion.bound (h : b.Expansion A R σ ref c) (p : ℝ → E)
    (hp : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 0)) (hr : ∀ᶠ t in 𝓝[>] (0 : ℝ), p t ∈ R) :
    InverseBounded (fun t => b.factor (p t)) := h.chart.inverseBounded p hp hr

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (d : Branch.{0,v} V) (B : P.Arc V)

/-- The relative data on all regular vectors. -/
def relative (h : d.Valid) : RealCycles.Relative {x // d.Regular x} :=
  ⟨fun x => d.product h x.val x.property, fun x => (B.joint x.val).term⟩

theorem relative_factor (h : d.Valid) (o x : {x // d.Regular x}) :
    (d.relative B h).factor o x = d.ratio B h (d.product h o.val o.property) x.val x.property := rfl

end
end Branch
end Langlands.Endoscopy.GeometricTransfer.RealRoot
