import Langlands.Endoscopy.TransferFactor.ArchCentralAsymptotics
import Langlands.Endoscopy.TransferFactor.ArchCentralFibre

/-! # Extracting a matrix of orbital comparisons from regular expansions -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Matrix
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.TransferFactor.ArchCentral
universe u v w z y

namespace Fibre
attribute [local instance] Fibre.mx Fibre.sf
variable {V : Type v} {I : Type w} [Fintype I]

def scale (a : Fibre.{v,z} V) (c : ℂ) : Fibre.{v,z} V :=
  { a with weight := fun t => c * a.weight t }

theorem Good.scale {a : Fibre.{v,z} V} {f : V → ℂ} (h : a.Good f) (c : ℂ) :
    (a.scale c).Good f := by
  change Integrable (fun t => c * a.weight t * f (a.point t)) a.volume
  simp only [mul_assoc]
  exact Integrable.const_mul h c

theorem scale_eval (a : Fibre.{v,z} V) (c : ℂ) (f : V → ℂ) :
    (a.scale c).eval f = c * a.eval f := by
  change (∫ t, c * a.weight t * f (a.point t) ∂a.volume) = _
  simp only [mul_assoc, integral_const_mul, eval]

/-- Scalar coefficients enter the weights on the disjoint union. -/
def combine (a : I → Fibre.{v,z} V) (c : I → ℂ) : Fibre.{v,max w z} V :=
  disjoint fun i => (a i).scale (c i)

theorem combine_good (a : I → Fibre.{v,z} V) (c : I → ℂ) {f : V → ℂ}
    (h : ∀ i, (a i).Good f) : (combine a c).Good f :=
  (good_disjoint _ _).mpr fun i => (h i).scale _

theorem combine_eval (a : I → Fibre.{v,z} V) (c : I → ℂ) {f : V → ℂ}
    (h : ∀ i, (a i).Good f) :
    (combine a c).eval f = ∑ i, c i * (a i).eval f := by
  unfold combine
  rw [eval_disjoint _ _ (fun i => (h i).scale (c i))]
  simp only [scale_eval]

end Fibre

open Langlands.Analysis GroupScheme SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean
attribute [local instance] Chart.ga Chart.ha Chart.ja Chart.gx Chart.hx Chart.jx
  Chart.gt Chart.ht Chart.jt Chart.vg Chart.vs Chart.wg Chart.ws Chart.gc Chart.gl Chart.jc Chart.jl

namespace Local
variable {Z : Type u} [Group Z] {K : Type v} [RCLike K] (L : Local Z K)
  {B J : Type*} {I : Type w} {H : Type*} [Fintype I] [Fintype H]
  [LinearOrder J] [Fintype J] [OrderTop J] {l : Filter B}
  (s : Scale l J) (r : B → L.Row) (wgt : B → ℂ)
  (a : I → Fibre.{v,z} (rationalPoints L.C.G))
  (b : H → Fibre.{v,y} (rationalPoints L.C.J))
  (M : Matrix J I ℂ) (N : Matrix J H ℂ)

/-- Both regular sums use the same rows, scalar normalization and scale.
The coefficient matrices are allowed to be rectangular. -/
def MatrixExpansion : Prop :=
  (∀ f : L.Src, s.Expands (fun t => wgt t * L.regular (.inl f) (r t))
    (M *ᵥ (fun i => (a i).eval f.val))) ∧
  (∀ g : L.Tgt, s.Expands (fun t => wgt t * L.regular (.inr g) (r t))
    (N *ᵥ (fun k => (b k).eval g.val)))

namespace MatrixExpansion
variable {L s r wgt a b M N} [NeBot l] (h : L.MatrixExpansion s r wgt a b M N)
include h

theorem coefficient (j : J) :
    Interpolates L.regular (Sum.elim
      (fun f => (M *ᵥ (fun i => (a i).eval f.val)) j)
      (fun g => (N *ᵥ (fun k => (b k).eval g.val)) j)) := by
  let D : L.Sample → J → ℂ :=
    Sum.elim (fun f => M *ᵥ (fun i => (a i).eval f.val))
      (fun g => N *ᵥ (fun k => (b k).eval g.val))
  have he (x : L.Sample) : s.Expands (fun t => wgt t * L.regular x (r t)) (D x) := by
    cases x with
    | inl f => exact h.1 f
    | inr g => exact h.2 g
  have hr (t : B) : Interpolates L.regular (fun x => wgt t * L.regular x (r t)) := by
    intro U
    exact ⟨Finsupp.single (r t) (wgt t), fun x _ => by
      rw [Finsupp.linearCombination_single, smul_eq_mul]⟩
  have hd : (fun x => D x j) = (Sum.elim
      (fun f => (M *ᵥ (fun i => (a i).eval f.val)) j)
      (fun g => (N *ᵥ (fun k => (b k).eval g.val)) j) : L.Sample → ℂ) := by
    funext x
    cases x <;> rfl
  rw [← hd]
  exact Scale.interpolates _ _ he hr j

variable [DecidableEq H] (C : Matrix H J ℂ) (hc : C * N = 1)
include hc

theorem extract (k : H) :
    Interpolates L.regular (Sum.elim
      (fun f => ((C * M) *ᵥ (fun i => (a i).eval f.val)) k)
      (fun g => (b k).eval g.val)) := by
  have ht := Interpolates.sum fun j => (h.coefficient j).const_mul (C k j)
  convert ht using 1
  funext x
  cases x with
  | inl f =>
    exact congrFun (mulVec_mulVec (fun i => (a i).eval f.val) C M).symm k
  | inr g =>
    change (b k).eval g.val = (C *ᵥ (N *ᵥ fun i => (b i).eval g.val)) k
    rw [mulVec_mulVec, hc, one_mulVec]

theorem interpolates (ha : ∀ (f : L.Src) i, (a i).Good f.val) (k : H) :
    Interpolates L.regular (L.samples (Fibre.combine a ((C * M) k)) (b k)) := by
  have ht := h.extract C hc k
  convert ht using 1
  funext x
  cases x with
  | inl f => exact Fibre.combine_eval _ _ (ha f)
  | inr g => rfl

theorem eq_of_matches {f : L.Src} {g : L.Tgt} (hm : Matches L.C.N L.C.D L.C.S L.C.b f g) (k : H) :
    ∑ i, (C * M) k i * (a i).eval f.val = (b k).eval g.val :=
  (h.extract C hc k).eq (x := .inl f) (y := .inr g) ((L.matches_iff_regular f g).mp hm)

end MatrixExpansion
end Local
end Langlands.Endoscopy.TransferFactor.ArchCentral
