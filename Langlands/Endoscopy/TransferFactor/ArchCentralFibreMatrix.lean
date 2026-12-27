import Langlands.Endoscopy.TransferFactor.ArchCentralOrbitalMatrix
import Langlands.Endoscopy.TransferFactor.ArchCentralFixed
import Langlands.Endoscopy.TransferFactor.ArchCentralRegularFibre

/-! # Local matrices comparing families of orbital integrals -/

noncomputable section
open CategoryTheory AlgebraicGeometry Matrix Filter
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.TransferFactor.ArchCentral
open Langlands.Analysis GroupScheme SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean
attribute [local instance] Chart.ga Chart.ha Chart.ja Chart.gx Chart.hx Chart.jx
  Chart.gt Chart.ht Chart.jt Chart.vg Chart.vs Chart.wg Chart.ws Chart.gc Chart.gl Chart.jc Chart.jl

universe u v w z y
namespace Local
variable {Z : Type u} [Group Z] {K : Type v} [RCLike K] (L : Local Z K)
  {I : Type w} {H : Type y} [Fintype I]
  (a : I → Fibre.{v,z} (rationalPoints L.C.G))
  (b : H → Fibre (rationalPoints L.C.J))
  (T : Matrix H I ℂ)

/-- Each target integral pairs with a row of source integrals by simultaneous
finite interpolation on the regular locus. -/
def FibreMatrix : Prop :=
  ∀ k, Interpolates L.regular (Sum.elim
    (fun f => (T *ᵥ fun i => (a i).eval f.val) k)
    (fun g => (b k).eval g.val))

theorem fibreMatrix_regular [DecidableEq I]
    [FiniteDimensional ℝ L.C.V] [FiniteDimensional ℝ L.C.W] (r : I → L.Row) :
    L.FibreMatrix (fun i => L.sourceFibre (r i)) (fun i => L.targetFibre (r i)) 1 := by
  intro i
  simp only [one_mulVec]
  exact L.regular_interpolates (r i)

variable {L a b T}

theorem MatrixExpansion.fibreMatrix
    {B J : Type*} [LinearOrder J] [Fintype J] [OrderTop J] {l : Filter B} [NeBot l]
    {s : Scale l J} {r : B → L.Row} {wgt : B → ℂ} [Fintype H] [DecidableEq H]
    {M : Matrix J I ℂ} {N : Matrix J H ℂ}
    (h : L.MatrixExpansion s r wgt a b M N) (C : Matrix H J ℂ) (hc : C * N = 1) :
    L.FibreMatrix a b (C * M) :=
  h.extract C hc

namespace FibreMatrix
variable (h : L.FibreMatrix a b T)
include h

theorem select {D : Type*} (p : D → H) :
    L.FibreMatrix a (fun d => b (p d)) (T.submatrix p id) :=
  fun d => h (p d)

theorem combine [Fintype H] {D : Type*} (R : Matrix D H ℂ)
    (hb : ∀ (g : L.Tgt) k, (b k).Good g.val) :
    L.FibreMatrix a (fun d => Fibre.combine b (R d)) (R * T) := by
  intro d
  have ht := Interpolates.sum fun k => (h k).const_mul (R d k)
  convert ht using 1
  funext x
  cases x with
  | inl f => exact congrFun (mulVec_mulVec (fun i => (a i).eval f.val) R T).symm d
  | inr g => exact Fibre.combine_eval _ _ (hb g)

theorem scale_eq (f : L.Src) (g : L.Tgt) (c : ℂ)
    (he : ∀ r, L.regular (.inr g) r = c * L.regular (.inl f) r) (k : H) :
    (b k).eval g.val = c * (T *ᵥ fun i => (a i).eval f.val) k :=
  (h k).scale_eq (x := .inr g) (y := .inl f) (z := c) he

omit h in
theorem iff_matches [FiniteDimensional ℝ L.C.V] [FiniteDimensional ℝ L.C.W]
    (ha : ∀ (f : L.Src) i, (a i).Good f.val)
    (hb : ∀ (g : L.Tgt) k, (b k).Good g.val) :
    L.FibreMatrix a b T ↔ ∀ (f : L.Src) (g : L.Tgt), Matches L.C.N L.C.D L.C.S L.C.b f g →
      (fun k => (b k).eval g.val) = T *ᵥ (fun i => (a i).eval f.val) := by
  constructor
  · intro ht f g hm
    funext k
    exact ((ht k).eq (x := .inl f) (y := .inr g) ((L.matches_iff_regular f g).mp hm)).symm
  · intro ht k
    have hi := (L.samples_iff_matches (Fibre.combine a (T k)) (b k)
      (fun f => Fibre.combine_good _ _ (ha f)) (fun g => hb g k)).mpr
    have he : Interpolates L.regular (L.samples (Fibre.combine a (T k)) (b k)) := by
      apply hi
      intro f g hm
      rw [Fibre.combine_eval _ _ (ha f)]
      exact (congrFun (ht f g hm) k).symm
    convert he using 1
    funext x
    cases x with
    | inl f => exact (Fibre.combine_eval _ _ (ha f)).symm
    | inr g => rfl

end FibreMatrix
end Local
end Langlands.Endoscopy.TransferFactor.ArchCentral
