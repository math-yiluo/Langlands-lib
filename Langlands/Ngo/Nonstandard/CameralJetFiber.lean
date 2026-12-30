import Langlands.Ngo.Nonstandard.LinearJetFiber
import Langlands.Ngo.Nonstandard.PairedDefectChart
import Langlands.Ngo.ToralTwistJetInterpolationProof
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # Prescribed cameral jets over large finite extensions -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open AlgebraicGeometry CategoryTheory TensorProduct Module
open Langlands.AlgebraicGeometry.Picard

namespace Langlands.Ngo.Nonstandard
open Hitchin

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {n N : ℕ} {C : Over X.left}

/-- The coordinate hypothesis identifies geometric sections with the extension
of a vector space over the ground field. A linear map over that field computes
the coefficients of the actual truncated arcs in the chosen trivializations. -/
structure CameralJetCoordinates (X : Over (Spec (.of k))) (C : Over X.left) (n N : ℕ) where
  ι : Type u
  [finite : Fintype ι]
  δ : Fin n → FormalDisc X (Spec.algebraMap k (AlgebraicClosure k))
  distinct : Function.Injective (fun i => (δ i).point)
  τ : ∀ i, DiscTrivialization C (δ i) ι
  V : Type u
  [add : AddCommGroup V]
  [mod : Module k V]
  [finV : Module.Finite k V]
  ev : V →ₗ[k] (Fin n × (ι × Fin N) → k)
  sections : (AlgebraicClosure k ⊗[k] V) ≃
    Parameter X C (Over.mk (Spec.algebraMap k (AlgebraicClosure k)))
  compat : ∀ x : AlgebraicClosure k ⊗[k] V,
    ((Pi.basisFun k (Fin n × (ι × Fin N))).baseChange (AlgebraicClosure k)).equivFun
        (ev.baseChange (AlgebraicClosure k) x) =
      jetTuple (N := N) (RingHom.id (AlgebraicClosure k)) spec_id_comp δ τ (sections x)

namespace CameralJetCoordinates
attribute [local instance] finite add mod finV LinearJetFiber.addV LinearJetFiber.modV
  LinearJetFiber.finV LinearJetFiber.addW LinearJetFiber.modW

variable (J : CameralJetCoordinates X C n N)

abbrev Index := Fin n × (J.ι × Fin N)

/-- Surjectivity on geometric sections descends to the ground field. -/
theorem onto (interpolate : ∀ w : J.Index → AlgebraicClosure k,
    ∃ s : Parameter X C (Over.mk (Spec.algebraMap k (AlgebraicClosure k))),
      jetTuple (N := N) (RingHom.id (AlgebraicClosure k)) spec_id_comp J.δ J.τ s = w) :
    Function.Surjective J.ev := by
  let K := AlgebraicClosure k
  let e := ((Pi.basisFun k J.Index).baseChange K).equivFun
  apply (Module.FaithfullyFlat.lTensor_surjective_iff_surjective k K J.ev).mp
  intro y
  obtain ⟨s, hs⟩ := interpolate (e y)
  refine ⟨J.sections.symm s, e.injective ?_⟩
  exact (J.compat _).trans (by rw [Equiv.apply_symm_apply]; exact hs)

variable (h : Function.Surjective J.ev) (w₀ : J.Index → k)

/-- The linear fibre with its specified ground field coefficients. -/
def fiber : LinearJetFiber k where
  V := J.V
  W := J.Index → k
  ev := J.ev
  onto := h
  value := w₀

/-- Read the coefficients of the chosen arcs using the linear model. -/
theorem prescribed_iff (x : AlgebraicClosure k ⊗[k] J.V) :
    J.ev.baseChange (AlgebraicClosure k) x = (1 : AlgebraicClosure k) ⊗ₜ[k] w₀ ↔
    jetTuple (N := N) (RingHom.id (AlgebraicClosure k)) spec_id_comp J.δ J.τ (J.sections x) =
      fun i => algebraMap k (AlgebraicClosure k) (w₀ i) := by
  let e := ((Pi.basisFun k J.Index).baseChange (AlgebraicClosure k)).equivFun
  rw [← e.injective.eq_iff, ← J.compat]
  have he : e ((1 : AlgebraicClosure k) ⊗ₜ[k] w₀) =
      fun i => algebraMap k (AlgebraicClosure k) (w₀ i) := by
    ext i
    simp [e, Basis.equivFun_apply, Algebra.smul_def]
  rw [he]

/-- Geometric section attached to a vector over a field embedded in the algebraic closure. -/
def sectionOver {L : Type u} [Field L] [Algebra k L] (e : L →ₐ[k] AlgebraicClosure k)
    (x : L ⊗[k] J.V) := J.sections (TensorProduct.map e.toLinearMap LinearMap.id x)

theorem jet_sectionOver {L : Type u} [Field L] [Algebra k L] (e : L →ₐ[k] AlgebraicClosure k)
    (x : L ⊗[k] J.V) (hx : J.ev.baseChange L x = (1 : L) ⊗ₜ[k] w₀) :
    jetTuple (N := N) (RingHom.id (AlgebraicClosure k)) spec_id_comp J.δ J.τ (J.sectionOver e x) =
      fun i => algebraMap k (AlgebraicClosure k) (w₀ i) := by
  apply (J.prescribed_iff w₀ _).mp
  have hmap : J.ev.baseChange (AlgebraicClosure k) (TensorProduct.map e.toLinearMap LinearMap.id x) =
      TensorProduct.map e.toLinearMap LinearMap.id (J.ev.baseChange L x) := by
    clear hx
    induction x using TensorProduct.inductionOn with
    | tmul => rfl
    | add _ _ a b => simp only [map_add, a, b]
  rw [hmap, hx]
  simp

variable (O : (Spec (.of (MvPolynomial (J.fiber h w₀).σ k))).Opens)

/-- One geometric section in the open with the required truncated arcs. -/
def HasSection : Prop :=
  ∃ s : Parameter X C (Over.mk (Spec.algebraMap k (AlgebraicClosure k))),
    jetTuple (N := N) (RingHom.id (AlgebraicClosure k)) spec_id_comp J.δ J.τ s =
      (fun i => algebraMap k (AlgebraicClosure k) (w₀ i)) ∧
    Set.range ((J.fiber h w₀).vector (J.sections.symm s)).base ⊆ O

theorem meets (hs : J.HasSection h w₀ O) : (J.fiber h w₀).Meets O := by
  obtain ⟨s, hw, ho⟩ := hs
  refine ⟨AlgebraicClosure k, inferInstance, inferInstance, inferInstance, J.sections.symm s, ?_, ho⟩
  exact (J.prescribed_iff w₀ _).mpr (by rw [Equiv.apply_symm_apply]; exact hw)

/-- The allowed vectors exist over every sufficiently large finite extension,
with the prescribed arc coefficients for every embedding into the closure. -/
theorem sections_large [Finite k] (hs : J.HasSection h w₀ O) :
    ∃ n₀ : ℕ, ∀ (L : Type u) [Field L] [Algebra k L] [Finite L], n₀ ≤ Module.finrank k L →
      ∃ x : L ⊗[k] J.V, Set.range ((J.fiber h w₀).vector x).base ⊆ O ∧
        ∀ e : L →ₐ[k] AlgebraicClosure k,
        jetTuple (N := N) (RingHom.id (AlgebraicClosure k)) spec_id_comp J.δ J.τ (J.sectionOver e x) =
          fun i => algebraMap k (AlgebraicClosure k) (w₀ i) := by
  obtain ⟨n₀, hn⟩ := (J.fiber h w₀).vectors_large O (J.meets h w₀ O hs)
  refine ⟨n₀, ?_⟩
  intro L _ _ _ hl
  obtain ⟨x, hx, ho⟩ := hn L hl
  exact ⟨x, ho, fun e => J.jet_sectionOver w₀ e x hx⟩

end CameralJetCoordinates

namespace CameralChartData
attribute [local instance] affine finiteI characters cocharacters group

/-- The threshold is uniform in the discs, trivializations, and compatible
coordinates. It is obtained on the twisted characteristic base itself. -/
theorem jetThreshold [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (H : CameralChartData.{u,v,w,z} X) (n N : ℕ) :
    ∃ d : ℤ, ∀ D : LineBundle X.left, d ≤ Curve.degree X D →
      ∀ J : CameralJetCoordinates X (H.E.twistedBase D) n N, Function.Surjective J.ev := by
  obtain ⟨d, hd⟩ := (toralTwistJetInterpolation k H.G H.pin H.good H.i X H.preserves H.E).1 n N
  refine ⟨d, ?_⟩
  intro D hD J
  apply J.onto
  exact hd D hD (AlgebraicClosure k) _ n le_rfl J.δ J.distinct N le_rfl J.ι J.τ

end CameralChartData
end Langlands.Ngo.Nonstandard
