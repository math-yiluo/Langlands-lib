import Langlands.Endoscopy.TwistedAubert.WhittakerEmbedding
import Langlands.Endoscopy.TwistedAubert.ReversedColumns
import Langlands.Endoscopy.CoTempered.MixedScalarEnd

/-! # Twisting operators on an ordered cuspidal induction -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex.Columns
open GeneralLinear CoTempered.MixedTransition Aubert.ActualCutComplex
universe u v w
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData}
    {n : ℕ} {Y : GLComplex.{u,v} D n} (L : Y.Columns)

set_option maxHeartbeats 1200000 in
include L in
theorem scalar (hn : 0 < n) : ScalarEnd (action D Y.A) := by
  let := D.topology
  apply scalarEnd_of_standardQuotient (T := D) (a := L.datum.multisegment) hn
  exact ⟨L.datum,L.ordered,L.heads,rfl,SmoothRep.ofHom L.comparison.symm.toIntertwiningMap,
    L.comparison.symm.surjective⟩

include L in
theorem square_scalar (hn : 0 < n) (hθ : letI := D.topology; Function.Involutive Y.θ) :
    ∃ a : ℂ, ∀ x, Y.T (Y.T x) = a • x := by
  let := D.topology
  let f : (action D Y.A).IntertwiningMap (action D Y.A) :=
    ⟨Y.T.toLinearMap.comp Y.T.toLinearMap,fun g => by
      ext x
      change Y.T (Y.T (action D Y.A g x)) = action D Y.A g (Y.T (Y.T x))
      rw [Y.ht,Y.ht,hθ g]⟩
  obtain ⟨a,ha⟩ := L.scalar hn f
  exact ⟨a,fun x => congrArg (fun u : (action D Y.A).IntertwiningMap (action D Y.A) => u x) ha⟩

include L in
/-- Normalization by any nonzero functional removes the scalar in the square. -/
theorem square (hn : 0 < n) (hθ : letI := D.topology; Function.Involutive Y.θ)
    {N : Subgroup (GeneralLinear n E.Carrier)} {χ : N →* ℂˣ}
    (h : Y.FixesFunctional N χ) : Function.Involutive Y.T := by
  obtain ⟨a,ha⟩ := L.square_scalar hn hθ
  obtain ⟨Ω,hΩ,hT⟩ := h
  obtain ⟨x,hx⟩ : ∃ x, Ω.val x ≠ 0 := by
    by_contra! he
    exact hΩ (Subtype.ext (LinearMap.ext he))
  have he : a = 1 := by
    apply mul_right_cancel₀ hx
    rw [one_mul,← smul_eq_mul,← map_smul,← ha,hT,hT]
  intro y
  rw [ha,he,one_smul]

/-- An equivalence from the pullback to the original representation which
preserves the evaluation kernel. No normalization is required of this map. -/
structure KernelModel where
  equiv : letI := D.topology
    Representation.Equiv ((action D Y.A).comp Y.θ.toMulEquiv.toMonoidHom) (action D Y.A)
  kernel : letI := D.topology
    ∀ x, L.value (equiv x) 1 = 0 ↔ L.value x 1 = 0

namespace KernelModel
variable {L} (M : L.KernelModel)

/-- The composition with the given twist is an ordinary endomorphism. -/
theorem scalar_comp (hn : 0 < n) : letI := D.topology
    ∃ a : ℂ, a ≠ 0 ∧ ∀ x, M.equiv (Y.T x) = a • x := by
  let := D.topology
  let f : (action D Y.A).IntertwiningMap (action D Y.A) :=
    ⟨M.equiv.toLinearEquiv.toLinearMap.comp Y.T.toLinearMap,fun g => by
      ext x
      change M.equiv (Y.T (action D Y.A g x)) = action D Y.A g (M.equiv (Y.T x))
      rw [Y.ht]
      exact M.equiv.toIntertwiningMap.isIntertwining _ _ g (Y.T x)⟩
  obtain ⟨a,ha⟩ := L.scalar hn f
  have h (x) : M.equiv (Y.T x) = a • x :=
    congrArg (fun u : (action D Y.A).IntertwiningMap (action D Y.A) => u x) ha
  by_cases h0 : a = 0
  · refine ⟨1,one_ne_zero,fun x => ?_⟩
    have he : x = 0 := by
      apply Y.T.injective
      apply M.equiv.injective
      change M.equiv (Y.T x) = M.equiv (Y.T 0)
      rw [h,h,h0,zero_smul,zero_smul]
    rw [h,he,smul_zero,smul_zero]
  · exact ⟨a,h0,h⟩

include M in
theorem value_zero (hn : 0 < n) : letI := D.topology
    ∀ x, L.value (Y.T x) 1 = 0 ↔ L.value x 1 = 0 := by
  let := D.topology
  obtain ⟨a,ha,h⟩ := M.scalar_comp hn
  intro x
  rw [← M.kernel,h]
  have he : L.value (a • x) 1 = a • L.value x 1 := by
    unfold value
    rw [map_smul]
    rfl
  rw [he,smul_eq_zero,or_iff_right ha]

end KernelModel
end Langlands.Endoscopy.TwistedAubert.GLComplex.Columns
