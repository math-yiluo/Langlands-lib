import Langlands.BaseChange.TwistedCharacter.Exactness
import Langlands.BaseChange.SigmaLiftTransport
import Langlands.Representation.Smooth.Admissibility.EmbeddingProof

/-! # Alternating twisted distributions of an exact resolution -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open BaseChange MeasureTheory HarmonicAnalysis
universe u v w

/-- Degree representations, differentials and compatible operators. Exactness
is imposed through a specified last degree in `ExactBelow` and `Resolves`. -/
structure TraceDiagram (G : Type u) [Group G] [TopologicalSpace G] where
  V : ℕ → Type v
  [add : ∀ i, AddCommGroup (V i)]
  [mod : ∀ i, Module ℂ (V i)]
  ρ : ∀ i, Representation ℂ G (V i)
  adm : ∀ i, IsAdmissible (ρ i)
  d : ∀ i, (ρ i).IntertwiningMap (ρ (i+1))
  op : ∀ i, Module.End ℂ (V i)
  comm : ∀ i v, op (i+1) (d i v) = d i (op i v)

attribute [instance] TraceDiagram.add TraceDiagram.mod

namespace TraceDiagram
variable {G : Type u} [Group G] [TopologicalSpace G] (C : TraceDiagram.{u,v} G)

/-- Incoming boundaries, including the zero space in degree zero. -/
def boundary : (k : ℕ) → Submodule ℂ (C.V k)
  | 0 => ⊥
  | i+1 => LinearMap.range (C.d i).toLinearMap

def ExactBelow (m : ℕ) : Prop :=
  ∀ i < m, C.boundary i = LinearMap.ker (C.d i).toLinearMap

variable {Y : Type w} [AddCommGroup Y] [Module ℂ Y] {π : Representation ℂ G Y}

/-- The last quotient is exactly the augmentation target. -/
def Resolves (m : ℕ) (q : (C.ρ m).IntertwiningMap π) : Prop :=
  C.ExactBelow m ∧ C.boundary m = LinearMap.ker q.toLinearMap ∧ Function.Surjective q

private def onto (k : ℕ) : (C.ρ k).IntertwiningMap (C.d k).range.toRepresentation where
  toLinearMap := (C.d k).toLinearMap.rangeRestrict
  isIntertwining' g := LinearMap.ext fun v => Subtype.ext ((C.d k).isIntertwining _ _ g v)

private def inclusion (k : ℕ) : (C.d k).range.toRepresentation.IntertwiningMap (C.ρ (k+1)) :=
  ⟨(C.d k).range.toSubmodule.subtype, fun _ => rfl⟩

private theorem range_adm (k : ℕ) : IsAdmissible (C.d k).range.toRepresentation :=
  isAdmissible_of_injective (C.inclusion k) Subtype.val_injective (C.adm _)

private def imageOp (k : ℕ) : Module.End ℂ (C.d k).range.toSubmodule :=
  (C.op (k+1)).restrict (p := (C.d k).range.toSubmodule) (by
    rintro _ ⟨v,rfl⟩
    exact ⟨C.op k v, (C.comm k v).symm⟩)

private theorem resolves_onto (k : ℕ) (h : C.ExactBelow (k+1)) : C.Resolves k (C.onto k) := by
  refine ⟨fun i hi => h i (by omega), ?_, ?_⟩
  · rw [h k (by omega)]
    exact (LinearMap.ker_rangeRestrict _).symm
  · rintro ⟨_,v,rfl⟩
    exact ⟨v,rfl⟩

private theorem onto_op (k : ℕ) (v : C.V k) :
    C.onto k (C.op k v) = C.imageOp k (C.onto k v) :=
  Subtype.ext (C.comm k v).symm

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

/-- Twisted Euler characteristic through degree `m` for one Haar measure. -/
def alternating (m : ℕ) (f : SchwartzBruhat G) : ℂ :=
  ∑ i ∈ Finset.range (m+1), (-1 : ℂ) ^ i * twistedDistribution μ (C.ρ i) (C.adm i) (C.op i) f

private theorem base (hπ : IsAdmissible π) (q : (C.ρ 0).IntertwiningMap π)
    (hq : C.Resolves 0 q) (A : Module.End ℂ Y) (hA : ∀ v, q (C.op 0 v) = A (q v))
    (f : SchwartzBruhat G) : C.alternating μ 0 f =
      (-1 : ℂ) ^ 0 * twistedDistribution μ π hπ A f := by
  have hi : Function.Injective q := LinearMap.ker_eq_bot.mp hq.2.1.symm
  let e := q.ofBijective ⟨hi,hq.2.2⟩
  have he : e.toLinearEquiv.conj (C.op 0) = A := by
    ext y
    change q (C.op 0 (e.symm y)) = A y
    rw [hA]
    exact congrArg A (e.apply_symm_apply y)
  rw [← he, twistedDistribution_eq_of_equivalent μ (C.adm _) hπ e]
  simp only [alternating, Nat.zero_add, Finset.sum_range_one]

private theorem step (k : ℕ) (hπ : IsAdmissible π) (q : (C.ρ (k+1)).IntertwiningMap π)
    (hq : C.Resolves (k+1) q) (A : Module.End ℂ Y) (hA : ∀ v, q (C.op (k+1) v) = A (q v))
    (f : SchwartzBruhat G) (ih : C.alternating μ k f = (-1 : ℂ) ^ k *
      twistedDistribution μ _ (C.range_adm k) (C.imageOp k) f) :
    C.alternating μ (k+1) f = (-1 : ℂ) ^ (k+1) * twistedDistribution μ π hπ A f := by
  have hr : LinearMap.range (C.inclusion k).toLinearMap = LinearMap.ker q.toLinearMap := by
    rw [← hq.2.1]
    exact Submodule.range_subtype _
  have he := twistedDistribution_shortExact μ (C.range_adm k) (C.adm (k+1)) hπ
    (C.inclusion k) q Subtype.val_injective hq.2.2 hr (C.imageOp k) (C.op (k+1)) A
    rfl (LinearMap.ext hA)
  unfold alternating at ih ⊢
  rw [Finset.sum_range_succ, ih, he, LinearMap.add_apply, pow_succ]
  ring

private theorem image_trace (k : ℕ) (h : C.ExactBelow (k+1)) (f : SchwartzBruhat G) :
    C.alternating μ k f = (-1 : ℂ) ^ k * twistedDistribution μ _ (C.range_adm k) (C.imageOp k) f := by
  induction k with
  | zero => exact C.base μ _ _ (C.resolves_onto _ h) _ (C.onto_op _) f
  | succ k ih =>
    apply C.step μ k _ _ (C.resolves_onto _ h) _ (C.onto_op _) f
    exact ih (fun i hi => h i (by omega))

/-- Exactness cancels the intermediate images in the alternating sum. -/
theorem alternating_eq (m : ℕ) (hπ : IsAdmissible π) (q : (C.ρ m).IntertwiningMap π)
    (hq : C.Resolves m q) (A : Module.End ℂ Y) (hA : ∀ v, q (C.op m v) = A (q v))
    (f : SchwartzBruhat G) : C.alternating μ m f =
      (-1 : ℂ) ^ m * twistedDistribution μ π hπ A f := by
  cases m with
  | zero => exact C.base μ _ _ hq _ hA f
  | succ k => exact C.step μ k _ _ hq _ hA f (C.image_trace μ k hq.1 f)

end TraceDiagram
end Langlands.Endoscopy.TwistedAubert
