import Langlands.Endoscopy.ECR.SelectionTransport
import Langlands.Endoscopy.ECR.SelectedFactor
import Langlands.BaseChange.TwistedCharacter.LinearIndependence

/-! # Linear selection on twisted product characters -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open MeasureTheory BaseChange HarmonicAnalysis
universe a b u v w r h

private theorem linear_on_classes {I X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (s : Setoid I) (f : I → X) (g : I → Y)
    (hi : LinearIndependent ℂ (fun q : Quotient s => f q.out))
    (hs : ∀ i j, s i j → ∃ z : ℂ, f i = z • f j ∧ g i = z • g j) :
    ∃ L : X →ₗ[ℂ] Y, ∀ i, L (f i) = g i := by
  classical
  obtain ⟨R,hR⟩ := LinearMap.exists_leftInverse_of_injective _ (linearIndependent_iff_ker.mp hi)
  let L := (Finsupp.linearCombination ℂ (fun q : Quotient s => g q.out)).comp R
  have hL (q : Quotient s) : L (f q.out) = g q.out := by
    have he := LinearMap.congr_fun hR (Finsupp.single q 1)
    simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
      LinearMap.id_apply] at he
    rw [show L (f q.out) = _ from LinearMap.comp_apply _ _ _, he,
      Finsupp.linearCombination_single, one_smul]
  refine ⟨L,fun i => ?_⟩
  let q := Quotient.mk s i
  obtain ⟨z,hf,hg⟩ := hs i q.out (s.symm (Quotient.mk_out i))
  rw [hf, map_smul, hL, hg]

variable {H : Type a} {K : Type b} [Group H] [Group K]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [TotallyDisconnectedSpace H] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [LocallyCompactSpace K] [TotallyDisconnectedSpace K] [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace (H × K)] [BorelSpace (H × K)]
    {α : MulAut H} (β : MulAut K)
    (ν : Measure (H × K)) [ν.IsHaarMeasure]
    (μ : Measure K) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    {R : Type r} [AddCommGroup R] [Module ℂ R] {τ : Representation ℂ H R}
    (A : TwistedExtension α τ) (ha : IsAdmissible τ) (hi : τ.IsIrreducible)

/-- Only values on the span of irreducible admissible tensor traces are prescribed. -/
structure Selector where
  eval : Distribution (H × K) →ₗ[ℂ] Distribution K
  apply_total : ∀ (B : TensorPiece.{a,b,u,v,w} α β) (hb : IsAdmissible B.ρ),
    B.ρ.IsIrreducible → eval (B.total ν hb) = B.character μ A ha hi

namespace Selector

private def same (α : MulAut H) (β : MulAut K) :
    Setoid {B : TensorPiece.{a,b,u,v,w} α β // IsAdmissible B.ρ ∧ B.ρ.IsIrreducible} where
  r B D := Nonempty (B.val.ρ.Equiv D.val.ρ)
  iseqv := ⟨fun _ => ⟨Representation.Equiv.refl _⟩,
    fun e => ⟨e.some.symm⟩, fun e d => ⟨e.some.trans d.some⟩⟩

omit [MeasurableSpace K] [BorelSpace K] in
private theorem independent (hc : Continuous (MulEquiv.prodCongr α β))
    (hθ : Function.Involutive (MulEquiv.prodCongr α β)) :
    LinearIndependent ℂ (fun q : Quotient (same.{a,b,u,v,w} α β) =>
      q.out.val.total ν q.out.property.1) := by
  classical
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s
  let B (i : s) := i.val.out.val
  have hn : Pairwise fun i j : s => ¬ Nonempty ((B i).ρ.Equiv (B j).ρ) := by
    intro i j hij he
    apply hij
    apply Subtype.ext
    exact i.val.out_eq.symm.trans ((Quotient.sound (s := same α β) he).trans j.val.out_eq)
  exact twistedDistribution_linearIndependent_of_iterate ν (MulEquiv.prodCongr α β) hc
    2 (by decide) hθ (fun i => (B i).ρ) (fun i => i.val.out.property.1)
    (fun i => i.val.out.property.2) hn (fun i => (B i).T.op.toLinearMap)
    (fun i g => LinearMap.ext ((B i).T.intertwine g)) (fun i => (B i).T.op.injective)

/-- A single linear map works for all constituents in the indicated universes,
including repeated ordinary classes with different extensions. -/
def ofInvolution (hc : Continuous (MulEquiv.prodCongr α β))
    (hθ : Function.Involutive (MulEquiv.prodCongr α β)) :
    Selector.{a,b,u,v,w,r} β ν μ A ha hi := by
  have h := linear_on_classes (same.{a,b,u,v,w} α β)
    (fun B => B.val.total ν B.property.1) (fun B => B.val.character μ A ha hi)
    (independent β ν hc hθ) (by
      intro B D he
      obtain ⟨z,_,hz⟩ := B.val.simultaneous D.val ν μ A ha hi B.property.1 D.property.1
        D.property.2 (Classical.choice he)
      exact ⟨z,hz⟩)
  exact ⟨h.choose,fun B hb hB => h.choose_spec ⟨B,hb,hB⟩⟩

variable {β ν μ A ha hi}

/-- The action on the character span is independent of all choices of extension
of the linear map to the ambient distribution space. -/
theorem eqOn_span (L D : Selector.{a,b,u,v,w,r} β ν μ A ha hi) :
    Set.EqOn L.eval D.eval (Submodule.span ℂ
      {d | ∃ (B : TensorPiece.{a,b,u,v,w} α β) (hb : IsAdmissible B.ρ),
        B.ρ.IsIrreducible ∧ d = B.total ν hb} : Submodule ℂ (Distribution (H × K))) := by
  apply LinearMap.eqOn_span'
  rintro _ ⟨B,hb,hir,rfl⟩
  exact (L.apply_total B hb hir).trans (D.apply_total B hb hir).symm

theorem apply_sum (L : Selector.{a,b,u,v,w,r} β ν μ A ha hi) {I : Type h} [Fintype I]
    (B : I → TensorPiece.{a,b,u,v,w} α β) (hb : ∀ i, IsAdmissible (B i).ρ)
    (hir : ∀ i, (B i).ρ.IsIrreducible) :
    L.eval (∑ i, (B i).total ν (hb i)) = ∑ i, (B i).character μ A ha hi := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => L.apply_total (B i) (hb i) (hir i)

/-- Two decompositions of the same twisted character yield equal selected sums. -/
theorem sum_eq_of_total_eq (L : Selector.{a,b,u,v,w,r} β ν μ A ha hi)
    {I J : Type*} [Fintype I] [Fintype J]
    (B : I → TensorPiece.{a,b,u,v,w} α β) (hb : ∀ i, IsAdmissible (B i).ρ)
    (hir : ∀ i, (B i).ρ.IsIrreducible)
    (C : J → TensorPiece.{a,b,u,v,w} α β) (hc : ∀ j, IsAdmissible (C j).ρ)
    (hjr : ∀ j, (C j).ρ.IsIrreducible)
    (he : ∑ i, (B i).total ν (hb i) = ∑ j, (C j).total ν (hc j)) :
    ∑ i, (B i).character μ A ha hi = ∑ j, (C j).character μ A ha hi := by
  rw [← L.apply_sum B hb hir, ← L.apply_sum C hc hjr, he]

end Selector
end Langlands.Endoscopy.ECR
