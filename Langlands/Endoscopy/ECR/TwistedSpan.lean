import Langlands.Endoscopy.ECR.SeriesTrace
import Langlands.Endoscopy.ECR.SelectionTransport
import Langlands.BaseChange.TwistedCharacter.LinearIndependence

/-! # Finite twisted characters and linear maps on their span -/

noncomputable section
namespace Langlands.Endoscopy.ECR.TwistedExtension
open MeasureTheory HarmonicAnalysis BaseChange
universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (θ : MulAut G) (μ : Measure G)

/-- The space of finite complex linear combinations of twisted characters. -/
def traceSpan [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] : Submodule ℂ (Distribution G) :=
  Submodule.span ℂ (Set.range fun X : Fixed.{u,v} θ => X.trace μ)

variable {θ}

theorem Fixed.trace_mem [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] (X : Fixed.{u,v} θ) :
    X.trace μ ∈ traceSpan.{u,v} θ μ := Submodule.subset_span ⟨X,rfl⟩

theorem trace_mem [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {A : SmoothRep.{0,u,v} ℂ G}
    (T : TwistedExtension θ A.representation) (ha : A.IsAdmissible) (hf : A.HasFiniteLength) :
    twistedDistribution μ A.representation ha T.op.toLinearMap ∈ traceSpan.{u,v} θ μ := by
  obtain ⟨f,p,s⟩ := T.exists_series ha hf
  rw [s.twisted μ ha]
  exact Submodule.sum_mem _ fun i _ => (f.get i).trace_mem μ

namespace Fixed

/-- The underlying ordinary isomorphism class. The choice of extension can still change sign. -/
def sameRep (θ : MulAut G) : Setoid (Fixed.{u,v} θ) where
  r A B := Nonempty (A.rep.representation.Equiv B.rep.representation)
  iseqv := ⟨fun _ => ⟨Representation.Equiv.refl _⟩,fun e => ⟨e.some.symm⟩,
    fun e d => ⟨e.some.trans d.some⟩⟩

variable [μ.IsHaarMeasure] (hc : Continuous θ) (hθ : Function.Involutive θ)

include hc hθ in
theorem independent : LinearIndependent ℂ
    (fun q : Quotient (sameRep.{u,v} θ) => q.out.trace μ) := by
  classical
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s
  let A (i : s) := i.val.out
  have hn : Pairwise fun i j : s => ¬ Nonempty ((A i).rep.representation.Equiv
      (A j).rep.representation) := by
    intro i j h e
    exact h (Subtype.ext (i.val.out_eq.symm.trans ((Quotient.sound (s := sameRep θ) e).trans
      j.val.out_eq)))
  exact twistedDistribution_linearIndependent_of_iterate μ θ hc 2 (by decide) hθ
    (fun i => (A i).rep.representation) (fun i => (A i).adm) (fun i => (A i).simple) hn
    (fun i => (A i).twist.op.toLinearMap) (fun i g => LinearMap.ext ((A i).twist.intertwine g))
    (fun i => (A i).twist.op.injective)

variable {W : Type w} [AddCommGroup W] [Module ℂ W]

include hc hθ in
/-- A rule on irreducible extensions descends to a linear map on characters when scaling
under transport of the involution scales the output by the same factor. -/
theorem exists_linear (f : Fixed.{u,v} θ → W)
    (hf : ∀ (A B : Fixed.{u,v} θ) (e : A.rep.representation.Equiv B.rep.representation) (z : ℂ),
      (∀ v, e (A.twist.op v) = z • B.twist.op (e v)) → f A = z • f B) :
    ∃ L : Distribution G →ₗ[ℂ] W, ∀ A : Fixed.{u,v} θ, L (A.trace μ) = f A := by
  classical
  let Q := Quotient (sameRep.{u,v} θ)
  obtain ⟨R,hR⟩ := LinearMap.exists_leftInverse_of_injective _
    (linearIndependent_iff_ker.mp (independent.{u,v} μ hc hθ))
  let L := (Finsupp.linearCombination ℂ (fun q : Q => f q.out)).comp R
  have hw (q : Q) : L (q.out.trace μ) = f q.out := by
    have h := LinearMap.congr_fun hR (Finsupp.single q 1)
    simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, LinearMap.id_apply] at h
    rw [show L (q.out.trace μ) = _ from LinearMap.comp_apply _ _ _, h,
      Finsupp.linearCombination_single, one_smul]
  refine ⟨L,fun A => ?_⟩
  let q := Quotient.mk (sameRep θ) A
  have he : (sameRep θ) A q.out := (sameRep θ).symm (Quotient.mk_out A)
  let e := Classical.choice (show Nonempty (A.rep.representation.Equiv q.out.rep.representation) from he)
  obtain ⟨z,_,hz⟩ := A.twist.op_scale q.out.twist e q.out.adm q.out.simple
  have ht : A.trace μ = z • q.out.trace μ := A.twist.trace_scale q.out.twist e μ A.adm q.out.adm hz
  rw [ht,map_smul,hw,hf A q.out e z hz]

end Fixed
end Langlands.Endoscopy.ECR.TwistedExtension
