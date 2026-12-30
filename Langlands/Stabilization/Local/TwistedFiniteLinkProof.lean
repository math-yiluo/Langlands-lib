import Langlands.Stabilization.Local.TwistedFiniteLink
import Langlands.Stabilization.Local.OrbitalExtensionProof
import Langlands.Stabilization.Local.TwistedInvariantProof
import Langlands.Stabilization.Local.Weighted.LeviHeightProof

/-! # Projecting a finite set of stable parameters through the Levi rows -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted HarmonicAnalysis CompactSystem
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w

private theorem keep_component {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {V : Type*} [AddCommGroup V] {D : HeightChart G V} {J : Type*}
    (O : OrbitalChart D J) (s : Finset V) (a : V) (ha : a ∈ s) (q : O.almost.Q) :
    O.component a (O.ofCompact (∑ y ∈ s, O.component y q)) = O.component a q := by
  apply (orbitalQuotient O.compact).2
  intro i
  rw [O.eval_component, O.eval_component, O.eval_ofCompact, map_sum]
  by_cases h : O.ht i = a
  · rw [Finset.sum_eq_single_of_mem a ha]
    · simp [O.eval_component, HeightChart.point, h]
    · intro y _ hy
      simp [O.eval_component, HeightChart.point, h, Ne.symm hy]
  · simp [HeightChart.point, h]

theorem twistedFiniteLink : TwistedFiniteLinkStatement.{w} := by
  intro sp F _ _ _ _ _ M N _ _ G L D A P unit aligned
  have finite (y : A.param.T) :
      FiniteOrbits (rationalTwist M.α) (A.param.P.value ⁻¹' {y}) := by
    apply A.param.jordan.finiteOrbits (A.reps y)
    intro x hx
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  have orbitClosures := (sp (M := M)).1 A.param.P finite
  have hp : P.Presentation := ((sp (M := M)).2 P unit orbitClosures).2 aligned
  refine ⟨hp, ?_⟩
  intro S H B
  obtain ⟨I, hi, hu, point, ordinary, compact⟩ := twistedInvariant P hp B
  refine ⟨I, hi, hu, ?_⟩
  intro d Ω hd
  have hf : (A.param.P.value '' Ω).Finite := by
    obtain ⟨R, hR, cover⟩ := hd.1
    apply (hR.image A.param.P.value).subset
    rintro _ ⟨p, h, rfl⟩
    obtain ⟨r, hr, x, _, rfl⟩ := cover p h
    exact ⟨r, hr, (A.param.P.invariant x r).symm⟩
  refine ⟨hf, ?_⟩
  intro s hs eval
  have hc : closure Ω ⊆ A.param.P.value ⁻¹' (s : Set A.param.T) :=
    closure_minimal (fun p h => hs ⟨p, h, rfl⟩)
      (s.finite_toSet.isClosed.preimage A.param.P.continuous)
  have cut (g : N) (q : (sourceChart (G g)).almost.Q) : I g d q = eval g q := by
    let r := (sourceChart (G g)).ofCompact (A.restrictTo (L g) s q)
    change I g d q = I g d r
    have hspan := hp.1 d Ω hd
    clear hd eval
    induction hspan using Submodule.span_induction with
    | mem u h =>
      obtain ⟨p, h, rfl⟩ := h
      have hm : imageHeight L p g ∈ s.image (leviHeight (L g).L ∘ A.height) := by
        refine Finset.mem_image.mpr ⟨A.param.P.value p, hc h, ?_⟩
        exact (congrArg (leviHeight (L g).L) (A.factor p).symm).trans
          ((leviHeightLaws (L g).L).2.1 p)
      have e : (sourceChart (G g)).component (imageHeight L p g) r =
          (sourceChart (G g)).component (imageHeight L p g) q :=
        keep_component _ _ _ hm q
      rw [point p g q, point p g r, e]
    | zero => rw [map_zero]; rfl
    | add _ _ _ _ h h' =>
      rw [map_add]
      exact congrArg₂ (· + ·) h h'
    | smul c _ _ h =>
      rw [map_smul]
      exact congrArg (c • ·) h
  refine ⟨cut, ?_, ?_⟩
  · intro g f
    exact (ordinary d g f).trans (Finset.sum_congr rfl fun l _ => cut l _)
  · intro g x
    exact (compact d g x).trans (Finset.sum_congr rfl fun l _ => cut l _)

end Langlands.Stabilization.Local.Twisted
