import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallConeComparison
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallProjectionVolume
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanIrreducibleContinuation

/-! # Descent of a refined density calculation to normalized wall operators -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean Langlands.LinearLieGroup ArchimedeanFactors Wall WeylLift
open _root_.MeasureTheory _root_.MeasureTheory.Measure Filter
open scoped _root_.Topology NNReal

universe u v b d e

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S T : ParabolicPair R} {w : WeylLift P Q}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}

section

private local instance (w : WeylLift P Q) : MeasurableSpace w.reverseSpace := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.reverseSpace := ⟨rfl⟩
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

theorem RootBases.rootVolume_laws (M : RootBases S) {r : ℝ≥0} (hr : r ≠ 0)
    (b : WeylLift S Q) (w : WeylLift P Q) [MeasurableSpace w.domain] [BorelSpace w.domain] :
    w.MeasureLaw (M.rootVolume r b w) ∧ IsFiniteMeasureOnCompacts (M.rootVolume r b w) := by
  have : IsAddHaarMeasure (r ^ Module.finrank ℝ w.reverseSpace • (M.inversionBasis b w).addHaar) :=
    IsAddHaarMeasure.nnreal_smul _ (pow_ne_zero _ hr)
  rw [RootBases.rootVolume]
  exact ⟨w.measureLaw_expDomain _, w.finite_map_expDomain _⟩

end

namespace RefinementComparison

variable {A : ParabolicPair P.zeroLevi} {B : ParabolicPair Q.zeroLevi}
  {W : WeylLift (P.refinement A) (Q.refinement B)}
  {τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup} {υ : HilbertRepresentation.{v,e} B.zeroLeviSubgroup}
  {H : P.splitPart} {D : WallSpectrum} {x : A.ComplexDual} {y : B.ComplexDual}

/-- At a fixed inner exponent, calculate the refined integral pair on each
curve parametrized by its value at the wall direction. -/
def RefinedDensity (W : WeylLift (P.refinement A) (Q.refinement B))
    [MeasurableSpace W.domain] [MeasurableSpace W.inverseLift.domain]
    (τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup) (x : A.ComplexDual)
    (ξ : Measure W.domain) (ζ : Measure W.inverseLift.domain) (D : WallSpectrum) (H : P.splitPart) : Prop :=
  ∀ p : ℂ → P.ComplexDual, (∀ z, p z H = z) → ∃ f : ℂ → ℂ,
    Nonempty (W.ConePair ξ ζ (P.refinementCoefficient A τ) (W.act (P.refinementCoefficient A τ))
      (fun z => P.parabolicRefinementParameter A x (p z))
      (fun z => W.parameter (P.parabolicRefinementParameter A x (p z))) f) ∧ f =ᶠ[𝓝[≠] 0] D.density

variable [MeasurableSpace w.domain] [BorelSpace w.domain]
  [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain]
  [MeasurableSpace W.domain] [BorelSpace W.domain]
  [MeasurableSpace W.inverseLift.domain] [BorelSpace W.inverseLift.domain]

set_option maxHeartbeats 1800000 in
theorem normalize (C : RefinementComparison w W σ τ υ x y)
    {M : RootBases T} {r : ℝ≥0} (hs : S.splitPart ≤ T.splitPart)
    {a : WeylLift S P} {b' : WeylLift S Q}
    {c : WeylLift T (P.refinement A)} {d' : WeylLift T (Q.refinement B)}
    (hr : r ≠ 0) (hc : M.CartanPaired) (ha : a.rep = 1) (hb : b'.rep = 1)
    (hc' : c.rep = a.rep) (hd' : d'.rep = b'.rep) (hw : w.rep = 1) (hW : W.rep = w.rep)
    (hinner : R.ad w.rep⁻¹ (B.regularElement : 𝔸) = (A.regularElement : 𝔸))
    (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hτ : τ.IsUnitary)
    {α : Module.Dual ℝ P.splitPart} (hα : α ∈ P.positiveRoots) (hd : P.IsTraceDual α H)
    (hn : w.inversions.Nonempty) (hl : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α)
    (hD : RefinedDensity W τ x (M.rootVolume r d' W) (M.rootVolume r c W.inverseLift) D H) :
    HasNormalization w σ ((M.coarsen hs).rootVolume r b' w)
      ((M.coarsen hs).rootVolume r a w.inverseLift) D H hu := by
  obtain ⟨hμ, fμ⟩ := (M.coarsen hs).rootVolume_laws hr b' w
  obtain ⟨hη, fη⟩ := (M.coarsen hs).rootVolume_laws hr a w.inverseLift
  obtain ⟨hξ, fξ⟩ := M.rootVolume_laws hr d' W
  obtain ⟨hζ, fζ⟩ := M.rootVolume_laws hr c W.inverseLift
  let J := w.continuationOfIrreducible hi hu hμ w.hasOppositeRepresentatives
  let K := w.inverseLift.continuationOfIrreducible (w.act_isIrreducible hi)
    (fun g => hu (w.levi g)) hη w.inverseLift.hasOppositeRepresentatives
  have hH : H ≠ 0 := by
    intro he
    apply hα.1.1
    ext Y
    rw [← hd Y, he, Submodule.coe_zero]
    simp [traceForm]
  obtain ⟨t, ht⟩ := exists_commonLine J K hH
  obtain ⟨f, ⟨F⟩, hf⟩ := hD _ ht.eval
  have hW' : W.inverseLift.rep = w.inverseLift.rep := congrArg Inv.inv hW
  have hq := projection_preserving hW hinner M hs r b' d' hd'
  have hq' := projection_preserving hW' (inverse_inner hinner) M hs r a c hc'
  let L := Calculation.ofConePair C J K ht hα hd hl hinner (projection hW) (projection hW')
    hμ hη hξ hζ hq hq' F hf
  exact L.normalize hr ha hb (M.cartanPaired_coarsen hs hc) hw hi hu hτ hd hn hl

end RefinementComparison
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
