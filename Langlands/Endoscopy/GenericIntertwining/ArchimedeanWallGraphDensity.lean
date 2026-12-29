import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallGraphTransfer
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRelativeDensity

/-! # Normalization from the relative density via a principal graph -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean ArchimedeanFactors Wall WeylLift WeylLift.CompactLabel
open Langlands.LinearLieGroup _root_.MeasureTheory Filter Module RefinementComparison
open scoped _root_.Topology NNReal

universe u v b d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q}
  {A : ParabolicPair P.zeroLevi} {B : ParabolicPair Q.zeroLevi}
  {W : WeylLift (P.refinement A) (Q.refinement B)}


variable {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup} {x : A.ComplexDual}
  {H : P.splitPart} {D : WallSpectrum}

namespace GraphComparison.Calculation

variable [MeasurableSpace w.domain] [BorelSpace w.domain]
  {μ : Measure w.domain} [IsFiniteMeasureOnCompacts μ] {p : ℂ → P.ComplexDual}
  [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain]
  [MeasurableSpace W.domain] [BorelSpace W.domain]
  [MeasurableSpace W.inverseLift.domain] [BorelSpace W.inverseLift.domain]
  {η : Measure w.inverseLift.domain} {ξ : Measure W.domain} {ζ : Measure W.inverseLift.domain}
  [IsFiniteMeasureOnCompacts η] [IsFiniteMeasureOnCompacts ξ] [IsFiniteMeasureOnCompacts ζ]
  {f : ℂ → ℂ}

set_option maxHeartbeats 1200000 in
/-- Compare both original continuations with one pair of refined products. -/
def ofConePair (C : GraphComparison w W σ τ x)
    (J : w.Continuation σ μ) (K : w.inverseLift.Continuation (w.act σ) η)
    (hl : CommonLine J K H p) {α : Module.Dual ℝ P.splitPart}
    (hα : α ∈ P.positiveRoots) (hd : P.IsTraceDual α H) (hi : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α)
    (hinner : R.ad w.rep⁻¹ (B.regularElement : 𝔸) = (A.regularElement : 𝔸))
    (q : w.Projection W) (q' : w.inverseLift.Projection W.inverseLift)
    (hμ : w.MeasureLaw μ) (hη : w.inverseLift.MeasureLaw η)
    (hξ : W.MeasureLaw ξ) (hζ : W.inverseLift.MeasureLaw ζ)
    (hq : MeasurePreserving q.push μ ξ) (hq' : MeasurePreserving q'.push η ζ)
    (F : W.ConePair ξ ζ (P.refinementCoefficient A τ) (W.act (P.refinementCoefficient A τ))
      (fun z => P.parabolicRefinementParameter A x (p z))
      (fun z => W.parameter (P.parabolicRefinementParameter A x (p z))) f)
    (hf : f =ᶠ[𝓝[≠] 0] D.density) : Calculation w W σ τ μ η ξ ζ D H := by
  have hp := PositiveSlope.wall hα hd hi hl.eval
  have hr := hp.refinement q.rep hinner x
  refine ⟨x, C, J, K, p, hl, F.A, F.opposite, ?_, ?_, f, ?_, hf⟩
  · exact q.coneComparison hμ hξ hq J F.forward (Homeomorph.refl ℂ) hp hr
  · exact q'.coneComparison hη hζ hq' K F.opposite_integral (Homeomorph.neg ℂ) hp.reverse hr.reverse
  · rw [F.returning_opposite]
    exact F.density

end GraphComparison.Calculation

private local instance (w : WeylLift P Q) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.domain := ⟨rfl⟩

variable {E : RootSpectrum (P.refinement A)} {M : RootBases (P.refinement A)} {k : ℝ≥0}
  {α : Dual ℝ P.splitPart}

open private RefinementComparison.Calculation.sFinite_root from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRefinedTests

set_option maxHeartbeats 2000000 in
theorem GraphComparison.normalize (C : GraphComparison w W σ τ x)
    (hw : w.rep = 1) (hW : W.rep = w.rep)
    (hinner : R.ad w.rep⁻¹ (B.regularElement : 𝔸) = (A.regularElement : 𝔸))
    (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (htu : τ.IsUnitary)
    (hα : α ∈ P.positiveRoots) (hd : P.IsTraceDual α H) (hn : w.inversions.Nonempty)
    (hl : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α) (hk : k ≠ 0) (hc : M.CartanPaired)
    (hD : RefinedDensity W τ x (M.rootVolume k W W)
      (M.rootVolume k (unitLift (P.refinement A)) W.inverseLift) D H) :
    HasNormalization w σ (M.outer.rootVolume k w w) (M.outer.rootVolume k (unitLift P) w.inverseLift) D H hu := by
  let c := unitLift (P.refinement A)
  have hs : P.splitPart ≤ (P.refinement A).splitPart := by rw [P.refinement_splitPart]; exact le_sup_right
  obtain ⟨hμ, fμ⟩ := M.outer.rootVolume_laws hk w w
  obtain ⟨hη, fη⟩ := M.outer.rootVolume_laws hk (unitLift P) w.inverseLift
  obtain ⟨hξ, fξ⟩ := M.rootVolume_laws hk W W
  obtain ⟨hζ, fζ⟩ := M.rootVolume_laws hk c W.inverseLift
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
  have hq := projection_preserving hW hinner M hs k w W hW
  have hq' := projection_preserving hW' (inverse_inner hinner) M hs k (unitLift P) c rfl
  let L := Calculation.ofConePair C J K ht hα hd hl hinner (projection hW) (projection hW')
    hμ hη hξ hζ hq hq' F hf
  obtain ⟨_,_,j,j',hT⟩ := exists_refinements hw hd hn hl
  have hadm := P.zeroLevi.isAdmissible_of_isIrreducible_isUnitary σ hi hu
  have := RefinementComparison.Calculation.sFinite_root M.outer k w w
  have := RefinementComparison.Calculation.sFinite_root M.outer k (unitLift P) w.inverseLift
  exact M.outer.normalize_of_tests k (unitLift P) w j j' hw hk rfl hw (M.cartanPaired_coarsen hs hc)
    hu hadm hH hT hd hl (L.tests (hw.symm ▸ R.maximalCompact.one_mem) hu hadm htu)

set_option maxHeartbeats 1800000 in
/-- Reduce the original wall to tests for the smaller inducing datum and the scalar
identity of the relative root density. -/
theorem PrincipalGraph.normalize (a : PrincipalGraph P.zeroLevi σ (A.normalizedInduction τ x))
    (hw : w.rep = 1) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (htu : τ.IsUnitary) (hti : τ.IsIrreducible)
    (hα : α ∈ P.positiveRoots) (hd : P.IsTraceDual α H) (hn : w.inversions.Nonempty)
    (hl : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α) (hk : k ≠ 0) (hc : M.CartanPaired)
    (ht : E.TraceAxes) (tests : E.WallTests M k (P.refinementCoefficient A τ))
    (hf : E.relativeDensity w x H =ᶠ[𝓝[≠] 0] D.density) :
    HasNormalization w σ (M.outer.rootVolume k w w) (M.outer.rootVolume k (unitLift P) w.inverseLift) D H hu := by
  obtain ⟨B,W,hW,hinner,⟨C⟩⟩ := commonGraph hw a htu hti
  have hK : W.rep ∈ R.maximalCompact := (hW.trans hw).symm ▸ R.maximalCompact.one_mem
  rw [E.relativeDensity_eq hW hinner hK] at hf
  have hr : W = (unitLift (P.refinement A)).ratio W := by
    apply eq_of_rep
    change W.rep = W.rep * (1 : G)⁻¹
    rw [inv_one, mul_one]
  have hD := RefinedDensity.ofGallery (τ := τ) tests ht hk (refinement_unitary htu)
    (refinement_irreducible hti) rfl hr hW hinner hα hd hl hf
  exact C.normalize hw hW hinner hu hi htu hα hd hn hl hk hc hD

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
