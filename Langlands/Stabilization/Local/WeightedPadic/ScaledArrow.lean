import Langlands.Stabilization.Local.WeightedPadic.ChamberScale
import Langlands.Stabilization.Local.WeightedPadic.ReturnRatioProof
import Langlands.Stabilization.Local.WeightedPadic.BoundedRemovalProof

/-! # Removing poles of a scaled standard arrow -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open WeightedReal.RegularWeight TwistPolynomial
open scoped Endoscopy.SimultaneousTransfer.PointInstances ComplexTwist
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v r

namespace RationalChambers
open ChamberScalar
open private continuous_fraction from Langlands.Stabilization.Local.WeightedPadic.ChamberWallProof


variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {L : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {e : Weighted.HeightImage M.α ≃+ Λ}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {a : Submodule ℝ B} {C : RationalChambers L e R a} {τ : TemperedOmega.{u} M}
  {N : OpenSubgroup (rationalPoints X.G)} {D : C.Block τ} {S : Set (RealTorus Λ)}
  {P Q : ↥(parabolics R a)}

/-- A uniform bound removes the line-supported poles after applying a
fixed linear map and multiplying by a product of phase polynomials. -/
theorem scaled_arrow [CharZero F] (hl : FullLattice Λ) (hn : N.toSubgroup ≤ C.baseChart.L.chart.K)
    (ds : Dense S) {H K : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]
    {i : H →ₗ[ℂ] sections (C.chart P) e τ 0} {j : K →ₗ[ℂ] sections (C.chart Q) e τ 0}
    {J : RealTorus Λ → H →L[ℂ] K} (h : IsStandardFamily (C.chart P) (C.chart Q) e τ N S i j J)
    (T : (H →L[ℂ] K) →L[ℂ] (H →L[ℂ] K)) (g : B → Λ) (d : B → Polynomial ℂ) (I : Finset B)
    (hb : ∃ M : ℝ, ∀ s ∈ S, ‖scale g d I s • T (J s)‖ ≤ M) :
    PoleFreeOn S (fun s => scale g d I s • T (J s)) := by
  obtain ⟨hi,hj,m,A,hA,hr,he⟩ := h
  have cj : ContinuousOn J S := by
    have ca : ContinuousOn A.imaginary S := fun s hs =>
      (continuous_fraction A (hr hs)).continuousWithinAt
    exact ca.congr he
  have cf := (continuous_scale g d I).continuousOn.smul (T.continuous.comp_continuousOn cj)
  obtain ⟨p,q,hq,hp⟩ := rootDenominator standardComposition C τ hl N hn P Q i j hi hj m A hA
  obtain ⟨u,hu⟩ := (scale_finite g d I).smul ((FiniteExpansion.of_laurent p).map T.toLinearMap)
  refine boundedRemoval C.realize hl S _ ds cf hb (Q.val \ P.val) (restrictedRoot a) q u hq ?_
  intro s hs
  let z := ComplexTwist.unitary s
  have hd : laurent A.den (twistValues z) ≠ 0 := (hr hs).1
  have hJ : laurent A.num (twistValues z) = laurent A.den (twistValues z) • J s := by
    rw [he s hs]
    exact (smul_inv_smul₀ hd _).symm
  have heq : laurent p (twistValues z) =
      (∏ β ∈ Q.val \ P.val, laurent (q β) (twistValues z)) • J s := by
    apply smul_right_injective _ hd
    dsimp only
    rw [← hp z,hJ,smul_comm]
  change laurent u (twistValues z) = (∏ β ∈ Q.val \ P.val, laurent (q β) (twistValues z)) • _
  dsimp only at hu
  rw [← hu z,heq,map_smul,smul_comm]
  rfl

end RationalChambers
end Langlands.Stabilization.Local.WeightedPadic
