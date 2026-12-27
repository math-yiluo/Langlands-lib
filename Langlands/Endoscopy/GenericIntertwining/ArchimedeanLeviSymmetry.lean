import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChartCoordinates
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCompactApplication

/-! # Split Whittaker comparison from symmetry of the inducing representation -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Langlands.Shimura Module
open scoped NNReal

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S T : ParabolicPair R} {τ : G ≃* G} {s : AlgebraInvolution ℝ 𝔸}

namespace Langlands.RealReductive.ParabolicPair.InverseTwist

variable {θ : S.splitPart ≃ₗ[ℝ] T.splitPart} (h : InverseTwist τ s θ)

include h

theorem twice (g : G) : τ (τ g) = g := by
  apply R.toUnits_injective
  rw [h.units, h.units, s.units_inv, s.units_units, inv_inv]

theorem embedding : Topology.IsEmbedding τ := by
  let e : G ≃ₜ G := ⟨⟨τ,τ,h.twice,h.twice⟩,h.continuous,h.continuous⟩
  exact e.isEmbedding

theorem mapDirection_mem {α : Dual ℝ S.splitPart} (ha : α ∈ S.rootDirections.roots) :
    S.mapDirection T θ α ∈ T.rootDirections.roots := by
  obtain ⟨β,hβ,rfl⟩ := ha
  exact ⟨_, (h.root_iff β).mpr hβ, (mapDirection_rootRay _ hβ).symm⟩

end Langlands.RealReductive.ParabolicPair.InverseTwist

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open WeylLift WeylLift.CompactLabel Component

variable {π : HilbertRepresentation.{v,b} S.leviSubgroup} {ℓ : π.Space →L[ℂ] ℂ}
  {t : S.ComplexDual} {j : CompactLabel S} {D : RootSpectrum S}

/-- A functional-preserving self-equivalence of the inducing representation for the
ordinary lift, or after an inverse twist into the target Levi. -/
inductive LeviSymmetry (π : HilbertRepresentation.{v,b} S.leviSubgroup)
    (ℓ : π.Space →L[ℂ] ℂ) : CompactLabel S → Prop where
  | ordinary (a : WeylLift S S) (hc : a.rep ∈ R.maximalCompact)
      (A : LeviReturn π (fun m => a.rep⁻¹ * m * a.rep) ℓ) :
      LeviSymmetry π ℓ ⟨S,a,hc⟩
  | twisted {j : CompactLabel S} {τ : G ≃* G} {s : AlgebraInvolution ℝ 𝔸}
      {θ : S.splitPart ≃ₗ[ℝ] j.pair.splitPart} (hτ : ParabolicPair.InverseTwist τ s θ)
      (A : LeviReturn π (fun m => j.lift.rep⁻¹ * τ m * j.lift.rep) ℓ) :
      LeviSymmetry π ℓ j

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
  {q : Dual ℝ S.splitPart → ℝ≥0} {B : RootBases S} {r : ℝ≥0} {cells : CompactLabel S → JacquetCell U}

set_option maxHeartbeats 750000 in
theorem LeviSymmetry.compactReturn (h : LeviSymmetry π ℓ j)
    (w : D.SplitWalls q B r (onZero π) cells χ ℓ.toLinearMap) : D.CompactReturn π ℓ j := by
  cases h with
  | ordinary a hc A =>
    have hg (m : S.zeroLeviSubgroup) : (a.levi m : G) = MulAut.conj a.rep⁻¹ (m : G) := by
      rw [a.conjM, MulAut.conj_apply, inv_inv]
    obtain ⟨C,hC⟩ := w.match_coordinates (γ := a.levi) (RootImages.conj a.rep⁻¹) hg
      (S.mapDirection S a.split) (fun _ hα => ((pullRay_bijOn a).mapsTo hα).1)
      (ParabolicPair.mapDirection_neg _) (fun _ => a.rayExp_image)
    exact .ordinary a hc A C hC
  | @twisted j τ s θ hτ A =>
    let δ := τ.trans (MulAut.conj j.lift.rep⁻¹)
    have hd : Topology.IsEmbedding δ := (RootImages.conj j.lift.rep⁻¹).comp hτ.embedding
    have hg (m : S.zeroLeviSubgroup) : (j.lift.levi (hτ.zeroMap m) : G) = δ m := by
      rw [j.lift.conjM]
      change j.lift.rep⁻¹ * τ m * j.lift.rep = j.lift.rep⁻¹ * τ m * (j.lift.rep⁻¹)⁻¹
      rw [inv_inv]
    let e := j.pair.mapDirection S j.lift.split ∘ S.mapDirection j.pair θ
    have hb := (pullRay_bijOn j.lift).comp
      (bijOn_mapDirection (unitLift S) (unitLift j.pair) θ hτ.positive_iff)
    have hi (α : Dual ℝ S.splitPart) (hα : α ∈ S.rootDirections.roots) :
        δ '' S.rayExp α = S.rayExp (e α) := by
      change (fun x => MulAut.conj j.lift.rep⁻¹ (τ x)) '' S.rayExp α = _
      rw [← Set.image_image, hτ.rayExp_image hα, j.lift.rayExp_image (hτ.mapDirection_mem hα)]
      rfl
    have hn (α) : e (-α) = -e α := by
      simp only [e, Function.comp_apply, ParabolicPair.mapDirection_neg]
    obtain ⟨C,hC⟩ := w.match_coordinates (γ := j.lift.levi ∘ hτ.zeroMap) hd hg e
      (fun _ hα => (hb.mapsTo hα).1) hn hi
    exact .twisted hτ A C hC

namespace RootSpectrum.SplitPresentation

variable (p : D.SplitPresentation q B r (onZero π) cells χ ℓ)

include p

theorem stable_of_symmetry (hπ : SplitAction π t) (hr : LeviSymmetry π ℓ j) :
    D.StableAt (baseLabel S) j t := p.stable hπ (hr.compactReturn p.walls)

open _root_.MeasureTheory

private local instance (w : WeylLift S T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift S T) : BorelSpace w.domain := ⟨rfl⟩

variable [MeasurableSpace S.zeroLevi.zeroGroup] [BorelSpace S.zeroLevi.zeroGroup]
  {μ : Measure S.zeroLevi.zeroGroup} {k : Dual ℝ S.splitPart → ℂˣ}
  {x : S.ComplexDual} {N : j.lift.MeromorphicFamily (onZero π) x}
  {Ω : ∀ z, Whittaker.functionals U χ (Ind S (onZero π) z)}
  {Ω' : ∀ z, Whittaker.functionals U χ (Ind j.pair (j.lift.act (onZero π)) z)}

theorem comparison_of_symmetry (h : CuspidalJacquetExistence.{u,v,b}) (d : InducingDatum π t μ)
    (hr : LeviSymmetry π ℓ j)
    (hq : ∀ α ∈ (labeling S).crossings (baseLabel S) j, ((q α : ℝ) : ℂ) = (k α : ℂ)) :
    j.lift.IntegralComparison (onZero π) t (B.labelMeasure r j) (D.pinnedProduct k j) 1
      (cells (baseLabel S)) (cells j) χ ℓ.toLinearMap :=
  p.comparison h d.imaginary (p.stable_of_symmetry d.scalar hr) hq

theorem whittaker_of_symmetry (h : CuspidalJacquetExistence.{u,v,b}) (d : InducingDatum π t μ)
    (hr : LeviSymmetry π ℓ j)
    (hq : ∀ α ∈ (labeling S).crossings (baseLabel S) j, ((q α : ℝ) : ℂ) = (k α : ℂ))
    (hn : N.ByIntegral (B.labelMeasure r j) (D.pinnedProduct k j))
    (e : EntireJacquet (cells (baseLabel S)) χ (onZero π) ℓ.toLinearMap Ω)
    (e' : EntireJacquet (cells j) χ (j.lift.act (onZero π)) ℓ.toLinearMap Ω') :
    j.lift.WhittakerEquation (onZero π) t (N.op t) (Ω t) (Ω' (j.lift.parameter t)) :=
  p.whittaker_of_return h d (hr.compactReturn p.walls) hq hn e e'

theorem exceptional_of_symmetry (h : CuspidalJacquetExistence.{u,v,b}) (d : InducingDatum π t μ)
    (hr : LeviSymmetry π ℓ j)
    (hq : ∀ α ∈ (labeling S).crossings (baseLabel S) j, ((q α : ℝ) : ℂ) = (k α : ℂ))
    (hn : N.ByIntegral (B.labelMeasure r j) (D.pinnedProduct k j))
    {ε : CompactLabel S} (he : (labeling S).pos (baseLabel S) = (labeling S).pos ε)
    (hε : ε.lift.Carries) {L} (e : EntireJacquet (cells ε) χ (ε.lift.act (onZero π)) ℓ.toLinearMap L)
    (e' : EntireJacquet (cells j) χ (j.lift.act (onZero π)) ℓ.toLinearMap Ω') :
    j.lift.ExceptionalEquation (onZero π) t ε.lift hε (N.op t)
      (L (ε.lift.parameter t)) (Ω' (j.lift.parameter t)) :=
  p.exceptional_of_return h d (hr.compactReturn p.walls) hq hn he hε e e'

end RootSpectrum.SplitPresentation
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
