import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlagReturn
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitGeometry

/-! # Independent choices of inducing forms on the walls of a complete flag -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.Archimedean Langlands.GroupScheme.SplitExistence
  SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel SmoothModel.Component

universe u v b

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace SmoothModel

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {R : RealReductiveGroup 𝔸 G}
  {S T : ParabolicPair R} {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup}

/-- On a scalar coefficient space, a compact weight detected by one nonzero form
holds on the whole space. -/
theorem SplitCompact.changeForm {F : Type*} [RCLike F] {ι : SL2.G F →ₜ* G}
    {η : Fˣ → ℂˣ} {ℓ : σ.Space →L[ℂ] ℂ} (h : SplitCompact ι σ ℓ η)
    (hn : ℓ.toLinearMap ≠ 0) (hs : ∀ m, ∃ z : ℂ, σ.action m = z • ContinuousLinearMap.id ℂ _)
    (f : σ.Space →L[ℂ] ℂ) : SplitCompact ι σ f η := by
  obtain ⟨v,hv⟩ : ∃ v, ℓ v ≠ 0 := by
    by_contra! h0
    exact hn (LinearMap.ext h0)
  refine ⟨h.mem, fun x hx u => ?_⟩
  obtain ⟨z,hz⟩ := hs ⟨_,h.mem x hx⟩
  have e := h.eigen x hx v
  rw [hz, smul_apply, ContinuousLinearMap.id_apply, map_smul,
    smul_eq_mul] at e
  rw [hz, smul_apply, ContinuousLinearMap.id_apply, map_smul,
    smul_eq_mul, mul_right_cancel₀ hv e]

private theorem scalar_inner {P : ParabolicPair R} {Q : ParabolicPair P.zeroLevi}
    {ρ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup}
    (hs : ∀ m, ∃ z : ℂ, (P.refinementCoefficient Q ρ).action m = z • ContinuousLinearMap.id ℂ _) :
    ∀ m, ∃ z : ℂ, ρ.action m = z • ContinuousLinearMap.id ℂ _ := by
  intro m
  obtain ⟨n,rfl⟩ := (P.refinementZeroLeviEquiv Q).symm.surjective m
  exact hs n

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
  {w : WeylLift S T} {ω : Module.Dual ℂ σ.Space} {i j : JacquetCell U} {L : ArchimedeanFactors.WallSpectrum}
  {H : S.splitPart}

theorem SplitWallChart.changeForm (s : SplitWallChart R χ w σ ω i j L H) (hn : ω ≠ 0)
    (hs : ∀ m, ∃ z : ℂ, σ.action m = z • ContinuousLinearMap.id ℂ _) (f : σ.Space →L[ℂ] ℂ) :
    SplitWallChart R χ w σ f.toLinearMap i j L H := by
  cases s with
  | real p hw d hd h a c hc ha hcell =>
    exact .real p hw d hd (h.changeForm hn (scalar_inner hs) f) a c hc ha hcell
  | complex p hw d hd h a c hc ha hcell =>
    exact .complex p hw d hd (h.changeForm hn (scalar_inner hs) f) a c hc ha hcell

/-- The detecting form may vary from wall to wall. -/
structure RootSpectrum.FlagCharts (D : RootSpectrum S)
    (σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup) (cells : CompactLabel S → JacquetCell U)
    (χ : U →* ℂˣ) : Prop where
  generic : ∀ i, ∃ F, GenericCell F i.pair (cells i) χ
  translations : ∀ i j, (labeling S).pos i = (labeling S).pos j → TranslatedCells i j (cells i) (cells j)
  steps : ∀ (X Y : S.splitPart) α, α ∈ (labeling S).pos (chamber X) →
    RootArrangement.Wall ((labeling S).pos (chamber X)) α →
    (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α →
    ∃ l n : CompactLabel S, (labeling S).pos (chamber X) = (labeling S).pos l ∧
      (labeling S).pos (chamber Y) = (labeling S).pos n ∧
      ∃ ω : Module.Dual ℂ σ.Space, ω ≠ 0 ∧
        SplitWallChart R χ (l.lift.ratio n.lift) (l.lift.act σ) ω (cells l) (cells n)
          (D.blocks α) (D.axisAt l α)

theorem RootSpectrum.SplitGeometry.flagCharts {D : RootSpectrum S} {cells : CompactLabel S → JacquetCell U}
    (s : D.SplitGeometry σ cells χ ω) (hn : ω ≠ 0) : D.FlagCharts σ cells χ := by
  refine ⟨s.generic,s.translations,?_⟩
  intro X Y α ha hw he
  obtain ⟨l,n,hl,hn',h⟩ := s.steps X Y α ha hw he
  exact ⟨l,n,hl,hn',ω,hn,h⟩

end SmoothModel

namespace ClassicalForm.FlagPair

variable {N : ℕ} {K : Type u} [RCLike K] [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) K)]
  {R : RealReductiveGroup (Matrix (Fin N) (Fin N) K) G} {lab : Fin N → ℤ}
  (P : FlagPair R lab) (hl : Function.Injective lab) {π : HilbertRepresentation.{v,b} P.pair.leviSubgroup}
  (hi : (onZero π).IsIrreducible) (hu : (onZero π).IsUnitary)

include hl hi hu

theorem scalar (m : P.pair.leviSubgroup) : ∃ z : ℂ, π.action m = z • ContinuousLinearMap.id ℂ _ :=
  exists_eq_scalar_of_unitary_commute (onZero π).action hu hi (π.action m)
    (fun n => (P.levi_commute hl m ⟨n,n.property.1⟩).map π.action)

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
  {D : RootSpectrum P.pair} {cells : CompactLabel P.pair → JacquetCell U}

theorem geometry (s : D.FlagCharts (onZero π) cells χ) (ℓ : π.Space →L[ℂ] ℂ) :
    D.SplitGeometry (onZero π) cells χ ℓ.toLinearMap := by
  refine ⟨P.minimal_of_injective hl,s.generic,s.translations,?_⟩
  intro X Y α ha hw he
  obtain ⟨l,n,h₁,h₂,ω,hn,h⟩ := s.steps X Y α ha hw he
  refine ⟨l,n,h₁,h₂,h.changeForm hn (fun m => ?_) ℓ⟩
  exact P.scalar hl hi hu ⟨_,(l.lift.levi m).property.1⟩

end ClassicalForm.FlagPair
end Langlands.Endoscopy.GenericIntertwining
