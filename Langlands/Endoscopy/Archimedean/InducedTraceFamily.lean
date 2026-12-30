import Langlands.Endoscopy.Archimedean.LeviInducedCharacter
import Langlands.Endoscopy.Archimedean.OmegaTraceContinuity
import Langlands.Endoscopy.Archimedean.PaleyWienerQuotient

/-! # The family of induced traces before holomorphic continuation -/

noncomputable section
open MeasureTheory Langlands.RealReductive
open scoped NNReal Topology

namespace Langlands.Endoscopy.Archimedean

open OmegaRepresentation PW.Levi CompactTransfer
open Langlands.Stabilization.Local.WeightedReal (AxisPoint)

universe u v w d k y l

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {X : Type v}

/-- A choice of inducing data on a single Levi, including the models at
the normalized elliptic representatives and the height used for twisting. -/
structure LeviTraceData (R : RealReductiveGroup 𝔸 G) (B : TwistedSpace G X)
    (ω : G →* ℂ) (J : Type k) where
  S : LeviSection.{u,w,d,k,y} R ω J
  embed : S.Y → X
  parabolic : IsTwistedParabolic S.P B S.twist embed
  inner : S.P.leviGroup.IsInnerType
  dim : ℕ
  height : Height S.twist dim
  model : ∀ j, EllipticRealization S.P₀ S.θ (S.sectionData.rep j).val
  size : EllipticZero.{u,y,w,d} S.P₀ S.twist (ω.comp S.P.leviSubgroup.subtype) → ℝ≥0

namespace LeviTraceData

variable {R : RealReductiveGroup 𝔸 G} {B : TwistedSpace G X} {ω : G →* ℂ}
  {L : Type l} {J : L → Type k} (C : ∀ a, LeviTraceData.{u,v,w,d,k,y} R B ω (J a))

/-- Levi spaces indexed by the chosen representatives. -/
def data (a : L) : PW.Data (J a) :=
  (C a).S.sectionData.data (C a).size (C a).dim

/-- Each coordinate of the map is the distribution trace of the
corresponding normalized twisted induction. -/
def IsTraceFamily [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    (T : tests R B →ₗ[ℂ] (AxisPoint (data C) → ℂ)) : Prop :=
  ∀ a j (t : PW.imaginary (C a).dim),
    (C a).S.IsInducedCharacter B (C a).embed μ (C a).height ((C a).model j) t
      ((LinearMap.proj (⟨a, j, t⟩ : AxisPoint (data C))).comp T)

end LeviTraceData

/-- Assemble all imaginary twists. The finite support bound uses one
finite set of pairs for the chosen finite set of left compact types. -/
def InducedTraceFamilyStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
    ∀ {X : Type v} [TopologicalSpace X] (B : TwistedSpace G X) (hB : B.IsTopological)
      (δ : X) (ω : G →* ℂ), UnitaryCharacter ω →
    ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
      {L : Type l} [Finite L] {J : L → Type k}
      (C : ∀ a, LeviTraceData.{u,v,w,d,k,y} R B ω (J a)),
      let A := Tests.smooth R B hB δ
      let V := tests R B →ₗ[ℂ] (AxisPoint (LeviTraceData.data C) → ℂ)
      (∃! T : V, LeviTraceData.IsTraceFamily C μ T) ∧
      ∀ T : V, LeviTraceData.IsTraceFamily C μ T →
        (∀ γ x, Continuous[chartTopology R, _] (fun f => T (fromChart R B γ f) x)) ∧
        ∀ Ω : Finset A.Types, ∃ F : Finset (Σ a, J a), ∀ f : tests R B,
          f.val ∈ typeSum A.left ↑Ω → ∀ a j, (⟨a, j⟩ : Σ a, J a) ∉ F →
            ∀ t : PW.imaginary (C a).dim, T f ⟨a, j, t⟩ = 0

end Langlands.Endoscopy.Archimedean
