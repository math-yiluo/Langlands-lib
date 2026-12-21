import Langlands.Covering.KazhdanPatterson.KPFibreTraceSeries
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Trace series from normalized compact induction on an affine slice -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open scoped Classical NNReal InnerProductSpace Matrix.Norms.Operator
open MeasureTheory NumberField

namespace Langlands.KazhdanPatterson
open Langlands.GeneralLinear Langlands.Global Langlands.Analysis Langlands.Global.ArchimedeanGL
open Langlands.TraceFormula Langlands.TraceFormula.RestrictedTensor
open Langlands.TraceFormula.ArchimedeanUnitary

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
  {D : Type*} [Group D] [TopologicalSpace D]

/-- The inducing action at infinity before twisting, the family at the finite
places and smoothing on the fixed part of the inducing representation. -/
structure KPCompactInducingData (K : Type) [Field K] [NumberField K] {r : ℕ} (B : BlockShape (r+1))
    [MeasurableSpace (InfiniteAdelicGL K (r+1))]
    (U : Subgroup D) (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] where
  ρ : B.parabolic (InfiniteAdeles K) →* F →L[ℂ] F
  σ : (Fin B.length → ℝ) → D →* F →L[ℂ] F
  comm : ∀ a p d, ρ p ∘L σ a d = σ a d ∘L ρ p
  norm : ∀ p w, ‖ρ p w‖ = ‖w‖
  joint : Continuous fun x : B.parabolic (InfiniteAdeles K) × F => ρ x.1 x.2
  scalar : ∀ t, ρ (kpInfiniteBlockSection K B t) = 1
  isometry : ∀ a d z, ‖σ a d z‖ = ‖z‖
  continuous : Continuous fun x : ((Fin B.length → ℝ) × D) × F => σ x.1.1 x.1.2 x.2
  level : ∀ a (u : U), σ a u = σ 0 u
  smooth : FiniteDimensional ℂ (fixedSubspace ((σ 0).comp U.subtype)) ∨
    ∀ η : Measure (MonoidHom.ker (kpInfiniteBlockHeight K B)), η.IsHaarMeasure →
      IsKPFibreSmoothing η (kpInductionFibreCoordinates (kpInfiniteBlockKernel K B))
        (fun z => kpLevelFibreAction K B ρ σ comm U z.val)

namespace KPCompactInducingData
variable {B : BlockShape (r+1)} {U : Subgroup D}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (I : KPCompactInducingData K B U F)
  (ν : Measure (standardInfiniteCompact K (r+1))) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (m : Measure (InfiniteAdelicGL K (r+1))) [m.IsHaarMeasure]

private local instance : SecondCountableTopology (InfiniteAdelicGL K (r+1)) :=
  infiniteGL_secondCountableTopology K (r+1)
private local instance : CompactSpace (standardInfiniteCompact K (r+1)) :=
  isCompact_iff_compactSpace.mp (isCompact_standardInfiniteCompact K (r+1))

local notation "H" => kpCompactBlockSpace K B ν I.ρ
local notation "A" => Fin B.length → ℝ
local notation "T" => kpCompactFiniteAction K B ν I.ρ I.σ I.comm

omit [CompleteSpace F] in
private theorem countableSections {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]
    [TopologicalSpace.SeparableSpace F] (Y : Submodule ℂ (Lp F 2 μ)) : SecondCountableTopology Y := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology (Lp F 2 μ) := by infer_instance
  exact inferInstanceAs (SecondCountableTopology (Y : Set (Lp F 2 μ)))

omit [CompleteSpace F] in
/-- Separability of the inducing space suffices for second countability of the model. -/
theorem secondCountable [TopologicalSpace.SeparableSpace F] : SecondCountableTopology H := by
  have : SecondCountableTopology (standardInfiniteCompact K (r+1)) :=
    inferInstanceAs (SecondCountableTopology (standardInfiniteCompact K (r+1) : Set (InfiniteAdelicGL K (r+1))))
  exact countableSections ν H

variable [SecondCountableTopology D]

local notation "ex" => exists_kpRapidLevelAction K B ν I.ρ I.σ I.comm I.norm I.joint I.scalar
  I.isometry I.continuous U I.level m I.smooth

/-- One common realization for all affine slices and tests at the given level. -/
def rapid : KPRapidLevelAction m U (A) H := Classical.choose ex

theorem finite : (I.rapid ν m).τ = T := (Classical.choose_spec ex).1

theorem orbits : HasKPNormalizedBlockOrbits K B ν (kpLevelFibreAction K B I.ρ I.σ I.comm U)
    (I.rapid ν m).π (I.rapid ν m).τ U (fixedFibreProjection ((I.σ 0).comp U.subtype) ν H) :=
  (Classical.choose_spec ex).2

theorem values (a : A) (d : D) (w : H) :
    ((I.rapid ν m).τ a d w).val =ᵐ[ν] fun k => I.σ a d (w.val k) := by
  rw [I.finite]
  exact compactFibreAction_ae ν (kpBlockCompactAction K B I.ρ) (I.σ a)
    (fun d k => (I.comm a (Subgroup.inclusion inf_le_left k) d).symm) d w

variable [MeasurableSpace D] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] {J : Type}

/-- Restrict all the shifts to one affine slice and use orthogonal fibre
summands for the diagonal blocks of the intertwined trace. -/
def series (η : Measure D) (μ : Measure E) (L : E →ₗ[ℝ] (A)) (hL : Function.Injective L) (a : A)
    (S : J → Submodule ℂ F) [∀ i, CompleteSpace (S i)] (ho : Pairwise fun i j => S i ⟂ S j)
    (hs : ∀ i x d, ∀ z ∈ S i, I.σ (a + L x) d z ∈ S i)
    (f : D → ℂ) (hf : Integrable f η) (hu : ∀ u : U, ∀ d, f (u.val * d) = f d)
    (g : SmoothCompactKernel K (r+1))
    (M : ∀ i, E → kpFibreSections H (S i) →L[ℂ] kpFibreSections H (S i))
    (hm : ∀ i y z, AEStronglyMeasurable (fun x => ⟪y,M i x z⟫_ℂ) μ)
    (hb : IsKPPolynomialFamily μ (fun i => kpFibreSections H (S i)) M) :
    KPFibreTraceSeries m η U μ H S where
  R := (I.rapid ν m).affine L hL a
  σ x := I.σ (a + L x)
  isometry x := I.isometry (a + L x)
  values x := I.values ν m (a + L x)
  stable := hs
  ortho := ho
  f := f
  integrable := hf
  level := hu
  a := g
  B := M
  weak := hm
  bound := hb

end KPCompactInducingData
end Langlands.KazhdanPatterson
