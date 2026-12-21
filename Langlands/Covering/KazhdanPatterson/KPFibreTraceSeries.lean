import Langlands.Covering.KazhdanPatterson.KPFibreSections
import Langlands.Covering.KazhdanPatterson.KPCoverTwistSeries

/-! # Intertwined trace series for a family of fibre subspaces -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped InnerProductSpace

namespace Langlands.KazhdanPatterson
open Langlands.Analysis.OperatorIdeals Langlands.Global Langlands.Global.ArchimedeanGL

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
  [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  {E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
  {D : Type*} [Group D] [TopologicalSpace D] [MeasurableSpace D]
  {X : Type*} [MeasurableSpace X] {ν : Measure X}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {J : Type}

/-- A single polynomial growth estimate for all the subspace multipliers. -/
def IsKPPolynomialFamily {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (μ : Measure E) (W : J → Submodule ℂ Y) (B : ∀ i, E → W i →L[ℂ] W i) : Prop :=
  ∃ b p : ℝ, 0 ≤ b ∧ ∀ i, ∀ᵐ x ∂μ, ‖B i x‖ ≤ b * (1 + ‖x‖) ^ p

/-- A level test and multipliers on orthogonal summands of a common model.
The component of the action at finite places acts on values of sections. -/
structure KPFibreTraceSeries (m : Measure (InfiniteAdelicGL K (r+1))) [m.IsHaarMeasure]
    (η : Measure D) (U : Subgroup D) (μ : Measure E)
    (H : Submodule ℂ (Lp F 2 ν)) [CompleteSpace H]
    (S : J → Submodule ℂ F) [∀ i, CompleteSpace (S i)] where
  R : KPRapidLevelAction m U E H
  σ : E → D →* F →L[ℂ] F
  isometry : ∀ x d z, ‖σ x d z‖ = ‖z‖
  values : ∀ x d (w : H), (R.τ x d w).val =ᵐ[ν] fun k => σ x d (w.val k)
  stable : ∀ i x d, ∀ z ∈ S i, σ x d z ∈ S i
  ortho : Pairwise fun i j => S i ⟂ S j
  f : D → ℂ
  integrable : Integrable f η
  level : ∀ u : U, ∀ d, f (u.val * d) = f d
  a : SmoothCompactKernel K (r+1)
  B : ∀ i, E → kpFibreSections H (S i) →L[ℂ] kpFibreSections H (S i)
  weak : ∀ i y z, AEStronglyMeasurable (fun x => ⟪y,B i x z⟫_ℂ) μ
  bound : IsKPPolynomialFamily μ (fun i => kpFibreSections H (S i)) B

namespace KPFibreTraceSeries
variable {m : Measure (InfiniteAdelicGL K (r+1))} [m.IsHaarMeasure]
  {η : Measure D} {U : Subgroup D} {μ : Measure E}
  {H : Submodule ℂ (Lp F 2 ν)} [CompleteSpace H]
  {S : J → Submodule ℂ F} [∀ i, CompleteSpace (S i)] (P : KPFibreTraceSeries m η U μ H S)
  {G : Type*} [Group G] (i : J) (x : E) (j : G →* D)

/-- Restrict the finite action to one fibre summand along a local homomorphism. -/
def fibre : Representation ℂ G (S i) :=
  kpOnInvariant ((P.σ x).comp j) (S i) (fun g => P.stable i x (j g))

/-- The corresponding action on the summand of the compact model. -/
def action : Representation ℂ G (kpFibreSections H (S i)) :=
  kpOnInvariant ((P.R.τ x).comp j) (kpFibreSections H (S i))
    (fun g => kpFibreSections.stable H (S i) (P.R.τ x) (P.σ x) (P.values x) (P.stable i x) (j g))

theorem fibre_inner (g : G) (y z : S i) : ⟪P.fibre i x j g y,P.fibre i x j g z⟫_ℂ = ⟪y,z⟫_ℂ :=
  kpOnInvariant_inner ((P.σ x).comp j) _ (fun k => P.stable i x (j k))
    (fun k => P.isometry x (j k)) g y z

theorem action_inner (g : G) (y z : kpFibreSections H (S i)) :
    ⟪P.action i x j g y,P.action i x j g z⟫_ℂ = ⟪y,z⟫_ℂ :=
  kpOnInvariant_inner ((P.R.τ x).comp j) _
    (fun k => kpFibreSections.stable H (S i) (P.R.τ x) (P.σ x) (P.values x) (P.stable i x) (j k))
    (fun k => P.R.isometry x (j k)) g y z

theorem action_continuous [TopologicalSpace G] (hj : Continuous j) (y : kpFibreSections H (S i)) :
    Continuous fun g => P.action i x j g y := by
  apply kpOnInvariant_continuous
  intro z
  exact P.R.joint.comp ((continuous_const.prodMk hj).prodMk continuous_const)

theorem pointwise : IsKPPointwiseModel (H := kpFibreSections H (S i)) (F := S i) ν
    (P.action i x j) (P.fibre i x j) :=
  kpFibreSections.pointwise H (S i) ((P.R.τ x).comp j) ((P.σ x).comp j)
    (fun g => P.values x (j g)) (fun g => P.stable i x (j g))

variable [SecondCountableTopology D] [BorelSpace D]

/-- The diagonal block on the input side of a Hecke word. -/
def A : kpFibreSections H (S i) →L[ℂ] kpFibreSections H (S i) :=
  orthogonalCompression (kpFibreSections H (S i)) (P.R.test η P.f P.integrable P.a x)

/-- Integrate each intertwined word trace and sum over the orthogonal labels. -/
def word {ι : Type*} (Y : ∀ i, E → ι → kpFibreSections H (S i) →L[ℂ] kpFibreSections H (S i)) :
    List ι → ℂ :=
  kpIntertwinedWordSeries (E := fun _ : J => E) (H := fun i _ => kpFibreSections H (S i))
    (fun _ => μ) (fun i x => P.A i x) P.B Y

variable [MeasurableMul D] [η.IsMulLeftInvariant]

theorem fixed (g : G) (hg : j g ∈ U) (y : kpFibreSections H (S i)) :
    P.action i x j g (P.A i x y) = P.A i x y :=
  P.R.compression_fixed η P.f P.integrable P.a x (kpFibreSections H (S i)) j (P.action i x j)
    (fun _ _ => rfl) g (P.level ⟨_,hg⟩) y

variable [SecondCountableTopology H] [SFinite η] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [μ.IsAddHaarMeasure]

theorem summable :
    KPTraceSummable (E := fun _ : J => E) (H := fun i => kpFibreSections H (S i))
      (fun _ => μ) (fun i x => P.B i x ∘L P.A i x) := by
  have : ∀ i, TopologicalSpace.SeparableSpace (kpFibreSections H (S i)) := fun i => by
    let : SecondCountableTopology (kpFibreSections H (S i)) :=
      inferInstanceAs (SecondCountableTopology (kpFibreSections H (S i) : Set H))
    infer_instance
  obtain ⟨b,p,hb,hB⟩ := P.bound
  exact P.R.traceSummable η P.f P.integrable P.a μ P.level (fun i => kpFibreSections H (S i))
    (fun i k hik => kpFibreSections.orthogonal H _ _ (P.ortho hik)) P.B P.weak b p hb hB

end KPFibreTraceSeries
end Langlands.KazhdanPatterson
