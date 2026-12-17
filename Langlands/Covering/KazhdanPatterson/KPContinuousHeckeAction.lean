import Langlands.Covering.KazhdanPatterson.KPIntervalTwist
import Langlands.Representation.Hecke.AdjointSampling
import Langlands.Representation.Unitary.IntegratedOperator
import Langlands.Representation.Unitary.DiscretePartHilbertSum

/-! # Spherical operators in the continuous terms of a KP comparison -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

open MeasureTheory MeasureTheory.Measure Filter
open scoped InnerProductSpace ComplexConjugate

namespace Langlands.KazhdanPatterson

open Langlands.Unramified Langlands.Global Langlands.BaseChange KPSphericalCuspidalFamily CompletionPadic
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Hecke

section Local

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {μ : Measure G} [μ.IsHaarMeasure]
  {U : OpenSubgroup G} {hU : IsCompact (U : Set G)}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : Representation ℂ G H) (hπ : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x,y⟫_ℂ)
  (hc : ∀ x, Continuous fun g => π g x)

local notation "C" => HeckeAlgebra.Corner μ U hU
local notation "S" => fixedVectors (smoothPart π) U.toSubgroup
local notation "T" => cornerAction μ (smoothPart π) (isSmooth_smoothPart π) U hU
local notation "N" => norm_map_of_inner_map_map π hπ

/-- The bounded operator of a compact-open corner element, defined by
the orbit integral on the whole Hilbert representation. -/
def kpUnitaryCorner (f : C) : H →L[ℂ] H :=
  integratedIsometricAction μ (boundedAction π N) N (fun x => (hc x).aestronglyMeasurable)
    (fun g => f g) (corner_integrable μ U hU f)

theorem kpUnitaryCorner_norm_le (f : C) : ‖kpUnitaryCorner π hπ hc f‖ ≤ ∫ g, ‖f g‖ ∂μ :=
  integratedIsometricAction_norm_le _ _ _ _ _ _

theorem kpUnitaryCorner_fixed (f : C) (x : S) :
    kpUnitaryCorner π hπ hc f x.val.val = (T f x).val.val := by
  have hi : Integrable (fun g => f g • π g x.val.val) μ :=
    isometricActionIntegrand_integrable μ (boundedAction π N) N
      (fun y => (hc y).aestronglyMeasurable) (fun g => f g) (corner_integrable μ U hU f) x.val.val
  apply ext_inner_left ℂ
  intro y
  rw [inner_cornerAction_smoothPart]
  change ⟪y, ∫ g, f g • π g x.val.val ∂μ⟫_ℂ = _
  rw [← integral_inner hi]
  simp only [inner_smul_right]

omit [CompleteSpace H] [SecondCountableTopology G] in
include hπ in
theorem kpCorner_star_smul [IsInvInvariant μ] (f : C) (z : ℂ) (hz : ∀ x : S, T f x = z • x)
    (x : S) : T (star f) x = conj z • x := by
  obtain ⟨s,hs,hs'⟩ := exists_adjoint_cornerSampling f
  let y := T (star f) x - conj z • x
  apply sub_eq_zero.mp
  change y = 0
  have hy : ⟪y.val.val, y.val.val⟫_ℂ = 0 := by
    change ⟪(T (star f) x).val.val - conj z • x.val.val, y.val.val⟫_ℂ = 0
    rw [inner_sub_left, inner_cornerAction_of_adjoint_sampling π hπ hs hs', hz y,
      inner_smul_left, starRingEnd_self_apply]
    exact sub_eq_zero.mpr (inner_smul_right _ _ _)
  exact Subtype.ext (Subtype.ext (inner_self_eq_zero.mp hy))

/-- Scalar action on the full smooth fixed space. -/
def HasKPCornerScalar (f : C) (z : ℂ) : Prop := ∀ x : S, T f x = z • x

/-- The two possible orientations of a generator. -/
def kpUnitaryCornerLetter [IsInvInvariant μ] (f : C) (b : Bool) : H →L[ℂ] H :=
  kpUnitaryCorner π hπ hc (if b then star f else f)

theorem kpUnitaryCorner_letter [IsInvInvariant μ] (f : C) (z : ℂ)
    (hz : ∀ x : S, T f x = z • x) (b : Bool) (v : H) (hv : ∀ g ∈ (U : Set G), π g v = v) :
    kpUnitaryCorner π hπ hc (if b then star f else f) v = (if b then conj z else z) • v := by
  let x := toSmoothFixed U π v hv
  change kpUnitaryCorner π hπ hc _ x.val.val = _
  rw [kpUnitaryCorner_fixed]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, hz]
    rfl
  · simp only [↓reduceIte, kpCorner_star_smul π hπ f z hz]
    rfl

end Local

section Series

variable {J : Type} [Countable J] {E : J → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
  [∀ i, LocallyCompactSpace (E i)]
  {K : Type} [Field K] [NumberField K] {V : Finset (Global.FinitePlace K)} {r : ℕ}
  {H : ∀ i, E i → Type*} [∀ i x, NormedAddCommGroup (H i x)]
  [∀ i x, InnerProductSpace ℂ (H i x)] [∀ i x, CompleteSpace (H i x)]
local notation "W" => {v : Global.FinitePlace K // v ∉ V}
local notation "Letter" => W × Fin (r+2) × Bool

variable {G : {v : Global.FinitePlace K // v ∉ V} → Type*} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  [∀ v, IsTopologicalGroup (G v)] [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
  [∀ v, SecondCountableTopology (G v)]

variable (ν : ∀ v, Measure (G v)) [∀ v, (ν v).IsHaarMeasure] [∀ v, IsInvInvariant (ν v)]
variable (U : ∀ v, OpenSubgroup (G v))
variable (hU : ∀ v, IsCompact (U v : Set (G v)))
variable (f : ∀ v, Fin (r+2) → HeckeAlgebra.Corner (ν v) (U v) (hU v))

/-- For fixed unramified tests, the ordinary action on smooth fixed vectors
gives both the bounds and the scalar action needed for all words. -/
theorem KPDiffuseWordExpansion.of_corner_series (μ : ∀ i, Measure (E i))
    [∀ i, (μ i).IsAddHaarMeasure]
    (A B : ∀ i x, H i x →L[ℂ] H i x)
    (π : ∀ i x (v : W), Representation ℂ (G v) (H i x))
    (hπ : ∀ i x (v : W) (g : G v) y z, ⟪π i x v g y, π i x v g z⟫_ℂ = ⟪y,z⟫_ℂ)
    (hc : ∀ i x (v : W) y, Continuous fun (g : G v) => π i x v g y)
    (u : ∀ i, E i → W → Eigenvalues (r+1))
    (hu : ∀ i v, IsKPIntervalTwist (fun x => u i x v))
    (hfix : ∀ i, ∀ᵐ x ∂μ i, ∀ (v : W) y, ∀ g ∈ (U v : Set (G v)), π i x v g (A i x y) = A i x y)
    (hz : ∀ i, ∀ᵐ x ∂μ i, ∀ (v : W) (j : Fin (r + 2)),
      HasKPCornerScalar (G := G v) (μ := ν v) (U := U v) (hU := hU v) (π i x v) (f v j)
        (standardHeckeScalar (padicField v.val) (u i x v) j))
    (ht : ∀ i, ∀ᵐ x ∂μ i, IsTraceClass (B i x ∘L A i x))
    (hd : ∀ i, Integrable (fun x => operatorTrace (B i x ∘L A i x)) (μ i))
    (hs : Summable fun i => ∫ x, ‖operatorTrace (B i x ∘L A i x)‖ ∂μ i) (w : W) :
    let Y := fun (i : J) (x : E i) (a : Letter) =>
      kpUnitaryCornerLetter (G := G a.1) (μ := ν a.1) (U := U a.1) (hU := hU a.1)
        (π i x a.1) (hπ i x a.1) (hc i x a.1) (f a.1 a.2.1) a.2.2
    KPDiffuseWordExpansion V r w (fun l =>
      ∑' i, ∫ x, kpIntertwinedWordTrace (A i x) (B i x) (Y i x) l ∂μ i) := by
  intro Y
  refine of_interval_series μ A B Y u hu ?_ ?_ ht hd hs w
  · intro v j
    refine ⟨∫ g, ‖f v j g‖ ∂ν v,fun i => Eventually.of_forall fun x => ?_⟩
    exact kpUnitaryCorner_norm_le (π i x v) (hπ i x v) (hc i x v) (f v j)
  · intro i
    filter_upwards [hfix i,hz i] with x hx hx'
    rintro ⟨v,j,b⟩ y
    exact kpUnitaryCorner_letter (π i x v) (hπ i x v) (hc i x v) (f v j) _ (hx' v j) b _ (hx v y)

end Series
end Langlands.KazhdanPatterson
