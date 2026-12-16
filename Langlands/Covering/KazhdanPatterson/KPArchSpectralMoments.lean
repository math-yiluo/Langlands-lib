import Langlands.Covering.KazhdanPatterson.KPArchLevelOperator
import Langlands.TraceFormula.FiniteSmoothingTraceExpansion

/-! # Finite spectral comparison for archimedean moments -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
namespace Langlands.KazhdanPatterson.KPArchRadial
open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula Module.End
open _root_.MeasureTheory _root_.MeasureTheory.Measure

variable {X I J : Type*}

/-- An implication between finite linear combinations of the two systems of local traces.
The comparison is known on `S` and is to be extended to `x`. -/
def FiniteTraceReplacement (S : Set X) (x : X) (L : I → X → ℂ) (L' : J → X → ℂ) : Prop :=
  ∀ (D : Finset I) (D' : Finset J) (c : I → ℂ) (c' : J → ℂ),
    (∀ y ∈ S, ∑ i ∈ D, c i * L i y = ∑ j ∈ D', c' j * L' j y) →
    ∑ i ∈ D, c i * L i x = ∑ j ∈ D', c' j * L' j x

/-- Moments of one symmetric trace-class operator, with finite local expansions on
all nonzero eigenspaces. The finite set may depend on the eigenvalue. -/
def HasSpectralMoments (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (L : I → X → ℂ) (M : X → ℕ → ℂ) : Prop :=
  ∃ (T : H →L[ℂ] H) (A : X → H →L[ℂ] H), IsTraceClass T ∧ T.IsSymmetric ∧
    (∀ x k, operatorTrace (A x * T ^ (k+1)) = M x k) ∧
    ∀ z : ℂ, z ≠ 0 → ∃ (D : Finset I) (c : I → ℂ), ∀ x,
      eigenspaceTrace T z (A x) = ∑ i ∈ D, c i * L i x

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  {L : I → X → ℂ} {M : X → ℕ → ℂ} {L' : J → X → ℂ} {M' : X → ℕ → ℂ}

namespace HasSpectralMoments

private theorem trace_smul (T A : H →L[ℂ] H) (ht : IsTraceClass T) (z : ℂ) (hz : z ≠ 0) (d : ℂ) :
    eigenspaceTrace T z (d • A) = d * eigenspaceTrace T z A := by
  let W := eigenspace T.toLinearMap z
  have : CompleteSpace W := (ContinuousLinearMap.isClosed_eigenspace T z).completeSpace_coe
  have hcompact := hilbertSchmidtCompact H H T (isHilbertSchmidt_of_isTraceClass T ht)
  have : FiniteDimensional ℂ W := T.finite_dimensional_eigenspace hcompact z hz
  change operatorTrace (W.orthogonalProjectionOnto ∘L (d • A) ∘L W.subtypeL) = _
  have he : W.orthogonalProjectionOnto ∘L (d • A) ∘L W.subtypeL =
      d • (W.orthogonalProjectionOnto ∘L A ∘L W.subtypeL) := by
    ext1 x
    simp
  rw [he, operatorTrace_smul _ _ (isTraceClass_of_finiteDimensional _)]
  rfl

theorem smul (h : HasSpectralMoments H L M) (d : ℂ) :
    HasSpectralMoments H L (fun x k => d * M x k) := by
  obtain ⟨T,A,ht,hs,hm,he⟩ := h
  refine ⟨T,fun x => d • A x,ht,hs,?_,?_⟩
  · intro x k
    have hi : IsTraceClass (A x * T ^ (k + 1)) := by
      rw [pow_succ, ← mul_assoc]
      exact isTraceClass_postcomp T _ ht
    rw [smul_mul_assoc, operatorTrace_smul _ _ hi, hm]
  · intro z hz
    obtain ⟨D,c,hc⟩ := he z hz
    refine ⟨D,fun i => d * c i,fun x => ?_⟩
    rw [trace_smul T _ ht z hz, hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

/-- Equality for the elementary tests at all powers gives equality at the first
moment for the replacement test. -/
theorem compare (h : HasSpectralMoments H L M) (h' : HasSpectralMoments H' L' M')
    {S : Set X} {x : X} (hr : FiniteTraceReplacement S x L L')
    (heq : ∀ y ∈ S, ∀ k, M y k = M' y k) : M x 0 = M' x 0 := by
  obtain ⟨T,A,ht,hs,hm,he⟩ := h
  obtain ⟨T',A',ht',hs',hm',he'⟩ := h'
  rw [← hm, ← hm', pow_one, pow_one]
  apply compactOperatorTraceReplacement H H' T T' S (fun y => A y) (fun y => A' y)
    (A x) (A' x) ht ht' hs hs'
  · intro y k
    rw [hm, hm']
    exact heq y y.property k
  · intro z hz hcomp
    obtain ⟨D,c,hc⟩ := he z hz
    obtain ⟨D',c',hc'⟩ := he' z hz
    rw [hc, hc']
    apply hr D D' c c'
    intro y hy
    rw [← hc, ← hc']
    exact hcomp ⟨y, hy⟩

theorem compare_mul (h : HasSpectralMoments H L M) (h' : HasSpectralMoments H' L' M')
    {S : Set X} {x : X} (hr : FiniteTraceReplacement S x L L') (d : ℂ)
    (heq : ∀ y ∈ S, ∀ k, M y k = d * M' y k) : M x 0 = d * M' x 0 :=
  h.compare (h'.smul d) hr heq
end HasSpectralMoments

namespace IsScaledPowerFamily
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsHaarMeasure μ] [IsInvInvariant μ] {F : ℕ → G → ℂ} {a : ℝ}
  (h : IsScaledPowerFamily μ F a)
  (π : G →* (H →L[ℂ] H)) (hn : ∀ g x, ‖π g x‖ = ‖x‖)
  (hm : ∀ x, AEStronglyMeasurable (fun g => π g x) μ)
local notation "U" => h.integrated π hn hm

/-- Reduction to finite local sums from a single trace-class hypothesis at the common
level and a factorization for each Hilbert summand. -/
theorem spectralMoments (P : H →L[ℂ] H) (hs : P.IsSymmetric) (hp : ∀ g, Commute P (π g))
    (ht : IsTraceClass (P * U 1)) (W : I → Submodule ℂ H) [∀ i, CompleteSpace (W i)]
    (hw : IsHilbertSum ℂ (fun i => W i) (fun i => (W i).subtypeₗᵢ))
    (hπ : ∀ i g v, v ∈ W i → π g v ∈ W i) (hP : ∀ i v, v ∈ W i → P v ∈ W i)
    (Y : X → H →L[ℂ] H) (hy : ∀ x, Y x * P = Y x)
    (hl : ∀ i, ∃ C : ℕ → ℂ, ∀ x k,
      operatorTrace (summandCompression (W i) (Y x * U (2*k+1))) = L i x * C k) :
    HasSpectralMoments H L (fun x k => operatorTrace (Y x * U (2*k+1))) := by
  let T := h.levelOperator π hn hm P
  let A (x : X) := (a : ℂ) • Y x
  have hT := h.levelOperator_traceClass π hn hm P ht
  have hS := h.levelOperator_symmetric π hn hm P hs hp
  have he (x : X) (k : ℕ) : A x * T ^ (k+1) = Y x * U (2*k+1) :=
    h.levelOperator_moment π hn hm P hp _ (hy x) k
  refine ⟨T,A,hT,hS,fun x k => congrArg operatorTrace (he x k),?_⟩
  apply finiteSmoothingTraceExpansion H I W hw T X A L hT hS
    (fun i => h.levelOperator_mapsTo π hn hm P _ (hπ i) (hP i))
  intro i
  obtain ⟨C,hC⟩ := hl i
  refine ⟨C,fun x k => ?_⟩
  rw [he, hC]
end IsScaledPowerFamily
end Langlands.KazhdanPatterson.KPArchRadial
