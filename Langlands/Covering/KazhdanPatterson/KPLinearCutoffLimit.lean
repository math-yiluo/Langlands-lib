import Langlands.Covering.KazhdanPatterson.KPGenuineCutoffLimit
import Langlands.Covering.KazhdanPatterson.KPRankTwoOperatorComparison
import Langlands.Representation.Unitary.DiscretePartHilbertSum
noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open GroupSchemeFunctions DiscreteHeckeIsolation OperatorDeterminantSlice CompletionPadic
open Langlands.Unramified Langlands.Correspondence Langlands.Analysis.OperatorIdeals

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open Filter
open scoped _root_.Topology

namespace RankTwoMoments

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
  (P : Submodule ℂ (Lp ℂ 2 ν)) [CompleteSpace P]

/-- Extend a subspace operator by zero before applying the measurable cutoff. -/
def subspaceCutoffTrace (A : P →L[ℂ] P) {D : Set X} (hD : MeasurableSet D) : ℂ :=
  operatorTrace (quotientL2Indicator hD ∘L ((P.subtypeL ∘L A) ∘L P.orthogonalProjectionOnto))

theorem subspaceCutoffTrace_tendsto (A : P →L[ℂ] P) (hA : IsTraceClass A)
    {α : Type*} {l : Filter α} {D : α → Set X} (hD : ∀ i, MeasurableSet (D i))
    (hνD : Tendsto (fun i => ν (D i)ᶜ) l (𝓝 0)) :
    Tendsto (fun i => subspaceCutoffTrace P A (hD i)) l (𝓝 (operatorTrace A)) := by
  obtain ⟨ht, _, he⟩ := operatorTraceCyclicity P _ A P.subtypeL P.orthogonalProjectionOnto hA
  have hid : P.orthogonalProjectionOnto ∘L P.subtypeL = ContinuousLinearMap.id ℂ P :=
    ContinuousLinearMap.ext fun x => P.orthogonalProjectionOnto_mem_subspace_eq_self x
  rw [hid, ContinuousLinearMap.comp_id] at he
  rw [← he]
  exact kpIndicator_trace_tendsto hD hνD _ ht

variable {K : Type} [Field K] [NumberField K]
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin 2)
local notation "H" => CanonicalL2 K 1
local notation "Y" => CanonicalQuotient K GLG
local notation "Disc" => discreteSpectrum K GLG hGL

/-- The ordinary discrete contribution truncated on the full canonical quotient. -/
def ordinaryCutoffTrace (B : H →L[ℂ] H) {D : Set Y} (hD : MeasurableSet D) : ℂ :=
  subspaceCutoffTrace Disc (ordinaryDiscrete (K := K) B) hD

theorem ordinaryCutoffTrace_tendsto (B : H →L[ℂ] H)
    (hb : IsTraceClass (ordinaryDiscrete (K := K) B))
    {α : Type*} {l : Filter α} {D : α → Set Y} (hD : ∀ i, MeasurableSet (D i))
    (hνD : Tendsto (fun i => canonicalMeasure K GLG (D i)ᶜ) l (𝓝 0)) :
    Tendsto (fun i => ordinaryCutoffTrace (K := K) B (hD i)) l
      (𝓝 (operatorTrace (ordinaryDiscrete (K := K) B))) := by
  exact subspaceCutoffTrace_tendsto Disc _ hb hD hνD

section Asymptotics
variable {W α : Type} {l : Filter α} {r : α → ℝ}
local notation "Words" => List (W × ℕ × ℤ)

/-- The constant term after a word-dependent linear divergence is given by
one summable family of induction lines. -/
def LineAsymptotic (l : Filter α) (r : α → ℝ) (F : α → Words → ℂ) : Prop :=
  ∃ t : Words → ℂ, LineTrace t ∧ ∀ w, ∃ a : ℂ,
    Tendsto (fun i => F i w - (r i : ℂ) * a) l (𝓝 (t w))

variable [l.NeBot]

private theorem affine_limit_zero (hr : Tendsto r l atTop) {a b : ℂ}
    (h : Tendsto (fun i => (r i : ℂ) * a) l (𝓝 b)) : b = 0 := by
  have hinv := (tendsto_inv_atTop_zero.comp hr).ofReal
  have hm : Tendsto (fun i => ((r i)⁻¹ : ℝ) * ((r i : ℂ) * a)) l (𝓝 (0 : ℂ)) := by
    simpa using hinv.mul h
  have ha : a = 0 := by
    suffices h0 : Tendsto (fun _ : α => a) l (𝓝 (0 : ℂ)) from
      tendsto_nhds_unique tendsto_const_nhds h0
    apply hm.congr'
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hi
    rw [Complex.ofReal_inv, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hi.ne')]
  exact tendsto_nhds_unique h (by simp [ha])

/-- Compare the constant terms of truncated traces. The geometric difference
may itself contain a linear term with no constant term. -/
theorem compare_of_cutoff (hr : Tendsto r l atTop)
    {T U : Words → ℂ} {G O F J : α → Words → ℂ}
    (hT : ∀ w, Tendsto (fun i => G i w) l (𝓝 (T w)))
    (hU : ∀ w, Tendsto (fun i => O i w) l (𝓝 (U w)))
    (hF : LineAsymptotic l r F) (hJ : LineAsymptotic l r J)
    (hc : ∀ w, ∃ a : ℂ, Tendsto (fun i =>
      (G i w + F i w) - (O i w + J i w) - (r i : ℂ) * a) l (𝓝 0)) :
    ∃ t u : Words → ℂ, LineTrace t ∧ LineTrace u ∧ ∀ w, T w + t w = U w + u w := by
  obtain ⟨t, ht, hf⟩ := hF
  obtain ⟨u, hu, hj⟩ := hJ
  refine ⟨t, u, ht, hu, fun w => ?_⟩
  obtain ⟨a, ha⟩ := hc w
  obtain ⟨b, hb⟩ := hf w
  obtain ⟨c, hc'⟩ := hj w
  have hm := (((hT w).add hb).sub ((hU w).add hc')).sub ha
  rw [sub_zero] at hm
  apply sub_eq_zero.mp
  apply affine_limit_zero (a := a - b + c) hr
  exact hm.congr' (Eventually.of_forall fun i => by ring)

end Asymptotics
end RankTwoMoments
end Langlands.KazhdanPatterson
