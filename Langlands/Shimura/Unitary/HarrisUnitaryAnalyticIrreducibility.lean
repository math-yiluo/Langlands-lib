import Langlands.Shimura.Unitary.HarrisUnitaryOrbitAnalyticity
import Langlands.Shimura.Unitary.HarrisUnitaryGeneration
import Langlands.Shimura.Unitary.HarrisUnitarySmoothQuotient
import Langlands.Representation.Archimedean.LieGroupCompactFiniteSmoothness
import Langlands.Representation.Archimedean.CompactFiniteClosure
import Langlands.Representation.Archimedean.CompactFiniteDerivativeClosure
import Langlands.Shimura.Unitary.HarrisUnitaryCompactAverage
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Compact-finite vectors of irreducible admissible representations of the Harris norm-one group

Let `π` be a continuous, topologically irreducible representation of the Harris norm-one group
`G` on a complex Banach space, admissible for the compact subgroup `K`. A nonzero subspace `W` of
`K`-finite vectors that is `K`-stable and stable under the derivatives along one-parameter
subgroups contains every `K`-finite vector (Harish-Chandra). The proof shows that the closure of
`W` is `G`-invariant: matrix coefficients `t ↦ λ(π(exp(t Y)) w)` of vectors `w ∈ W` are real
analytic, and all their derivatives at `0` vanish when `λ` vanishes on `W`. See
`HarrisUnitaryAnalyticIrreducibility.md`.
-/

noncomputable section

open MeasureTheory Filter Set NormedSpace
open scoped Manifold ContDiff Topology Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.LinearLieGroup FiniteVectors

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

local notation "G" => HarrisUnitaryGroup n I d
local notation "S" => HarrisUnitaryLieModel n I d
local notation "E" => harrisUnitaryExp n I d
local notation "Kc" => harrisUnitaryCompact n I d

/-- A continuous linear functional vanishing on a closed subspace and not at a given point
outside it (Hahn–Banach on the quotient). -/
private theorem exists_eq_zero_of_notMem {M : Submodule ℂ V} (hM : IsClosed (M : Set V))
    {x : V} (hx : x ∉ M) : ∃ l : V →L[ℂ] ℂ, (∀ y ∈ M, l y = 0) ∧ l x ≠ 0 := by
  have : IsClosed (M : Set V) := hM
  have hq : M.mkQL x ≠ 0 := fun h => hx ((Submodule.Quotient.mk_eq_zero M).1 h)
  obtain ⟨L, -, hL⟩ := exists_dual_vector ℂ (M.mkQL x) (norm_ne_zero_iff.mpr hq)
  refine ⟨L.comp M.mkQL, fun y hy => ?_, ?_⟩
  · change L (M.mkQL y) = 0
    rw [show M.mkQL y = 0 from (Submodule.Quotient.mk_eq_zero M).2 hy, map_zero]
  · change L (M.mkQL x) ≠ 0
    rw [hL]
    simpa using hq

/-- An operator mapping `W` into its closure maps the closure into itself. -/
private theorem apply_mem_topologicalClosure {W : Submodule ℂ V} (T : V →L[ℂ] V)
    (h : ∀ u ∈ W, T u ∈ W.topologicalClosure) {y : V} (hy : y ∈ W.topologicalClosure) :
    T y ∈ W.topologicalClosure :=
  closure_minimal (s := (W : Set V)) h (W.isClosed_topologicalClosure.preimage T.continuous) hy

/-- The one-parameter subgroups of the Harris norm-one group are homomorphisms. -/
theorem harrisUnitaryExp_add_smul (Y : S) (s t : ℝ) : E ((s + t) • Y) = E (s • Y) * E (t • Y) :=
  (isExpLieAlgebra_of_isClosed (HarrisUnitaryGroup n I d)
    (isClosed_harrisUnitaryGroup n I d)).expG_add_smul Y s t

variable {π : HarrisUnitaryGroup n I d →* (V →L[ℂ] V)}

theorem harrisUnitaryExp_apply_eq (Y : S) (s r : ℝ) (u : V) :
    π (E (r • Y)) u = π (E (s • Y)) (π (E ((r - s) • Y)) u) := by
  rw [show E (r • Y) = E (s • Y) * E ((r - s) • Y) by
    rw [← harrisUnitaryExp_add_smul, add_sub_cancel], map_mul]
  rfl

/-- Along a one-parameter subgroup, the derivative of a matrix coefficient at any time `s` is
the matrix coefficient of the orbit derivative. -/
theorem hasDerivAt_harrisUnitaryExp_apply {u : V}
    (hu : DifferentiableAt ℝ (fun Z : S => π (E Z) u) 0) (l : V →L[ℂ] ℂ) (Y : S) (s : ℝ) :
    HasDerivAt (fun r : ℝ => l (π (E (r • Y)) u))
      (l (π (E (s • Y)) (harrisOrbitDerivative π Y u))) s := by
  have h1 : HasDerivAt (fun r : ℝ => π (E ((r - s) • Y)) u) (harrisOrbitDerivative π Y u) s := by
    have h : HasDerivAt (fun r : ℝ => π (E (r • Y)) u) (harrisOrbitDerivative π Y u) (s - s) := by
      rw [sub_self]
      exact hasDerivAt_harrisOrbitDerivative hu Y
    exact h.comp_sub_const s s
  have h2 := ((l.comp (π (E (s • Y)))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h1
  have hfun : (fun r : ℝ => l (π (E (r • Y)) u)) =
      ((l.comp (π (E (s • Y)))).restrictScalars ℝ) ∘ fun r : ℝ => π (E ((r - s) • Y)) u := by
    funext r
    rw [harrisUnitaryExp_apply_eq Y s r u]
    rfl
  rw [hfun]
  exact h2

variable {W : Submodule ℂ V}
  (hdiff : ∀ w ∈ W,
    DifferentiableAt ℝ (fun Z : HarrisUnitaryLieModel n I d => π (harrisUnitaryExp n I d Z) w) 0)
  (hmem : ∀ (Y : HarrisUnitaryLieModel n I d), ∀ w ∈ W, harrisOrbitDerivative π Y w ∈ W)

include hdiff hmem in
/-- The iterated derivatives of a matrix coefficient along a one-parameter subgroup are matrix
coefficients of vectors of a derivative-stable subspace. -/
theorem exists_iteratedDeriv_harrisUnitaryExp_apply (l : V →L[ℂ] ℂ) (Y : S) (k : ℕ) :
    ∀ u ∈ W, ∃ u' ∈ W,
      iteratedDeriv k (fun r : ℝ => l (π (E (r • Y)) u)) = fun r => l (π (E (r • Y)) u') := by
  induction k with
  | zero => exact fun u hu => ⟨u, hu, iteratedDeriv_zero⟩
  | succ k ih =>
    intro u hu
    obtain ⟨u', hu', h⟩ := ih _ (hmem Y u hu)
    refine ⟨u', hu', ?_⟩
    rw [iteratedDeriv_succ', ← h]
    congr 1
    funext s
    exact (hasDerivAt_harrisUnitaryExp_apply (hdiff u hu) l Y s).deriv

include hdiff hmem in
/-- **Invariance of the closure under one-parameter subgroups.** If the matrix coefficients
`t ↦ λ(π(exp(t Y)) w)` of the vectors of a derivative-stable subspace `W` are real analytic at
`0`, then the closure of `W` is invariant under every `π(exp(t Y))`. -/
theorem harrisUnitaryExp_apply_mem_topologicalClosure
    (han : ∀ w ∈ W, ∀ (l : V →L[ℂ] ℂ) (Y : S), AnalyticAt ℝ (fun t : ℝ => l (π (E (t • Y)) w)) 0)
    (Y : S) (t : ℝ) {w : V} (hw : w ∈ W.topologicalClosure) :
    π (E (t • Y)) w ∈ W.topologicalClosure := by
  refine apply_mem_topologicalClosure _ (fun u hu => ?_) hw
  by_contra hnot
  obtain ⟨l, hlM, hlu⟩ := exists_eq_zero_of_notMem W.isClosed_topologicalClosure hnot
  let f : ℝ → ℂ := fun r => l (π (E (r • Y)) u)
  have hE0 : E ((0 : ℝ) • Y) = 1 := (isHarrisUnitaryTangent_exp Y).1
  have hfan (s : ℝ) : AnalyticAt ℝ f s := by
    have h' : AnalyticAt ℝ (fun r : ℝ => (l.comp (π (E (s • Y)))) (π (E (r • Y)) u)) (s - s) := by
      rw [sub_self]
      exact han u hu (l.comp (π (E (s • Y)))) Y
    have hc := AnalyticAt.comp (g := fun r : ℝ => (l.comp (π (E (s • Y)))) (π (E (r • Y)) u))
      (f := fun r : ℝ => r - s) h' (analyticAt_id.sub analyticAt_const)
    refine hc.congr (Eventually.of_forall fun r => ?_)
    change l (π (E (s • Y)) (π (E ((r - s) • Y)) u)) = l (π (E (r • Y)) u)
    rw [harrisUnitaryExp_apply_eq Y s r u]
  have htop : analyticOrderAt f 0 = ⊤ := by
    refine top_le_iff.mp (ENat.forall_natCast_le_iff_le.mp fun k _ => ?_)
    refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hfan 0)).mpr fun i _ => ?_
    obtain ⟨u', hu', h⟩ := exists_iteratedDeriv_harrisUnitaryExp_apply hdiff hmem l Y i u hu
    change iteratedDeriv i (fun r : ℝ => l (π (E (r • Y)) u)) 0 = 0
    rw [h]
    change l (π (E ((0 : ℝ) • Y)) u') = 0
    rw [hE0, map_one]
    exact hlM u' (W.le_topologicalClosure hu')
  have hf0 : f = 0 := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 hfan).mp htop
  exact hlu (congrFun hf0 t)

/-- Smoothness of the right-translated orbit maps gives smoothness of the left-translated ones
at the identity. -/
theorem contDiffAt_harrisUnitaryExp_apply_apply {u : V}
    (hu : ∀ g : G, ContDiff ℝ ∞ (fun Y : S => π (g * E Y) u)) (g : G) :
    ContDiffAt ℝ ∞ (fun Y : S => π (E Y) (π g u)) 0 := by
  have hfun : (fun Y : S => π (E Y) (π g u)) =
      (fun Y : S => π (g * E Y) u) ∘ harrisLieAdInv n I d g := by
    funext Y
    rw [Function.comp_apply, harrisUnitaryExp_adInv, show g * (g⁻¹ * E Y * g) = E Y * g by group,
      map_mul]
    rfl
  have hL : ContDiff ℝ ∞ (harrisLieAdInv n I d g) :=
    (LinearMap.toContinuousLinearMap (harrisLieAdInv n I d g)).contDiff
  rw [hfun]
  exact ((hu g).comp hL).contDiffAt

/-- **Irreducibility of the compact-finite vectors** (Harish-Chandra). Let `π` be a continuous
representation of the Harris norm-one group on a complex Banach space, topologically irreducible
and admissible for the compact subgroup. A nonzero subspace `W` of compact-finite vectors that
is stable under the compact subgroup and under the derivatives along one-parameter subgroups
contains every compact-finite vector. -/
theorem harrisUnitary_mem_of_isFiniteVector [CompleteSpace V]
    (hπ : IsContinuousRepresentation π)
    (hirr : ∀ Q : Submodule ℂ V, IsClosed (Q : Set V) → (∀ g, ∀ x ∈ Q, π g x ∈ Q) →
      Q = ⊥ ∨ Q = ⊤)
    (hadm : Archimedean.IsAdmissible π Kc) (hW0 : W ≠ ⊥)
    (hWfin : ∀ w ∈ W, IsFiniteVector (normCompactRepresentation Kc π) w)
    (hWK : ∀ k : Kc, ∀ w ∈ W, π k w ∈ W)
    (hder : ∀ (Y : S), ∀ w ∈ W, ∃ w' ∈ W, HasDerivAt (fun t : ℝ => π (E (t • Y)) w) w' 0)
    {x : V} (hx : IsFiniteVector (normCompactRepresentation Kc π) x) : x ∈ W := by
  let hG := isExpLieAlgebra_of_isClosed (HarrisUnitaryGroup n I d)
    (isClosed_harrisUnitaryGroup n I d)
  let : ChartedSpace S G := hG.chartedSpace
  let : LieGroup 𝓘(ℝ, S) ∞ G := hG.lieGroup ∞
  let : LocallyCompactSpace G := hG.locallyCompactSpace
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let : CompactSpace Kc := compactSpace_harrisUnitaryCompact n I d
  let : MeasurableSpace Kc := borel Kc
  have : BorelSpace Kc := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  let ν : Measure Kc := Measure.haarMeasure ⟨⟨univ, isCompact_univ⟩, by simp⟩
  have : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self⟩
  have hsmooth (u : V) (hu : IsFiniteVector (normCompactRepresentation Kc π) u) :
      ∀ g : G, ContDiff ℝ ∞ (fun Y : S => π (g * E Y) u) :=
    (hG.contMDiff_iff_expG (orbitMap π u)).mp
      (isSmoothVector_of_normCompactFinite_lieGroup μ π hπ Kc ν hadm u hu)
  have hsm (u : V) (hu : u ∈ W) (g : G) : ContDiffAt ℝ ∞ (fun Y : S => π (E Y) (π g u)) 0 :=
    contDiffAt_harrisUnitaryExp_apply_apply (hsmooth u (hWfin u hu)) g
  have hdiff (u : V) (hu : u ∈ W) : DifferentiableAt ℝ (fun Z : S => π (E Z) u) 0 := by
    have h := (hsm u hu 1).differentiableAt (by simp)
    simpa only [map_one, one_apply_eq_self] using h
  have hmem (Y : S) (u : V) (hu : u ∈ W) : harrisOrbitDerivative π Y u ∈ W := by
    obtain ⟨u', hu', h⟩ := hder Y u hu
    rw [harrisOrbitDerivative_eq_of_hasDerivAt (hdiff u hu) h]
    exact hu'
  have han (u : V) (hu : u ∈ W) (l : V →L[ℂ] ℂ) (Y : S) :
      AnalyticAt ℝ (fun t : ℝ => l (π (E (t • Y)) u)) 0 := by
    obtain ⟨p, hp, hpw⟩ := exists_monic_aeval_harrisCompactLaplacian_eq_zero hdiff hmem hπ hadm
      hWK (w := ⟨u, hu⟩) (hWfin u hu)
    exact analyticAt_harrisUnitaryExp_apply hdiff hmem hsm hp hpw l Y
  have hexp (Y : S) (t : ℝ) (y : V) (hy : y ∈ W.topologicalClosure) :
      π (E (t • Y)) y ∈ W.topologicalClosure :=
    harrisUnitaryExp_apply_mem_topologicalClosure hdiff hmem han Y t hy
  have hK (k : G) (hk : k ∈ Kc) (y : V) (hy : y ∈ W.topologicalClosure) :
      π k y ∈ W.topologicalClosure :=
    apply_mem_topologicalClosure _ (fun u hu => W.le_topologicalClosure (hWK ⟨k, hk⟩ u hu)) hy
  have hinv (g : G) : ∀ y ∈ W.topologicalClosure, π g y ∈ W.topologicalClosure := by
    by_cases hn : 0 < n
    · let T : Subgroup G :=
        { carrier := {a | ∀ y ∈ W.topologicalClosure,
            π a y ∈ W.topologicalClosure ∧ π a⁻¹ y ∈ W.topologicalClosure}
          one_mem' := fun y hy => by
            simpa only [inv_one, map_one, one_apply_eq_self] using And.intro hy hy
          mul_mem' := fun {a b} ha hb y hy =>
            ⟨by rw [map_mul]; exact (ha _ (hb y hy).1).1,
              by rw [mul_inv_rev, map_mul]; exact (hb _ (ha y hy).2).2⟩
          inv_mem' := fun ha y hy => ⟨(ha y hy).2, by rw [inv_inv]; exact (ha y hy).1⟩ }
      have hKT : Kc ≤ T := fun k hk y hy => ⟨hK k hk y hy, hK k⁻¹ (inv_mem hk) y hy⟩
      have hexpT (Y : S) : E Y ∈ T := by
        intro y hy
        have hneg : (E Y)⁻¹ = E ((-1 : ℝ) • Y) := by
          rw [neg_smul, one_smul]
          exact (hG.expG_neg Y).symm
        exact ⟨by simpa only [one_smul] using hexp Y 1 y hy, hneg ▸ hexp Y (-1) y hy⟩
      have htop := harrisUnitaryGroup_eq_top_of_compact_exp hn T hKT hexpT
      have hg : g ∈ T := htop ▸ Subgroup.mem_top g
      exact fun y hy => (hg y hy).1
    · have hn0 : n = 0 := by omega
      subst hn0
      have hg : g = 1 := Subsingleton.elim _ _
      intro y hy
      rw [hg, map_one]
      exact hy
  have hMtop : W.topologicalClosure = ⊤ := by
    rcases hirr _ W.isClosed_topologicalClosure hinv with h | h
    · exact absurd (eq_bot_iff.mpr (h ▸ W.le_topologicalClosure)) hW0
    · exact h
  let Wsub : Subrepresentation (normCompactRepresentation Kc π) :=
    { toSubmodule := W
      apply_mem_toSubmodule := fun k _ hv => hWK k _ hv }
  exact mem_compactSubrepresentation_of_mem_closure Kc π hπ ν hadm Wsub hWfin
    (hMtop ▸ Submodule.mem_top) hx

/-- A continuous representation of the Harris norm-one group on a nonzero Banach space has a
nonzero compact-finite vector, since compact-finite vectors are dense. -/
theorem exists_isFiniteVector_ne_zero [CompleteSpace V] [Nontrivial V]
    (hπ : IsContinuousRepresentation π) :
    ∃ x : V, IsFiniteVector (normCompactRepresentation Kc π) x ∧ x ≠ 0 := by
  let : CompactSpace Kc := compactSpace_harrisUnitaryCompact n I d
  let : MeasurableSpace Kc := borel Kc
  have : BorelSpace Kc := ⟨rfl⟩
  let ν : Measure Kc := Measure.haarMeasure ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let τ : Representation ℂ Kc (I × Fin n × Fin n → ℂ) := harrisUnitaryCompactMatrixRep
  have hτ (v : I × Fin n × Fin n → ℂ) : Continuous fun k => τ k v :=
    continuous_harrisUnitaryCompactMatrixRep v
  have hinj : Function.Injective τ := harrisUnitaryCompactMatrixRep_injective
  have hd := Langlands.CompactRepresentativeWeights.dense_finiteWeights τ hτ hinj
  have hD := dense_normCompactFinite_of_dense_weights π hπ Kc ν hd
  by_contra hall
  push Not at hall
  obtain ⟨y, hy⟩ := exists_ne (0 : V)
  have hsub : ((FiniteVectors.subrepresentation (normCompactRepresentation Kc π)).toSubmodule :
      Set V) ⊆ {0} := fun x hx => hall x hx
  have hy' := closure_minimal hsub isClosed_singleton (hD y)
  exact hy hy'

end Langlands.Shimura
