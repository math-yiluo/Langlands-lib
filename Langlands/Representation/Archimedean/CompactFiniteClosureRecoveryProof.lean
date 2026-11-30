import Langlands.Representation.Archimedean.CompactFiniteClosureRecoveryStatement
import Langlands.Representation.Archimedean.CompactHilbertAdmissibility
import Langlands.Representation.Archimedean.HilbertSubmoduleAction
import Langlands.Representation.Unitary.CompactIsometricAverage
import Mathlib.Topology.LocallyConstant.Basic

/-! # Proof of recovery of an admissible compact-finite module from its closure -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace Langlands.Archimedean

open MeasureTheory Langlands.Analysis Langlands.FiniteVectors
open scoped Matrix

universe uK uU uE

section Average

variable {U : Type uU} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U]
  [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (ρ : U →* (E →L[ℂ] E)) (hnorm : ∀ u x, ‖ρ u x‖ = ‖x‖)
  (hcont : ∀ x : E, Continuous fun u => ρ u x)

/-- The Haar average of a vector with open stabilizer lies in the span of its finite
orbit, hence in every stable subspace containing the vector. -/
private theorem average_mem (M : Submodule ℂ E) (hM : ∀ u, ∀ x ∈ M, ρ u x ∈ M)
    (m : E) (hm : m ∈ M) (S : Subgroup U) (hS : IsOpen (S : Set U))
    (hfix : ∀ s ∈ S, ρ s m = m) :
    compactIsometricAverage U ρ hnorm hcont m ∈ M := by
  have hlc : IsLocallyConstant fun u : U => ρ u m := by
    rw [IsLocallyConstant.iff_exists_open]
    intro u₀
    refine ⟨(fun u => u₀⁻¹ * u) ⁻¹' (S : Set U),
      hS.preimage (continuous_const.mul continuous_id), ?_, ?_⟩
    · change u₀⁻¹ * u₀ ∈ S
      rw [inv_mul_cancel]
      exact S.one_mem
    · intro u hu
      calc ρ u m = ρ (u₀ * (u₀⁻¹ * u)) m := by rw [mul_inv_cancel_left]
        _ = ρ u₀ (ρ (u₀⁻¹ * u) m) := by rw [map_mul]; rfl
        _ = ρ u₀ m := by rw [hfix _ hu]
  let T : Submodule ℂ E := Submodule.span ℂ (Set.range fun u : U => ρ u m)
  have : FiniteDimensional ℂ T := FiniteDimensional.span_of_finite ℂ hlc.range_finite
  have hT : IsClosed (T : Set E) := T.closed_of_finiteDimensional
  have hTM : T ≤ M := Submodule.span_le.mpr (by
    rintro _ ⟨u, rfl⟩
    exact hM u m hm)
  rw [compactIsometricAverage_apply]
  exact hTM ((T.restrictScalars ℝ).convex.integral_mem hT
    (Filter.Eventually.of_forall fun u => Submodule.subset_span ⟨u, rfl⟩)
    (compactIsometricOrbit_integrable U ρ hnorm hcont m))

include hnorm hcont in
/-- A fixed vector in the closure of a stable subspace of vectors with open stabilizers
is a limit of fixed vectors of that subspace. -/
private theorem mem_closure_fixed (M : Submodule ℂ E) (hM : ∀ u, ∀ x ∈ M, ρ u x ∈ M)
    (hsm : ∀ x ∈ M, ∃ S : Subgroup U, IsOpen (S : Set U) ∧ ∀ s ∈ S, ρ s x = x)
    (x : E) (hx : x ∈ closure (M : Set E)) (hxfix : ∀ u, ρ u x = x) :
    x ∈ closure {m : E | m ∈ M ∧ ∀ u, ρ u m = m} := by
  have h := map_mem_closure (compactIsometricAverage U ρ hnorm hcont).continuous hx
    (t := {m : E | m ∈ M ∧ ∀ u, ρ u m = m}) (fun m hm => by
      obtain ⟨S, hS, hfix⟩ := hsm m hm
      exact ⟨average_mem ρ hnorm hcont M hM m hm S hS hfix,
        fun u => compactIsometricAverage_fixed U ρ hnorm hcont u m⟩)
  rwa [compactIsometricAverage_eq_self U ρ hnorm hcont x hxfix] at h

end Average

section Finite

variable {G : Type*} [Monoid G] {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂]

/-- Finiteness of a vector is detected after an injective equivariant map. -/
private theorem isFiniteVector_of_injective (ρ₁ : Representation ℂ G V₁)
    (ρ₂ : Representation ℂ G V₂) (i : V₁ →ₗ[ℂ] V₂) (hi : Function.Injective i)
    (hc : ∀ g v, i (ρ₁ g v) = ρ₂ g (i v)) (v : V₁) (h : IsFiniteVector ρ₂ (i v)) :
    IsFiniteVector ρ₁ v := by
  have he : (orbitSpan ρ₁ v).map i = orbitSpan ρ₂ (i v) := by
    unfold orbitSpan
    rw [Submodule.map_span, ← Set.range_comp]
    apply congrArg (Submodule.span ℂ)
    apply congrArg Set.range
    funext g
    exact hc g v
  have : Module.Finite ℂ ((orbitSpan ρ₁ v).map i) := he.symm ▸ h
  exact Module.Finite.equiv (Submodule.equivMapOfInjective i hi (orbitSpan ρ₁ v)).symm

end Finite

section Recovery

variable {K : Type uK} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : K →* (E →L[ℂ] E)) (hπ : IsContinuousRepresentation π)
  (hnorm : ∀ k x, ‖π k x‖ = ‖x‖)

include hπ hnorm in
/-- A compact-finite vector in the closure of an admissible stable subspace of
compact-finite vectors belongs to that subspace. -/
private theorem compact_recover (N : Submodule ℂ E) (hN : ∀ k, ∀ x ∈ N, π k x ∈ N)
    (hfin : ∀ x ∈ N, IsFiniteVector (linearRepresentation π) x)
    (hadm : ∀ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ), Continuous τ →
      ∃ A : Submodule ℂ (Fin d → E), FiniteDimensional ℂ A ∧
        ∀ y : Fin d → E, (∀ i, y i ∈ N) →
          (∀ k i, π k (y i) = ∑ j, τ k j i • y j) → y ∈ A)
    (x : E) (hx : x ∈ N.topologicalClosure)
    (hxfin : IsFiniteVector (linearRepresentation π) x) : x ∈ N := by
  classical
  let C : Submodule ℂ E := N.topologicalClosure
  have hC : ∀ k (y : C), π k y ∈ C := fun k y =>
    map_mem_closure (π k).continuous y.property (fun z hz => hN k z hz)
  let πC : K →* (C →L[ℂ] C) := invariantSubmoduleRepresentation π C hC
  let Sub : Subrepresentation (linearRepresentation π) :=
    { toSubmodule := N
      apply_mem_toSubmodule := fun k _ hv => hN k _ hv }
  let κ : Representation ℂ K N := Sub.toRepresentation
  let j : N →ₗ[ℂ] C := Submodule.inclusion N.le_topologicalClosure
  have hj : ∀ k v, j (κ k v) = πC k (j v) := fun _ _ => rfl
  have hinj : Function.Injective j := Submodule.inclusion_injective _
  have hd : DenseRange j := by
    rw [denseRange_iff_closure_range]
    apply Set.eq_univ_of_forall
    intro y
    have hy : (y : E) ∈ closure (N : Set E) := y.property
    rw [mem_closure_iff_seq_limit] at hy ⊢
    obtain ⟨s, hs, hlim⟩ := hy
    refine ⟨fun n => j ⟨s n, hs n⟩, fun n => ⟨⟨s n, hs n⟩, rfl⟩, ?_⟩
    rw [tendsto_subtype_rng]
    exact hlim
  have hfinκ : ∀ v : N, IsFiniteVector κ v := fun v =>
    isFiniteVector_of_injective κ (linearRepresentation π) N.subtype N.subtype_injective
      (fun _ _ => rfl) v (hfin v.val v.property)
  have hadmκ : IsAdmissibleGKModule κ := by
    intro d τ hτ
    obtain ⟨A, hA, hmem⟩ := hadm d τ hτ
    let col (T : gkIntertwiners κ d τ) (i : Fin d) : E :=
      (T.val (fun l => if i = l then 1 else 0) : N)
    have hcol (T : gkIntertwiners κ d τ) : col T ∈ A := by
      refine hmem _ (fun i => (T.val _).property) fun k i => ?_
      have h := T.property k (fun l => if i = l then 1 else 0)
      have hv : τ k *ᵥ (fun l => if i = l then (1 : ℂ) else 0) = fun l => τ k l i := by
        funext l
        simp [Matrix.mulVec, dotProduct]
      rw [hv, LinearMap.pi_apply_eq_sum_univ] at h
      have h' := congrArg (Subtype.val : N → E) h
      rw [AddSubmonoidClass.coe_finsetSum] at h'
      exact h'.symm
    let f : gkIntertwiners κ d τ →ₗ[ℂ] A :=
      { toFun := fun T => ⟨col T, hcol T⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine FiniteDimensional.of_injective f fun T T' h => ?_
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    rw [LinearMap.pi_apply_eq_sum_univ T.val v, LinearMap.pi_apply_eq_sum_univ T'.val v]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    apply Subtype.ext
    exact congrFun (congrArg Subtype.val h) l
  have hπC : IsContinuousRepresentation πC := isContinuousRepresentation_invariantSubmodule π C hC hπ
  have hnormC : ∀ k (y : C), ‖πC k y‖ = ‖y‖ := fun k y => hnorm k y
  obtain ⟨-, hrec⟩ := compactHilbertAdmissibility κ πC j hj hinj hd hfinκ hadmκ hπC hnormC
  have hxC : IsFiniteVector (linearRepresentation πC) (⟨x, hx⟩ : C) :=
    isFiniteVector_of_injective (linearRepresentation πC) (linearRepresentation π) C.subtype
      C.subtype_injective (fun _ _ => rfl) ⟨x, hx⟩ hxfin
  obtain ⟨v, hv⟩ := (hrec ⟨x, hx⟩).mpr hxC
  have : (v : E) = x := congrArg Subtype.val hv
  rw [← this]
  exact v.property

end Recovery

/-- Average over the second group to reach its fixed vectors, then recover the
compact-finite vectors of the first group from the closure. -/
theorem compactFiniteClosureRecovery : CompactFiniteClosureRecoveryStatement.{uK, uU, uE} := by
  intro K _ _ _ _ _ U _ _ _ _ _ E _ _ _ π ρ hπn hπc hρn hρc hcomm M hMK hMU hfin hsm hadm
    x hx hxfix hxfin
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  let _ : MeasurableSpace U := borel U
  have _ : BorelSpace U := ⟨rfl⟩
  let N : Submodule ℂ E :=
    { carrier := {m | m ∈ M ∧ ∀ u, ρ u m = m}
      zero_mem' := ⟨M.zero_mem, fun _ => map_zero _⟩
      add_mem' := fun {a b} ha hb => ⟨M.add_mem ha.1 hb.1, fun u => by
        rw [map_add, ha.2 u, hb.2 u]⟩
      smul_mem' := fun c a ha => ⟨M.smul_mem c ha.1, fun u => by
        rw [map_smul, ha.2 u]⟩ }
  have hπ : IsContinuousRepresentation π := by
    rw [IsContinuousRepresentation]
    refine continuous_iff_continuousAt.mpr fun p => ?_
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have h1 : ∀ᶠ q : K × E in nhds p, dist (π q.1 p.2) (π p.1 p.2) < ε / 2 :=
      ((hπc p.2).continuousAt.comp continuousAt_fst).eventually
        (Metric.ball_mem_nhds _ (half_pos hε))
    have h2 : ∀ᶠ q : K × E in nhds p, dist q.2 p.2 < ε / 2 :=
      continuousAt_snd.eventually (Metric.ball_mem_nhds _ (half_pos hε))
    filter_upwards [h1, h2] with q hq1 hq2
    calc dist (π q.1 q.2) (π p.1 p.2)
        ≤ dist (π q.1 q.2) (π q.1 p.2) + dist (π q.1 p.2) (π p.1 p.2) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
        refine add_lt_add ?_ hq1
        rw [dist_eq_norm, ← map_sub, hπn, ← dist_eq_norm]
        exact hq2
      _ = ε := add_halves ε
  have hxN : x ∈ N.topologicalClosure :=
    mem_closure_fixed ρ hρn hρc M hMU hsm x hx hxfix
  have hNM : N ≤ M := fun _ h => h.1
  refine hNM (compact_recover π hπ hπn N (fun k m hm => ⟨hMK k m hm.1, fun u => ?_⟩)
    (fun m hm => hfin m hm.1) (fun d τ hτ => ?_) x hxN hxfin)
  · rw [← hcomm, hm.2 u]
  · obtain ⟨A, hA, hmem⟩ := hadm d τ hτ
    exact ⟨A, hA, fun y hy hτy => hmem y (fun i => (hy i).1) (fun u i => (hy i).2 u) hτy⟩

end Langlands.Archimedean
