import Langlands.Analysis.Meromorphic.SliceMeasurability
import Langlands.Analysis.Meromorphic.IdentityTheorem
import Mathlib.Topology.Baire.BaireMeasurable

/-! # Continuity of linear evaluations of scalar meromorphic families -/

open Filter Metric Set Topology
open scoped Manifold

set_option autoImplicit false

namespace Langlands.Analysis.Meromorphic

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [UniformSpace V]
  [IsUniformAddGroup V] [BaireSpace V] [MeasurableSpace V] [BorelSpace V]

private theorem continuous_of_measurable_linear (L : V →ₗ[ℂ] ℂ) (hL : Measurable L) :
    Continuous L := by
  apply continuous_of_continuousAt_zero L
  rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C, hCc, hCd⟩ := TopologicalSpace.exists_countable_dense ℂ
  let : Countable C := hCc.to_subtype
  let S (c : C) : Set V := L ⁻¹' ball (c : ℂ) (ε / 2)
  have hcover : (⋃ c, S c) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨c, hc, hdist⟩ := hCd.exists_dist_lt (L x) (half_pos hε)
    exact mem_iUnion.mpr ⟨⟨c, hc⟩, hdist⟩
  obtain ⟨c, hc⟩ : ∃ c, ¬ IsMeagre (S c) := by
    by_contra! h
    have hmeagre := isMeagre_iUnion h
    rw [hcover] at hmeagre
    exact not_isMeagre_of_isOpen isOpen_univ ⟨0, mem_univ _⟩ hmeagre
  have hSm : MeasurableSet (S c) := hL measurableSet_ball
  obtain ⟨U, hUo, hS⟩ := hSm.residualEq_isOpen
  obtain ⟨a, ha⟩ : U.Nonempty := by
    by_contra! h
    apply hc
    exact hS.mono fun x hx hxS => by simpa [h] using Eq.mp hx hxS
  have haNhds : ∀ᶠ z : V in 𝓝 0, z + a ∈ U :=
    (continuous_add_const a).continuousAt (by simpa only [zero_add] using hUo.mem_nhds ha)
  filter_upwards [haNhds] with z hz
  let τ : V ≃ₜ V := Homeomorph.addLeft z
  have hτ : (fun x => τ x ∈ S c) =ᶠ[residual V] (fun x => τ x ∈ U) :=
    (tendsto_residual_of_isOpenMap τ.continuous τ.isOpenMap).eventually hS
  have hres : {x : V | ((x ∈ S c) = (x ∈ U)) ∧ ((τ x ∈ S c) = (τ x ∈ U))} ∈ residual V :=
    hS.and hτ
  have hopen : IsOpen (U ∩ τ ⁻¹' U) := hUo.inter (hUo.preimage τ.continuous)
  obtain ⟨x, ⟨hx, hzx⟩, hxr⟩ := (dense_of_mem_residual hres).inter_open_nonempty _
    hopen ⟨a, ha, hz⟩
  have hxS := Eq.mpr hxr.1 hx
  have hzxS := Eq.mpr hxr.2 hzx
  change dist (L x) (c : ℂ) < ε / 2 at hxS
  change dist (L (z + x)) (c : ℂ) < ε / 2 at hzxS
  have heq : dist (L z) 0 = dist (L (z + x)) (L x) := by
    simpa only [zero_add, map_add] using (dist_add_right (L z) 0 (L x)).symm
  rw [heq]
  calc
    dist (L (z + x)) (L x) ≤ dist (L (z + x)) (c : ℂ) + dist (c : ℂ) (L x) :=
      dist_triangle _ _ _
    _ < ε := by rw [dist_comm (c : ℂ) (L x)]; linarith

variable {n : ℕ} {U O : Set (Fin n → ℂ)} {F : V → (Fin n → ℂ) → ℂ}

/-- Scalar meromorphy on a common domain propagates continuous linear evaluation from a
nonempty open patch to every point of that domain. -/
noncomputable def meromorphicLinearEvaluation
    (hO : IsOpen O) (hOne : O.Nonempty)
    (hF : ∀ v, IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (F v) U)
    (hpatch : ∀ z ∈ O, ∃ L : V →L[ℂ] ℂ, ∀ v, L v = F v z)
    (t : Fin n → ℂ) (ht : t ∈ U) :
    V →L[ℂ] ℂ := by
  have hmeas : Measurable (fun v => F v t) :=
    scalarMeromorphicSliceMeasurability (hF 0).1 (hF 0).2.1 hO hOne hF (by
      intro z hz
      obtain ⟨L, hL⟩ := hpatch z hz
      rw [← funext hL]
      exact L.continuous.measurable) t ht
  let L : V →ₗ[ℂ] ℂ :=
    { toFun := fun v => F v t
      map_add' x y := by
        have h := (hF (x + y)).eq_of_eqOn_isOpen ((hF x).add_sameDomain (hF y))
          hO hOne (by
            intro z hz _ _
            obtain ⟨L, hL⟩ := hpatch z hz
            change F (x + y) z = F x z + F y z
            rw [← hL, ← hL, ← hL, map_add]) t ht ht
        exact h
      map_smul' c x := by
        have h := (hF (c • x)).eq_of_eqOn_isOpen ((hF x).mul_const c) hO hOne (by
          intro z hz _ _
          obtain ⟨L, hL⟩ := hpatch z hz
          rw [← hL, ← hL, map_smul, smul_eq_mul, mul_comm]) t ht ht
        simpa only [RingHom.id_apply, smul_eq_mul, mul_comm] using h }
  exact ⟨L, continuous_of_measurable_linear L hmeas⟩

@[simp] theorem meromorphicLinearEvaluation_apply
    (hO : IsOpen O) (hOne : O.Nonempty)
    (hF : ∀ v, IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (F v) U)
    (hpatch : ∀ z ∈ O, ∃ L : V →L[ℂ] ℂ, ∀ v, L v = F v z)
    (t : Fin n → ℂ) (ht : t ∈ U) (v : V) :
    meromorphicLinearEvaluation hO hOne hF hpatch t ht v = F v t :=
  rfl

end Langlands.Analysis.Meromorphic
