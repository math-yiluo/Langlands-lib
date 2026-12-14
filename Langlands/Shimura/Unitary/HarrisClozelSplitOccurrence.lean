import Langlands.TraceFormula.RestrictedTensor.Unramified
import Langlands.Representation.Derivative.MirabolicProductRestrictionFactors

/-! # Joint occurrence for a pair of commuting local actions -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open MeasureTheory Langlands.HarmonicAnalysis Langlands.TraceFormula.RestrictedTensor
open scoped TensorProduct

namespace Langlands.Shimura.HarrisClozel

universe uA uG uE uV

variable {A : Type uA} [Group A]
  {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : A →* (E →L[ℂ] E)) (ι : G →* A) (hn : ∀ a x, ‖π a x‖ = ‖x‖)
  (hc : ∀ x, Continuous fun g => π (ι g) x)
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
  (hρ : IsAdmissible ρ) (hs : OccurrencesSeparate π ι ρ)
  (ψ : Module.Dual ℂ V) (hψ : ∀ v, IsHeckeOperator μ ρ hρ.1 (ψ.smulRight v))

omit [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] in
private theorem column_isHecke (hi : ρ.IsIrreducible)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) {u : V}
    (hr : IsRankOneAt ρ K ψ u) :
    ∀ v, IsHeckeOperator μ ρ hρ.1 (ψ.smulRight v) := by
  intro v
  obtain ⟨L, hL⟩ := hρ.1 v
  apply isHeckeOperator_of_isSmoothFiniteRank μ hρ hi
  refine isSmoothFiniteRank_smulRight (K ⊓ L) (hK.inter_right L.isClosed) ?_ ψ
    (fun k hk => hr.2 k hk.1)
  exact (Langlands.TraceFormula.RestrictedTensor.mem_fixedVectors_iff (ρ := ρ)).mpr fun k hk =>
    (Langlands.TraceFormula.RestrictedTensor.mem_fixedVectors_iff (ρ := ρ)).mp hL k hk.2

/-- The family of operators with common input functional `ψ`, acting in the
ambient Hilbert space via a local action. -/
def heckeColumn : V →ₗ[ℂ] (E →L[ℂ] E) where
  toFun v := localOperator μ π ι hn hc hρ.1 (ψ.smulRight v)
  map_add' v w := hs _ _ fun J hJ x => by
    simp only [add_apply]
    rw [localOperator_occurrence μ π ι hn hc hρ.1 (hψ _) hJ,
      localOperator_occurrence μ π ι hn hc hρ.1 (hψ _) hJ,
      localOperator_occurrence μ π ι hn hc hρ.1 (hψ _) hJ]
    simp only [LinearMap.smulRight_apply, smul_add, map_add]
  map_smul' c v := hs _ _ fun J hJ x => by
    simp only [RingHom.id_apply, smul_apply]
    rw [localOperator_occurrence μ π ι hn hc hρ.1 (hψ _) hJ,
      localOperator_occurrence μ π ι hn hc hρ.1 (hψ _) hJ]
    simp only [LinearMap.smulRight_apply, map_smul, smul_comm (ψ x) c]

local notation "C" => heckeColumn μ π ι hn hc hρ hs ψ hψ

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
theorem heckeColumn_occurrence (v : V) {J : V →ₗ[ℂ] E} (hJ : IsOccurrence π ι ρ J) (x : V) :
    C v (J x) = ψ x • J v := by
  exact (localOperator_occurrence μ π ι hn hc hρ.1 (hψ v) hJ x).trans (map_smul J (ψ x) v)

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
theorem heckeColumn_action (g : G) (v : V) : C (ρ g v) = π (ι g) ∘L C v := by
  apply hs
  intro J hJ x
  rw [ContinuousLinearMap.comp_apply, heckeColumn_occurrence μ π ι hn hc hρ hs ψ hψ _ hJ,
    heckeColumn_occurrence μ π ι hn hc hρ hs ψ hψ _ hJ, hJ, map_smul]

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
theorem heckeColumn_commute (a : A) (ha : ∀ g, a * ι g = ι g * a) (v : V) :
    π a ∘L C v = C v ∘L π a := by
  apply localOperator_commute μ π ι hn hc hρ.1 hs (hψ v)
  intro g
  exact (map_mul π a (ι g)).symm.trans ((congrArg π (ha g)).trans (map_mul π (ι g) a))

/-- A nonzero occurrence for one factor gives a nonzero operator with fixed
input functional in the ambient space. -/
theorem exists_heckeColumn_ne_zero (hi : ρ.IsIrreducible)
    (J : V →ₗ[ℂ] E) (hJ : IsOccurrence π ι ρ J) (hJ₀ : J ≠ 0) :
    ∃ (φ : Module.Dual ℂ V) (hφ : ∀ v, IsHeckeOperator μ ρ hρ.1 (φ.smulRight v))
      (w : V), heckeColumn μ π ι hn hc hρ hs φ hφ w ≠ 0 := by
  obtain ⟨w, hw⟩ : ∃ w, J w ≠ 0 := by
    by_contra! hz
    exact hJ₀ (LinearMap.ext hz)
  have hw₀ : w ≠ 0 := by rintro rfl; exact hw (map_zero J)
  obtain ⟨K, hK, φ, u, hr, hφu⟩ := exists_rankOne_of_ne_zero hρ.1 hw₀
  let hφ := column_isHecke μ hρ φ hi K hK hr
  refine ⟨φ, hφ, w, fun h => hw ?_⟩
  have ht := heckeColumn_occurrence μ π ι hn hc hρ hs φ hφ w hJ u
  rw [h, hφu, one_smul] at ht
  exact ht.symm

include μ hn hc hρ hs in
/-- Two commuting actions of `G` give a joint occurrence of the external
square, provided the same irreducible admissible representation occurs in the
first and its occurrences separate operators for both. -/
theorem exists_splitOccurrence (hi : ρ.IsIrreducible)
    (J : V →ₗ[ℂ] E) (hJ : IsOccurrence π ι ρ J) (hJ₀ : J ≠ 0)
    (κ : G →* A) (hs' : OccurrencesSeparate π κ ρ)
    (hcomm : ∀ g h, κ h * ι g = ι g * κ h) :
    ∃ L : PiTensorProduct ℂ (fun _ : Fin 2 => V) →ₗ[ℂ] E, L ≠ 0 ∧
      ∀ (g : Fin 2 → G) x, L (FiniteTensor.external (fun _ : Fin 2 => ρ) g x) =
        π (ι (g 0) * κ (g 1)) (L x) := by
  obtain ⟨φ, hφ, w, hw⟩ := exists_heckeColumn_ne_zero μ π ι hn hc hρ hs hi J hJ hJ₀
  let B := heckeColumn μ π ι hn hc hρ hs φ hφ
  obtain ⟨j, hj, z, hz⟩ : ∃ j : V →ₗ[ℂ] E, IsOccurrence π κ ρ j ∧ ∃ z, B w (j z) ≠ 0 := by
    by_contra! h
    exact hw (hs' _ 0 fun j hj z => h j hj z)
  let b : V →ₗ[ℂ] V →ₗ[ℂ] E :=
    { toFun := fun v => (B v).toLinearMap.comp j
      map_add' := fun v u => by ext x; simp only [map_add, LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe, LinearMap.add_apply, add_apply]
      map_smul' := fun c v => by ext x; simp only [map_smul, LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe, LinearMap.smul_apply, smul_apply, RingHom.id_apply] }
  let e := FiniteTensor.binaryLinearEquiv ℂ (fun _ : Fin 2 => V)
  let L := (TensorProduct.lift b).comp e.toLinearMap
  have hL (v : Fin 2 → V) : L (PiTensorProduct.tprod ℂ v) = B (v 0) (j (v 1)) := by
    simp only [L, e, LinearMap.comp_apply, LinearEquiv.coe_coe,
      FiniteTensor.binaryLinearEquiv_tprod, TensorProduct.lift.tmul]
    rfl
  refine ⟨L, ?_, fun g x => ?_⟩
  · intro h
    have H := hL ![w, z]
    rw [h] at H
    exact hz H.symm
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | smul_tprod c v =>
    have hb (g : G) (v : V) : B (ρ g v) = π (ι g) ∘L B v :=
      heckeColumn_action μ π ι hn hc hρ hs φ hφ g v
    have hc' : π (κ (g 1)) ∘L B (v 0) = B (v 0) ∘L π (κ (g 1)) :=
      heckeColumn_commute μ π ι hn hc hρ hs φ hφ _ (fun h => hcomm h (g 1)) _
    simp only [map_smul, FiniteTensor.external_tprod, hL, hb, hj (g 1) (v 1), map_mul,
      ContinuousLinearMap.comp_apply, mul_apply_eq_comp]
    rw [← ContinuousLinearMap.comp_apply (B (v 0)) (π (κ (g 1))), ← hc',
      ContinuousLinearMap.comp_apply]

end Langlands.Shimura.HarrisClozel
