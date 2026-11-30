import Langlands.Representation.CompactCentralCoefficientOrbitalStatement
import Langlands.Representation.Hecke.ActionIntegrand
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Schur averaging on the full central quotient

For a smooth finite-dimensional irreducible complex representation of a
topological group `G` with compact quotient `G ⧸ Subgroup.center G`, the
average of the conjugates `ρ (x⁻¹ * γ⁻¹ * x)` against a right-invariant
probability measure on the quotient is the scalar
`(finrank ℂ V)⁻¹ * trace (ρ γ⁻¹)`. Applying a smooth functional gives
`Langlands.Representation.CompactCentralCoefficientOrbitalStatement`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Representation

open MeasureTheory

/-- Conjugation `x ↦ x⁻¹ * γ * x` descends to the quotient by the centre,
because central elements commute with every conjugate of `γ`. -/
private def quotientConjugate {G : Type*} [Group G] (γ : G) :
    G ⧸ Subgroup.center G → G :=
  Quotient.lift (fun x => x⁻¹ * γ * x) fun a b h => by
    let z := a⁻¹ * b
    have hz : z ∈ Subgroup.center G := QuotientGroup.eq.mp (Quotient.sound h)
    have hb : b = a * z := by simp [z]
    have hc : Commute z (a⁻¹ * γ * a) :=
      ((Subgroup.mem_center_iff.mp hz) (a⁻¹ * γ * a)).symm
    calc
      a⁻¹ * γ * a = z⁻¹ * (a⁻¹ * γ * a) * z := by
        rw [hc.inv_left.eq]
        simp only [mul_assoc, inv_mul_cancel, mul_one]
      _ = b⁻¹ * γ * b := by rw [hb]; group

private theorem continuous_quotientConjugate {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (γ : G) : Continuous (quotientConjugate γ) :=
  (QuotientGroup.isQuotientMap_mk (Subgroup.center G)).continuous_iff.mpr
    ((continuous_inv.mul continuous_const).mul continuous_id)

/-- The inverse coefficient formula on a compact central quotient: integrating
the conjugates of `ρ γ⁻¹` over the centre quotient gives a scalar operator by
Schur's lemma, and comparing traces identifies the scalar as the trace of
`ρ γ⁻¹` divided by the dimension. -/
theorem compactCentralCoefficientOrbital.{uG, uV} :
    CompactCentralCoefficientOrbitalStatement.{uG, uV} := by
  intro G _ _ _ Q _ μ _ _ V _ _ _ ρ hρ hIrr γ
  classical
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  let : ρ.IsIrreducible := hIrr
  let : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  let b := Module.finBasis ℂ V
  let : NormedAddCommGroup V :=
    NormedAddCommGroup.induced V (Fin (Module.finrank ℂ V) → ℂ) b.equivFun b.equivFun.injective
  let : NormedSpace ℂ V := NormedSpace.induced ℂ V (Fin (Module.finrank ℂ V) → ℂ) b.equivFun
  let f (v : V) (q : Q) := ρ (quotientConjugate γ⁻¹ q) v
  have hcont (v : V) : Continuous (f v) :=
    (Hecke.orbitMap_locallyConstant ρ (hρ v)).continuous.comp
      (continuous_quotientConjugate γ⁻¹)
  have hint (v : V) : Integrable (f v) μ :=
    (hcont v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let A : Module.End ℂ V :=
    { toFun := fun v => ∫ q, f v q ∂μ
      map_add' := fun v w => by
        change (∫ q, ρ (quotientConjugate γ⁻¹ q) (v + w) ∂μ) = _
        simp only [map_add]
        exact integral_add (hint v) (hint w)
      map_smul' := fun c v => by
        change (∫ q, ρ (quotientConjugate γ⁻¹ q) (c • v) ∂μ) = _
        simp only [map_smul, RingHom.id_apply, integral_smul]
        rfl }
  have hcomm (h : G) (v : V) : A (ρ h v) = ρ h (A v) := by
    have heval : (∫ q, ρ h (f v q) ∂μ) = ρ h (∫ q, f v q ∂μ) :=
      (ρ h).toContinuousLinearMap.integral_comp_comm (hint v)
    change (∫ q, f (ρ h v) q ∂μ) = ρ h (∫ q, f v q ∂μ)
    rw [← heval,
      ← integral_mul_right_eq_self (μ := μ) (fun q => ρ h (f v q)) (QuotientGroup.mk h)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    induction q using Quotient.inductionOn with
    | h x =>
      change f (ρ h v) (QuotientGroup.mk x) =
        ρ h (f v (QuotientGroup.mk x * QuotientGroup.mk h))
      rw [← QuotientGroup.mk_mul]
      change ρ (x⁻¹ * γ⁻¹ * x) (ρ h v) = ρ h (ρ ((x * h)⁻¹ * γ⁻¹ * (x * h)) v)
      have heq : ((x⁻¹ * γ⁻¹ * x) * h) = h * ((x * h)⁻¹ * γ⁻¹ * (x * h)) := by group
      simpa only [ρ.map_mul, Module.End.mul_apply] using congrArg (fun g => ρ g v) heq
  let A' : ρ.IntertwiningMap ρ := A.intertwiningMap_of_isIntertwiningMap ρ ρ hcomm
  obtain ⟨s, hs⟩ :=
    (_root_.Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).2 A'
  have hAs : A = s • (1 : Module.End ℂ V) := by
    ext v
    exact (congrArg (fun B : ρ.IntertwiningMap ρ => B v) hs).symm
  have htrace (q : Q) : LinearMap.trace ℂ V (ρ (quotientConjugate γ⁻¹ q)) =
      LinearMap.trace ℂ V (ρ γ⁻¹) := by
    induction q using Quotient.inductionOn with
    | h x =>
      change LinearMap.trace ℂ V (ρ (x⁻¹ * γ⁻¹ * x)) = _
      simp only [ρ.map_mul]
      rw [LinearMap.trace_mul_cycle, ← ρ.map_mul,
        mul_inv_cancel, map_one, one_mul]
  have trace_eq_sum (B : Module.End ℂ V) :
      LinearMap.trace ℂ V B = ∑ i, b.coord i (B (b i)) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
    simp only [LinearMap.toMatrix_apply, Matrix.diag_apply, Module.Basis.coord_apply]
  have htrace_A : LinearMap.trace ℂ V A = LinearMap.trace ℂ V (ρ γ⁻¹) := by
    have hcoord (i : Fin (Module.finrank ℂ V)) :
        b.coord i (A (b i)) = ∫ q, b.coord i (f (b i) q) ∂μ :=
      ((b.coord i).toContinuousLinearMap.integral_comp_comm (hint (b i))).symm
    rw [trace_eq_sum A]
    simp_rw [hcoord]
    have hi (i : Fin (Module.finrank ℂ V)) : Integrable (fun q => b.coord i (f (b i) q)) μ := by
      have hc := (b.coord i).continuous_of_finiteDimensional.comp (hcont (b i))
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_finsetSum Finset.univ (fun i _ => hi i)]
    have hsum (q : Q) : (∑ i, b.coord i (f (b i) q)) = LinearMap.trace ℂ V (ρ γ⁻¹) := by
      rw [← htrace q, trace_eq_sum]
    simp_rw [hsum]
    simp
  have hd : (Module.finrank ℂ V : ℂ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := V)).ne'
  have hs_eq : s = (Module.finrank ℂ V : ℂ)⁻¹ * LinearMap.trace ℂ V (ρ γ⁻¹) := by
    rw [hAs, map_smul, LinearMap.trace_one, smul_eq_mul] at htrace_A
    rw [← htrace_A, mul_comm s, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  intro v ℓ
  let c (q : Q) := ℓ.val (f v q)
  refine ⟨c, fun x => ?_, ?_, ?_⟩
  · change ℓ.val (ρ (x⁻¹ * γ⁻¹ * x) v) = ℓ.val (ρ (x⁻¹ * γ * x)⁻¹ v)
    congr 3
    group
  · have hc : Continuous c := ℓ.val.continuous_of_finiteDimensional.comp (hcont v)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · rw [show (∫ q, c q ∂μ) = ℓ.val (A v) from
      ℓ.val.toContinuousLinearMap.integral_comp_comm (hint v), hAs]
    simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul, smul_eq_mul, hs_eq]
    ring

end Langlands.Representation
