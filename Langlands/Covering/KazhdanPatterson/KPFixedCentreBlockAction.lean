import Langlands.TraceFormula.RestrictedTensor.Trace
import Langlands.TraceFormula.RestrictedTensor.LocalProduct
import Langlands.Representation.Unitary.FixedVectorOperatorAlgebra

/-! # Product integration with an outside compact level -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis TraceFormula.RestrictedTensor UnitaryOccurrence
open scoped InnerProductSpace

variable {A E K H : Type} [Group A]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [CompactSpace K]
  (π : A →* (E →L[ℂ] E)) (hn : ∀ a x, ‖π a x‖ = ‖x‖)
  (j : K →* A) (ν : Measure K) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

omit [SecondCountableTopology K] in
include hn in
/-- The probability average over a compact parameter group projects to
vectors fixed by its image. -/
theorem kpCompactAverage_projection (hc : ∀ x, Continuous (fun k => π (j k) x)) (x : E) :
    (∫ k, π (j k) x ∂ν) = (fixedSpace π j.range).starProjection x := by
  have hi : Integrable (fun k => π (j k) x) ν :=
    (hc x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf : (∫ k, π (j k) x ∂ν) ∈ fixedSpace π j.range := by
    rw [mem_fixedSpace]
    rintro _ ⟨k, rfl⟩
    rw [← (π (j k)).integral_comp_comm hi, ← integral_mul_left_eq_self (fun l => π (j l) x) k]
    exact integral_congr_ae (ae_of_all _ fun l => by dsimp only; rw [map_mul, map_mul]; rfl)
  have hu : ∀ a x y, ⟪π a x, π a y⟫_ℂ = ⟪x, y⟫_ℂ := fun a =>
    (LinearMap.norm_map_iff_inner_map_map (π a)).mp (hn a)
  rw [← Submodule.starProjection_eq_self_iff.mpr hf,
    ← (fixedSpace π j.range).starProjection.integral_comp_comm hi]
  have he (k : K) : (fixedSpace π j.range).starProjection (π (j k) x) =
      (fixedSpace π j.range).starProjection x :=
    congrArg Subtype.val (proj_map_of_mem hu (show j k ∈ j.range from ⟨k,rfl⟩) x)
  simp [he]

variable {n : ℕ} {G : Fin n → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [∀ i, SecondCountableTopology (G i)] [∀ i, LocallyCompactSpace (G i)]
  (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsHaarMeasure]
  (ι : ∀ i, G i →* A) (hc : ∀ i x, Continuous fun g => π (ι i g) x)
  {V : Fin n → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {ρ : ∀ i, Representation ℂ (G i) (V i)} (hρ : ∀ i, IsSmooth (ρ i))
  (hsep : ∀ i, OccurrencesSeparate π (ι i) (ρ i))
  (hcomm : ∀ i l, i ≠ l → ∀ g h, Commute (π (ι i g)) (π (ι l h)))


include hsep hcomm in
private theorem finite_action (R : (∀ i, G i) →* (E →L[ℂ] E)) (hr : ∀ z x, ‖R z x‖ = ‖x‖)
    (hR : ∀ x, Continuous (fun z => R z x)) (he : ∀ i g, R (Pi.mulSingle i g) = π (ι i g))
    (f : ∀ i, SchwartzBruhat (G i)) :
    integrate (Measure.pi μ) R hr (fun x => (hR x).aestronglyMeasurable)
      (fun z => ∏ i, f i (z i)) = localProd μ π ι hn hc hρ Finset.univ.toList
        (fun i => Hecke.integratedAction (μ i) (ρ i) (hρ i) (f i)) := by
  have hp : (List.finRange n).Perm Finset.univ.toList :=
    (List.perm_ext_iff_of_nodup (List.nodup_finRange _) (Finset.nodup_toList _)).mpr fun i => by simp
  rw [integrate_finProduct n G μ R hr hR (fun i => f i),
    ← localProd_perm μ π ι hn hc hρ hsep hcomm hp (List.nodup_finRange _) (fun i _ => ⟨f i, rfl⟩)]
  unfold localProd
  apply congrArg List.prod
  refine List.map_congr_left fun i _ => ?_
  erw [localOperator_integratedAction _ _ _ _ _ _ (hsep i), integrate_eq _ _ _ _ _ ((f i).integrable (μ i))]
  exact ContinuousLinearMap.ext fun x => integral_congr_ae (ae_of_all _ fun g => by
    change f i g • R (Pi.mulSingle i g) x = f i g • π (ι i g) x
    rw [he])

variable [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] (α : Measure H) [SigmaFinite α]

/-- A product weight, constant in the outside level coordinate. -/
def kpBlockWeight (f : ∀ i, SchwartzBruhat (G i)) (b : H → ℂ) (z : (∀ i, G i) × H × K) : ℂ :=
  (∏ i, f i (z.1 i)) * b z.2.1

include hsep hcomm in
theorem kpBlockWeight.action (R : (∀ i, G i) × H × K →* (E →L[ℂ] E))
    (hr : ∀ z x, ‖R z x‖ = ‖x‖) (hR : ∀ x, Continuous (fun z => R z x))
    (he : ∀ i g, R (Pi.mulSingle i g, 1, 1) = π (ι i g))
    (hj : ∀ k, R (1, 1, k) = π (j k))
    (f : ∀ i, SchwartzBruhat (G i)) (b : H → ℂ) (hb : Integrable b α)
    (X : E →L[ℂ] E) (hX : ∀ x, X x = ∫ h, b h • R (1, h, 1) x ∂α) (x : E) :
    (∫ z, kpBlockWeight f b z • R z x ∂(Measure.pi μ).prod (α.prod ν)) =
      (localProd μ π ι hn hc hρ Finset.univ.toList
        (fun i => Hecke.integratedAction (μ i) (ρ i) (hρ i) (f i)) ∘L
        (X ∘L (fixedSpace π j.range).starProjection)) x := by
  let r := R.comp (MonoidHom.inr (∀ i, G i) (H × K))
  have rn := fun z => hr (1, z)
  have rc : ∀ y, Continuous (fun z => r z y) := fun y =>
    (hR y).comp (continuous_const.prodMk continuous_id)
  let C := fun _ : K => (1 : ℂ)
  have hi : Integrable C ν := integrable_const _
  have ht : Integrable (fun z : (∀ i, G i) => ∏ i, f i (z i)) (Measure.pi μ) :=
    Integrable.fintype_prod_dep (f := fun i => ⇑(f i)) fun i => (f i).integrable _
  have hk : ∀ y, Continuous (fun k => π (j k) y) := by
    intro y
    simp_rw [← hj]
    exact (hR y).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have ha := integrate_prod (Measure.pi μ) (α.prod ν) R hr hR
    (fun z => ∏ i, f i (z i)) (fun z => b z.1 * C z.2)
  erw [integrate_eq _ _ _ _ _ (ht.mul_prod (hb.mul_prod hi)),
    finite_action π hn μ ι hc hρ hsep hcomm (R.comp (MonoidHom.inl (∀ i, G i) (H × K)))
      (fun z => hr (z,1)) (fun y => (hR y).comp (continuous_id.prodMk continuous_const)) he f,
    integrate_prod α ν r rn rc b C, integrate_eq _ _ _ _ _ hb, integrate_eq _ _ _ _ _ hi] at ha
  have hx := DFunLike.congr_fun ha x
  simp only [Analysis.integratedIsometricAction_apply, mul_apply_eq_comp, C, mul_one] at hx
  refine hx.trans ?_
  change (localProd μ π ι hn hc hρ Finset.univ.toList
    (fun i => Hecke.integratedAction (μ i) (ρ i) (hρ i) (f i)))
    (∫ h, b h • R (1, h, 1) (∫ k, (1 : ℂ) • R (1, 1, k) x ∂ν) ∂α) = _
  simp_rw [one_smul, hj, kpCompactAverage_projection π hn j ν hk, ← hX]
  rfl

end Langlands.KazhdanPatterson
