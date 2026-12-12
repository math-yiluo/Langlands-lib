import Langlands.BaseChange.Unitary.SimilitudeRegularOrbitClosed
import Langlands.BaseChange.RegularMatrixSlice
import Langlands.HarmonicAnalysis.UnitConjugation.LieConjugationSliceSubmersion
import Langlands.HarmonicAnalysis.UnitConjugation.RegularCentralizerEta

/-! # Small conjugation slices for regular matrix products -/

open Filter Function Langlands.BaseChange Langlands.HarmonicAnalysis.UnitConjugation
open Langlands.GaloisCohomology.Local Polynomial Set Topology
open scoped Matrix.Norms.Operator

open private image_mem_nhds_of_surjective_strictFDeriv from
  Langlands.HarmonicAnalysis.UnitConjugation.LieConjugationSliceSubmersion

namespace Langlands.BaseChange.Unitary.UnramifiedUnitaryDatum

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem eventually_matrix_conjugate_into_commutant {K : Type*} [Field K]
    [TopologicalSpace K] [ValuativeRel K] [IsNonarchimedeanLocalField K] {n : ℕ}
    (x : Matrix.GeneralLinearGroup (Fin n) K) (hx : x.val.charpoly.Separable)
    {U V : Set (Matrix.GeneralLinearGroup (Fin n) K)}
    (hU : U ∈ 𝓝 1) (hV : V ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∃ a ∈ U, ∃ z ∈ V, Commute z x ∧ a * z * a⁻¹ = y := by
  let := LocalGalois.localNormedField K
  let := LocalGalois.localNormedField_complete K
  let M := Matrix (Fin n) (Fin n) K
  let B := Subalgebra.centralizer K ({x.val} : Set M)
  let s : B := ⟨x.val, (IdempotentCentralizer.mem_centralizer_singleton_iff K).2 rfl⟩
  have hspan : B.toSubmodule ⊔ (adjointEndomorphism K s.val).range = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro y
    obtain ⟨a, c, hc⟩ := exists_commutator_add_powers x.val hx y
    let b := ∑ i : Fin n, c i • x.val ^ (i : ℕ)
    have hb : b ∈ B := Submodule.sum_mem B.toSubmodule fun i _ =>
      Submodule.smul_mem B.toSubmodule _ (B.pow_mem s.property _)
    refine Submodule.mem_sup.mpr ⟨b, hb, _, ⟨-a, rfl⟩, ?_⟩
    rw [adjointEndomorphism_apply, mul_neg, neg_mul]
    change b + (-(x.val * a) - -(a * x.val)) = y
    rw [← hc]
    abel
  have hf := hasStrictFDerivAt_lieConjugationMap_one B s
  have h₀ : lieConjugationMap B (1, s) = x.val := by simp [lieConjugationMap, s]
  have he : IsOpenEmbedding (Units.val : Mˣ → M) :=
    finiteAlgebra_isOpenEmbedding_unitsVal (F := K)
  have hUA : (Units.val : Mˣ → M) '' U ∈ 𝓝 (1 : M) := he.isOpenMap.image_mem_nhds hU
  have hVA : (Units.val : Mˣ → M) '' V ∈ 𝓝 x.val := he.isOpenMap.image_mem_nhds hV
  let W : Set (M × B) := ((Units.val : Mˣ → M) '' U) ×ˢ (Subtype.val ⁻¹' (Units.val '' V))
  have hW : W ∈ 𝓝 ((1 : M), s) := by
    rw [nhds_prod_eq]
    exact prod_mem_prod hUA (continuous_subtype_val.continuousAt.preimage_mem_nhds hVA)
  have hI : lieConjugationMap B '' W ∈ 𝓝 x.val := by
    rw [← h₀]
    exact image_mem_nhds_of_surjective_strictFDeriv hf
      (surjective_lieConjugationDifferential B s hspan) hW
  filter_upwards [Units.continuous_val.continuousAt.eventually hI] with y hy
  obtain ⟨⟨a, z⟩, ⟨⟨g, hg, rfl⟩, ⟨t, ht, htz⟩⟩, h⟩ := hy
  have htz' : t.val = z.val := htz
  refine ⟨g, hg, t, ht, Commute.units_of_val ?_, Units.ext ?_⟩
  · rw [htz']
    exact ((IdempotentCentralizer.mem_centralizer_singleton_iff K).1 z.property).symm
  · change g.val * t.val * (g⁻¹).val = y.val
    rw [htz', ← Ring.inverse_unit]
    exact h

private theorem box_of_mem_nhds {ι : Type*} {A : ι → Type*} [∀ i, TopologicalSpace (A i)]
    {x : ∀ i, A i} {U : Set (∀ i, A i)} (hU : U ∈ 𝓝 x) :
    ∃ V : ∀ i, Set (A i), (∀ i, V i ∈ 𝓝 (x i)) ∧ Set.pi univ V ⊆ U := by
  rw [nhds_pi] at hU
  obtain ⟨I, -, V, hV, hVU⟩ := Filter.mem_pi.mp hU
  exact ⟨V, hV, fun _ hy => hVU (fun i _ => hy i (mem_univ i))⟩

variable {n : ℕ} (C : UnramifiedUnitaryDatum n)

/-- Every sufficiently nearby unit can be conjugated into the regular
commutant by a conjugator and a slice point in prescribed neighbourhoods. -/
theorem eventually_conjugate_into_regularCommutant {x : C.H} (hx : C.IsRegularSemisimple x)
    {U V : Set C.H} (hU : U ∈ 𝓝 1) (hV : V ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∃ a ∈ U, ∃ z ∈ V, Commute z x ∧ a * z * a⁻¹ = y := by
  let e : C.H ≃ₜ* (∀ w, Matrix.GeneralLinearGroup (Fin n) (C.B w)) := ContinuousMulEquiv.piUnits
  have hU' : e.symm ⁻¹' U ∈ 𝓝 1 := by
    apply e.symm.continuous.continuousAt.preimage_mem_nhds
    change U ∈ 𝓝 (e.symm 1)
    rwa [map_one]
  have hV' : e.symm ⁻¹' V ∈ 𝓝 (e x) := by
    apply e.symm.continuous.continuousAt.preimage_mem_nhds
    change V ∈ 𝓝 (e.symm (e x))
    rwa [e.symm_apply_apply]
  obtain ⟨U', hU', hUsub⟩ := box_of_mem_nhds hU'
  obtain ⟨V', hV', hVsub⟩ := box_of_mem_nhds hV'
  have hcomp (w : C.W) : ∀ᶠ y in 𝓝 x,
      ∃ a ∈ U' w, ∃ z ∈ V' w, Commute z (e x w) ∧ a * z * a⁻¹ = e y w :=
    ((continuous_apply w).comp e.continuous).continuousAt.eventually
      (eventually_matrix_conjugate_into_commutant (e x w) (hx w) (hU' w) (hV' w))
  filter_upwards [eventually_all.mpr hcomp] with y hy
  choose a ha z hz hcomm hconj using hy
  refine ⟨e.symm a, hUsub (fun w _ => ha w), e.symm z, hVsub (fun w _ => hz w), ?_, ?_⟩
  · apply e.injective
    simp only [map_mul, e.apply_symm_apply]
    exact funext fun w => (hcomm w).eq
  · apply e.injective
    simp only [map_mul, map_inv, e.apply_symm_apply]
    exact funext hconj

private theorem finite_commuting_charpoly_fibre {K : Type*} [Field K] {m : ℕ}
    (x : Matrix (Fin m) (Fin m) K) (hx : x.charpoly.Separable) :
    {y | Commute y x ∧ y.charpoly = x.charpoly}.Finite := by
  let A := AdjoinRoot x.charpoly
  let e : A →ₐ[K] Matrix (Fin m) (Fin m) K := charpolyRootEvaluation x
  have h := regularMatrixCentralizerAlgebra K m x hx
  let : Algebra.Etale K A := h.1
  let : IsReduced A := Algebra.FormallyUnramified.isReduced_of_field K A
  let : Module.Finite K A := x.charpoly_monic.finite_adjoinRoot
  refine ((finite_setOf_aeval_eq_zero (C := A) K x.charpoly_monic.ne_zero).image e).subset ?_
  rintro y ⟨hy, hχ⟩
  obtain ⟨a, rfl⟩ := (h.2.2.2 y).mpr hy
  refine ⟨a, h.2.2.1 ?_, rfl⟩
  change e (aeval a x.charpoly) = e 0
  rw [← aeval_algHom_apply, map_zero]
  exact (congrArg (aeval (e a)) hχ.symm).trans (Matrix.aeval_self_charpoly _)

/-- A small ambient conjugator whose conjugate of a regular matrix lies in the
original commutant must commute with the matrix. -/
theorem eventually_commute_of_conj_commute {x : C.H} (hx : C.IsRegularSemisimple x) :
    ∀ᶠ a : C.H in 𝓝 1, Commute (a * x * a⁻¹) x → Commute a x := by
  let Y (w : C.W) := {y | Commute y (x.val w) ∧ y.charpoly = (x.val w).charpoly}
  have hcomp (w : C.W) : ∀ᶠ a : C.H in 𝓝 1,
      (a * x * a⁻¹).val w ∈ Y w → (a * x * a⁻¹).val w = x.val w := by
    let : T2Space (C.B w) := HarmonicAnalysis.GeneralLocalField.t2Space (C.B w)
    have hfin : (Y w).Finite := finite_commuting_charpoly_fibre _ (hx w)
    let f (a : C.H) := (a * x * a⁻¹).val w
    have hf : Continuous f :=
      ((continuous_apply w).comp Units.continuous_val).comp
        ((continuous_id.mul continuous_const).mul continuous_inv)
    have h₀ : f 1 = x.val w := by simp [f]
    have hnear := (hfin.sdiff (t := {x.val w})).isClosed.isOpen_compl.mem_nhds
      (show f 1 ∉ Y w \ {x.val w} by simp [h₀])
    filter_upwards [hf.continuousAt.eventually hnear] with a ha hy
    by_contra he
    exact ha ⟨hy, he⟩
  filter_upwards [eventually_all.mpr hcomp] with a ha hcomm
  change a * x = x * a
  rw [← mul_inv_eq_iff_eq_mul]
  apply Units.ext
  funext w
  refine ha w ⟨?_, ?_⟩
  · exact congrFun hcomm.units_val.eq w
  · let aw := ContinuousMulEquiv.piUnits a w
    change (aw.val * x.val w * (aw⁻¹).val).charpoly = (x.val w).charpoly
    rw [Matrix.coe_units_inv, Matrix.charpoly_units_conj]

end

end Langlands.BaseChange.Unitary.UnramifiedUnitaryDatum
