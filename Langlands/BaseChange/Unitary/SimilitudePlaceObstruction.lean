import Langlands.BaseChange.Unitary.SimilitudePlaceInsertion
import Langlands.BaseChange.Unitary.SimilitudeNormFibreCohomologyCoordinates

/-! # The obstruction is determined by local norm coordinates -/

noncomputable section

open NumberField Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.ClassFieldTheory.Global Langlands.Global.AdelicFunctoriality
open Langlands.Algebra (tensorNormUnits tensorNormUnits_naturality)
open scoped TensorProduct NumberField

namespace Langlands.BaseChange.Unitary.SimilitudeTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000

variable {k : Type} [Field k] [NumberField k]

section Convergence

open Filter _root_.Topology
open scoped RestrictedProduct Classical

private theorem tendsto_placeProduct_val (x : Ideles k) (u : Place k → Ideles k)
    (hu : ∀ i, adeleProjection k i (u i).val = adeleProjection k i x.val)
    (hv : ∀ i j, j ≠ i → adeleProjection k j (u i).val = 1) :
    Tendsto (fun s : Finset (Place k) => (∏ i ∈ s, u i).val) atTop (𝓝 x.val) := by
  let f (s : Finset (Place k)) := (∏ i ∈ s, u i).val
  have he (s : Finset (Place k)) (v : Place k) :
      adeleProjection k v (f s) = if v ∈ s then adeleProjection k v x.val else 1 := by
    change adeleProjection k v (Units.coeHom _ (∏ i ∈ s, u i)) = _
    rw [map_prod, map_prod]
    by_cases h : v ∈ s
    · rw [ite_eq_left h, Finset.prod_eq_single_of_mem v h, Units.coeHom_apply, hu]
      exact fun i _ hi => hv i v hi.symm
    · rw [ite_eq_right h]
      exact Finset.prod_eq_one fun i hi => hv i v (fun e => h (e.symm ▸ hi))
  have hloc (i : Place k) :
      Tendsto (fun s => adeleProjection k i (f s)) atTop (𝓝 (adeleProjection k i x.val)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({i} : Finset (Place k))] with s hs
    rw [he, ite_eq_left (hs (Finset.mem_singleton_self i))]
  have hi : Tendsto (fun s => (f s).1) atTop (𝓝 x.val.1) :=
    tendsto_pi_nhds.mpr fun w => hloc (.inl w)
  let S : Set (Langlands.Global.FinitePlace k) := {v | x.val.2 v ∈ v.adicCompletionIntegers k}
  have hS : cofinite ≤ 𝓟 S := le_principal_iff.mpr x.val.2.cofinite_mem_adicCompletionIntegers
  have hm (s : Finset (Place k)) (v : Langlands.Global.FinitePlace k) (hv : v ∈ S) :
      (f s).2 v ∈ v.adicCompletionIntegers k := by
    change adeleProjection k (.inr v) (f s) ∈ _
    rw [he]
    split
    · exact hv
    · exact one_mem _
  let g (s : Finset (Place k)) : Πʳ v : Langlands.Global.FinitePlace k,
      [v.adicCompletion k, v.adicCompletionIntegers k]_[𝓟 S] :=
    ⟨fun v => (f s).2 v, eventually_principal.mpr (hm s)⟩
  let y : Πʳ v : Langlands.Global.FinitePlace k,
      [v.adicCompletion k, v.adicCompletionIntegers k]_[𝓟 S] :=
    ⟨fun v => x.val.2 v, eventually_principal.mpr fun _ h => h⟩
  have hg : Tendsto g atTop (𝓝 y) := by
    apply RestrictedProduct.isEmbedding_coe_of_principal.tendsto_nhds_iff.mpr
    exact tendsto_pi_nhds.mpr fun v => hloc (.inr v)
  exact hi.prodMk_nhds (((RestrictedProduct.continuous_inclusion hS).tendsto y).comp hg)

/-- Continuity suffices to test vanishing one place at a time. -/
theorem map_eq_one_of_single_components {G : Type} [Group G] [TopologicalSpace G] [T2Space G]
    (χ : Ideles k →* G) (hχ : Continuous χ) (x : Ideles k)
    (h : ∀ i : Place k, ∃ y : Ideles k, χ y = 1 ∧
      Units.map (adeleProjection k i).toMonoidHom y = Units.map (adeleProjection k i).toMonoidHom x ∧
      ∀ j, j ≠ i → Units.map (adeleProjection k j).toMonoidHom y = 1) : χ x = 1 := by
  choose u hu he hv using h
  have ht : HasProd u x := by
    apply Units.isInducing_embedProduct.tendsto_nhds_iff.mpr
    refine (tendsto_placeProduct_val x u (fun i => congrArg Units.val (he i))
      (fun i j hji => congrArg Units.val (hv i j hji))).prodMk_nhds ?_
    have hi := tendsto_placeProduct_val x⁻¹ (fun i => (u i)⁻¹)
      (fun i => congrArg Units.val (show Units.map (adeleProjection k i).toMonoidHom (u i)⁻¹ =
        Units.map (adeleProjection k i).toMonoidHom x⁻¹ by rw [map_inv, he, map_inv]))
      (fun i j hji => congrArg Units.val (show Units.map (adeleProjection k j).toMonoidHom (u i)⁻¹ =
        1 by rw [map_inv, hv i j hji, inv_one]))
    simp only [Finset.prod_inv_distrib] at hi
    exact (MulOpposite.continuous_op.tendsto _).comp hi
  refine tendsto_nhds_unique ((hχ.tendsto x).comp ht) (tendsto_const_nhds.congr ?_)
  intro s
  exact (show (∏ i ∈ s, u i) ∈ χ.ker from χ.ker.prod_mem fun i _ => hu i).symm

end Convergence

variable {K P : Type} [Field K] [NumberField K] [Field P] [NumberField P]
  [Algebra k K] [Algebra K P] [FiniteDimensional K P]

private local instance quadraticFiniteDimensional {F E : Type} [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] : FiniteDimensional F E :=
  .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)

private local instance quadraticAbelian {F E : Type} [Field F] [Field E] [CharZero F]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] : IsAbelianGalois F E where
  is_comm := ⟨fun x y => (IsCyclic.commGroup (α := E ≃ₐ[F] E)).mul_comm x y⟩

variable {M : Type} [Field M] [NumberField M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  {n l : ℕ} (a : SimilitudeNormCohomologyMaps k K P M n l)

local notation "obs" => normObstructionQuotient k K P
local notation "ea" => normQuotientEquivAdelic k K P
local notation "N" => tensorNormUnits k K (Adeles k)
local notation "χ" => (Artin.arithmeticFiniteArtin k M).comp (ideleClassMap k).toMonoidHom

private theorem cocentre_tensor [FiniteDimensional k K] (x : (FixedAlgebra k K (Adeles k))ˣ) :
    a.cocentre (obs (ea (QuotientGroup.mk x))) = if 2 ∣ n then χ (N x) else 1 := by
  let u := Units.map (numberFieldAdeleTensorEquiv k K).toMonoidHom x
  change a.cocentre (similitudeObstructionOfIdele k K P u) = _
  rw [a.cocentre_mk, numberFieldAdeleTensorNormUnits_eq]
  rfl

include a in
/-- Classes vanishing in all local quotients have trivial obstruction. -/
theorem obstruction_eq_one_of_local (c : NormQuotient k K P (Adeles k))
    (hc : ∀ v : Place k, normQuotientMap (adeleProjection k v) c = 1) : obs (ea c) = 1 := by
  let : FiniteDimensional k K := Module.Finite.of_restrictScalars_finite ℚ k K
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ c
  apply a.cocentreInjective
  rw [map_one]
  change a.cocentre (obs (ea (QuotientGroup.mk x))) = _
  rw [cocentre_tensor a]
  split
  next hn =>
    apply map_eq_one_of_single_components (χ)
      ((Artin.arithmeticFiniteArtin_continuous k M).comp (ideleClassMap k).continuous)
    intro i
    have hi : (QuotientGroup.mk (Units.map (fixedMap K (adeleProjection k i)).toMonoidHom x) :
        NormQuotient k K P (placeCompletion k i)) = 1 := hc i
    obtain ⟨y, hy⟩ := (QuotientGroup.eq_one_iff _).mp hi
    obtain ⟨z, hz, hz'⟩ := exists_ambient_atPlace k K P i y
    let b := resolution k K P (Adeles k) z
    refine ⟨N b, ?_, ?_, fun j hj => ?_⟩
    · have hq : (QuotientGroup.mk b : NormQuotient k K P (Adeles k)) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr ⟨z, rfl⟩
      have h := cocentre_tensor a b
      rw [hq, map_one, map_one, map_one, ite_eq_left hn] at h
      exact h.symm
    · rw [← tensorNormUnits_naturality, ← tensorNormUnits_naturality]
      exact congrArg (tensorNormUnits k K (placeCompletion k i))
        ((resolution_map (adeleProjection k i) z).symm.trans
          ((congrArg (resolution k K P (placeCompletion k i)) hz).trans hy))
    · rw [← tensorNormUnits_naturality]
      have h := resolution_map (adeleProjection k j) z
      rw [hz' j hj, map_one] at h
      exact (congrArg (tensorNormUnits k K (placeCompletion k j)) h.symm).trans (map_one _)
  next => rfl

include a in
theorem obstruction_eq_of_local (c d : NormQuotient k K P (Adeles k))
    (h : ∀ v : Place k, normQuotientMap (adeleProjection k v) c =
      normQuotientMap (adeleProjection k v) d) : obs (ea c) = obs (ea d) := by
  apply div_eq_one.mp
  rw [← map_div (obs), ← map_div (ea)]
  exact obstruction_eq_one_of_local a _ fun i => by rw [map_div, h i, div_self']

end Langlands.BaseChange.Unitary.SimilitudeTorus
