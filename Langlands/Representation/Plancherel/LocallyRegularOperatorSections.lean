import Langlands.Representation.Plancherel.UnitaryRegularOperatorSections

/-! # Finite smooth families from local regular operator values -/

noncomputable section

open scoped ContDiff NNReal

namespace Langlands.Plancherel

open UnramifiedOperatorFamily

universe uG uI uJ uV uW

variable {J : Type uJ} [Fintype J]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- Local finite smooth expansions on the compact torus give one finite smooth
expansion on the whole torus. The coefficient space needs no topology. -/
private theorem mem_finiteSmoothFamilies_of_local_expansions
    (F : (J → Circle) → V)
    (h : ∀ z₀, ∃ (U : Set (J → Circle)) (n : ℕ)
      (f : Fin n → (J → Circle) → ℂ) (v : Fin n → V),
      IsOpen U ∧ z₀ ∈ U ∧
      (∀ i, ContDiffOn ℝ ∞ (f i ∘ finiteTorusExp) (finiteTorusExp ⁻¹' U)) ∧
      ∀ z ∈ U, F z = ∑ i, f i z • v i) :
    F ∈ finiteSmoothFamilies J V := by
  classical
  choose U n f v hU hz hf hval using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun z _ => Set.mem_iUnion.mpr ⟨z, hz z⟩)
  let b := Module.Free.chooseBasis ℂ V
  let s := t.biUnion fun z => Finset.univ.biUnion fun i => (b.repr (v z i)).support
  have hcoord (w z : J → Circle) (hw : z ∈ U w) (j : Module.Free.ChooseBasisIndex ℂ V) :
      b.coord j (F z) = ∑ i, f w i z * b.coord j (v w i) := by
    rw [hval w z hw, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hsupport (z : J → Circle) : (b.repr (F z)).support ⊆ s := by
    obtain ⟨w, hwt, hw⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ z))
    intro j hj
    by_contra hjs
    have hvj (i : Fin (n w)) : b.coord j (v w i) = 0 :=
      Finsupp.notMem_support_iff.mp fun hi =>
        hjs (Finset.mem_biUnion.mpr ⟨w, hwt,
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩⟩)
    exact (Finsupp.mem_support_iff.mp hj)
      ((hcoord w z hw j).trans (by simp only [hvj, mul_zero, Finset.sum_const_zero]))
  let c (j : Module.Free.ChooseBasisIndex ℂ V) : smoothFiniteTorusFunctions J :=
    ⟨fun z => b.coord j (F z), by
      change ContDiff ℝ ∞ (fun x => b.coord j (F (finiteTorusExp x)))
      rw [contDiff_iff_contDiffAt]
      intro θ
      let w := finiteTorusExp θ
      have hnhds : (finiteTorusExp ⁻¹' U w) ∈ nhds θ :=
        ((hU w).preimage (isOpenQuotientMap_finiteTorusExp J).continuous).mem_nhds (hz w)
      have hlocal : ContDiffOn ℝ ∞
          (fun x => ∑ i, f w i (finiteTorusExp x) * b.coord j (v w i))
          (finiteTorusExp ⁻¹' U w) :=
        ContDiffOn.sum (fun i _ => (hf w i).mul contDiffOn_const)
      refine (hlocal.contDiffAt hnhds).congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with x hx
      exact hcoord w (finiteTorusExp x) hx j⟩
  have hsum : F = ∑ j ∈ s, fun z => (c j).val z • b j := by
    funext z
    simp only [Finset.sum_apply]
    calc
      F z = ∑ j ∈ (b.repr (F z)).support, b.repr (F z) j • b j := by
        simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
          (b.linearCombination_repr (F z)).symm
      _ = ∑ j ∈ s, (c j).val z • b j :=
        Finset.sum_subset (hsupport z) fun j _ hj => by
          change b.repr (F z) j • b j = 0
          rw [Finsupp.notMem_support_iff.mp hj, zero_smul]
  rw [hsum]
  exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨c j, b j, rfl⟩

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {I : Type uI} {ν : I → (G →* ℝ≥0ˣ)}
  {W : Type uW} [AddCommGroup W] [Module ℂ W]
  (e : unitaryUnramifiedCharacters ν ≃* (J → Circle))

set_option hygiene false in
local notation "χ" z => (⟨(e.symm z).val, (e.symm z).property.1⟩ : unramifiedCharacters ν)

/-- A compact operator family that locally has a regular denominator and
polynomial numerator sends finite smooth families to finite smooth families. -/
theorem locallyRegularOperator_mem_finiteSmoothFamilies
    (he : HasLaurentUnitaryCoordinates ν e)
    (hχ : Continuous (fun z => χ z))
    (T : (J → Circle) → V →ₗ[ℂ] W)
    (hT : ∀ z₀, ∃ (U : Set (unramifiedCharacters ν))
      (N : unramifiedCharacters ν → V →ₗ[ℂ] W) (b : unramifiedRegularFunctions ν),
      IsOpen U ∧ (χ z₀) ∈ U ∧ IsPolynomialOperatorOn Set.univ (fun z => N z.val) ∧
      (∀ z ∈ U, b.val z ≠ 0) ∧ ∀ z, (χ z) ∈ U → T z = (b.val (χ z))⁻¹ • N (χ z))
    {R : (J → Circle) → V} (hR : R ∈ finiteSmoothFamilies J V) :
    (fun z => T z (R z)) ∈ finiteSmoothFamilies J W := by
  have hfixed (v : V) : (fun z => T z v) ∈ finiteSmoothFamilies J W := by
    refine mem_finiteSmoothFamilies_of_local_expansions _ fun z₀ => ?_
    obtain ⟨U, N, b, hU, hz, hN, hb, hval⟩ := hT z₀
    obtain ⟨n, c, w, hc⟩ := hN v
    refine ⟨(fun z => χ z) ⁻¹' U, n,
      fun i z => (b.val (χ z))⁻¹ * (c i).val (χ z), w, hU.preimage hχ, hz, ?_, ?_⟩
    · intro i
      have hbs := isSmoothFiniteTorusFunction_unramifiedRegularFunction ν e he b
      have hcs := isSmoothFiniteTorusFunction_unramifiedRegularFunction ν e he (c i)
      exact (hbs.contDiffOn.inv fun θ hθ => hb (χ (finiteTorusExp θ)) hθ).mul hcs.contDiffOn
    · intro z hz
      have hcz := hc ⟨χ z, Set.mem_univ _⟩
      simp only at hcz
      rw [hval z hz, LinearMap.smul_apply, hcz, Finset.smul_sum]
      simp only [smul_smul]
  obtain ⟨n, f, v, hR⟩ := (mem_finiteSmoothFamilies_iff J V R).mp hR
  choose N c w hw using fun i : Fin n =>
    (mem_finiteSmoothFamilies_iff J W _).mp (hfixed (v i))
  let a (i : Fin n) (j : Fin (N i)) := f i * c i j
  have hsum : (fun z => T z (R z)) =
      ∑ i, ∑ j, fun z => (a i j).val z • w i j := by
    funext z
    simp only [Finset.sum_apply]
    rw [hR z, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hw i z, Finset.smul_sum]
    simp only [a, Subalgebra.coe_mul, Pi.mul_apply, smul_smul]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.subset_span ⟨a i j, w i j, rfl⟩

end Langlands.Plancherel
