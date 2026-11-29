import Langlands.JacquetLanglands.DivisionRegularDensity
import Langlands.JacquetLanglands.LocalValueComparison
import Langlands.Algebra.ReducedNorm
import Langlands.Representation.Character.FiniteFamilyProof

/-!
# Linear independence of the characters of `Dˣ` on the regular set

The traces of finitely many pairwise inequivalent irreducible finite-dimensional smooth
representations of the units of a central division algebra over a nonarchimedean local field of
characteristic zero are linearly independent as functions on the regular elements.
-/

noncomputable section

namespace Langlands.JacquetLanglands

open MeasureTheory HarmonicAnalysis Langlands.CentralSimple

universe u uG uW uX

/-- The kernel of a finite-dimensional smooth representation is open. -/
theorem isOpen_setOf_eq_one {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {W : Type uW}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : Representation ℂ G W)
    (hρ : IsSmooth ρ) : IsOpen {g : G | ρ g = 1} := by
  let b := Module.finBasis ℂ W
  have he : {g : G | ρ g = 1} = ⋂ i, {g : G | ρ g (b i) = ρ 1 (b i)} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, map_one, Module.End.one_apply]
    constructor
    · intro h i
      rw [h, Module.End.one_apply]
    · intro h
      exact b.ext fun i => h i
  rw [he]
  exact isOpen_iInter_of_finite fun i =>
    (Hecke.orbitMap_locallyConstant ρ (hρ (b i))).isOpen_fiber _

/-- The reduced degree of `D` is `n` when `D` has dimension `n ^ 2`. -/
theorem reducedDegree_eq_of_finrank {F : Type u} [Field F] {D : Type u} [DivisionRing D]
    [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D] {n : ℕ}
    (h : Module.finrank F D = n ^ 2) : reducedDegree F D = n := by
  have hspec := (reducedNorm_degree_spec F D).2
  rw [h, ← pow_two] at hspec
  exact (Nat.pow_left_injective two_ne_zero hspec).symm

/-- A central division algebra of dimension `n ^ 2` has `n > 0`. -/
theorem pos_of_finrank_eq_sq {F : Type u} [Field F] {D : Type u} [DivisionRing D]
    [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D] {n : ℕ}
    (h : Module.finrank F D = n ^ 2) : 0 < n := by
  rw [← reducedDegree_eq_of_finrank h]
  exact (reducedNorm_degree_spec F D).1

section LocalValue

variable {X : Type uX} [TopologicalSpace X] [MeasurableSpace X]

/-- Local values of distributions add up in finite linear combinations. -/
theorem hasLocalValue_sum {ι : Type*} (s : Finset ι) (μ : Measure X) (Θ : ι → Distribution X)
    (a v : ι → ℂ) (x : X) (h : ∀ i ∈ s, HasLocalValue μ (Θ i) x (v i)) :
    HasLocalValue μ (∑ i ∈ s, a i • Θ i) x (∑ i ∈ s, a i * v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Set.univ, isOpen_univ, trivial, fun f _ => ?_⟩
    simp
  | insert j s hj ih =>
    obtain ⟨U, hU, hxU, hf⟩ := h j (Finset.mem_insert_self j s)
    obtain ⟨U', hU', hxU', hf'⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨U ∩ U', hU.inter hU', ⟨hxU, hxU'⟩, fun f hfs => ?_⟩
    rw [Finset.sum_insert hj, Finset.sum_insert hj, LinearMap.add_apply, LinearMap.smul_apply,
      hf f (hfs.trans Set.inter_subset_left), hf' f (hfs.trans Set.inter_subset_right),
      smul_eq_mul]
    ring

end LocalValue

section Division

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (D : Type u) [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
  [TopologicalSpace D] [IsModuleTopology F D]

/-- A linear combination of traces of finite-dimensional smooth representations of `Dˣ` that
vanishes at every regular element vanishes everywhere (characteristic zero). -/
theorem traceSum_eq_zero_of_forall_isRegular [CharZero F] {ι : Type*} [Fintype ι]
    (W : ι → Type uW) [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)] (ρ : (i : ι) → Representation ℂ Dˣ (W i))
    (hρ : ∀ i, IsSmooth (ρ i)) (c : ι → ℂ)
    (h : ∀ g' : Dˣ, IsRegular F D g' → ∑ i, c i * LinearMap.trace ℂ (W i) (ρ i g') = 0)
    (x : Dˣ) : ∑ i, c i * LinearMap.trace ℂ (W i) (ρ i x) = 0 := by
  have := units_isTopologicalGroup F D
  let O : Set Dˣ := (fun y => x⁻¹ * y) ⁻¹' ⋂ i, {g | ρ i g = 1}
  have hO : IsOpen O :=
    (isOpen_iInter_of_finite fun i => isOpen_setOf_eq_one (ρ i) (hρ i)).preimage
      (continuous_const.mul continuous_id)
  have hxO : x ∈ O := by
    change x⁻¹ * x ∈ ⋂ i, {g | ρ i g = 1}
    rw [inv_mul_cancel]
    exact Set.mem_iInter.2 fun i => map_one (ρ i)
  obtain ⟨g', hg'O, hreg⟩ := exists_isRegular_mem F D hO hxO
  have hconst : ∀ i, ρ i g' = ρ i x := by
    intro i
    have h1 : ρ i (x⁻¹ * g') = 1 := Set.mem_iInter.1 hg'O i
    have : ρ i g' = ρ i x * ρ i (x⁻¹ * g') := by rw [← map_mul, mul_inv_cancel_left]
    rw [this, h1, mul_one]
  rw [← h g' hreg]
  exact Finset.sum_congr rfl fun i _ => by rw [hconst i]

/-- The traces of finitely many pairwise inequivalent irreducible finite-dimensional smooth
representations of `Dˣ` are linearly independent on the regular elements (characteristic
zero): a linear combination of them that vanishes at every regular element has zero
coefficients. -/
theorem coeff_eq_zero_of_traceSum_isRegular [CharZero F] {ι : Type} [Fintype ι]
    (τ : ι → SmoothRep.{0, u, uW} ℂ Dˣ) [∀ i, FiniteDimensional ℂ (τ i)]
    (hirr : ∀ i, (τ i).representation.IsIrreducible)
    (hne : Pairwise fun i j => ¬ Nonempty ((τ i).representation.Equiv (τ j).representation))
    (c : ι → ℂ)
    (h : ∀ g' : Dˣ, IsRegular F D g' →
      ∑ i, c i * LinearMap.trace ℂ (τ i) ((τ i).representation g') = 0) :
    c = 0 := by
  classical
  have := units_isTopologicalGroup F D
  have := units_t2Space F D
  have := units_locallyCompactSpace F D
  have := units_totallyDisconnectedSpace F D
  have hall := traceSum_eq_zero_of_forall_isRegular F D (fun i => τ i)
    (fun i => (τ i).representation) (fun i => (τ i).isSmooth) c h
  have hA : ∀ i, IsAdmissible (τ i).representation :=
    fun i => isAdmissible_of_finiteDimensional (τ i).isSmooth
  let _ : MeasurableSpace Dˣ := borel Dˣ
  have _ : BorelSpace Dˣ := ⟨rfl⟩
  let μ : Measure Dˣ := Measure.haar
  have hdist : ∑ i, c i • Character.distribution μ (τ i).representation (hA i) = 0 := by
    ext f
    rw [LinearMap.zero_apply]
    refine (eq_of_hasLocalValue_of_support μ _ 0 f fun x _ => ⟨0, ?_, ?_⟩)
    · have hv := hasLocalValue_sum Finset.univ μ
        (fun i => Character.distribution μ (τ i).representation (hA i)) c
        (fun i => LinearMap.trace ℂ (τ i) ((τ i).representation x)) x
        (fun i _ => hasCharacterValue_trace _ (hA i) x μ)
      rw [hall x] at hv
      exact hv
    · exact ⟨Set.univ, isOpen_univ, trivial, fun f _ => by simp⟩
  let e := Fintype.equivFin ι
  let A : Fin (Fintype.card ι) → SmoothRep.{0, u, uW} ℂ Dˣ := fun k => τ (e.symm k)
  have hli := Character.finiteFamilyLinearIndependence Dˣ μ (Fintype.card ι) A
    (fun k => hA (e.symm k)) (fun k => hirr (e.symm k))
    (fun k l hkl => hne (e.symm.injective.ne hkl))
  have hzero := Fintype.linearIndependent_iff.1 hli (fun k => c (e.symm k)) (by
    rw [← hdist]
    exact Fintype.sum_equiv e.symm _ _ fun k => rfl)
  funext i
  simpa using hzero (e i)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace D]
  [IsModuleTopology F D] in
/-- Every regular unit of `D` corresponds to a regular elliptic element of `GL_n(F)` when `D` has
dimension `n ^ 2`. -/
theorem exists_corresponds_of_finrank {n : ℕ} (hn : Module.finrank F D = n ^ 2) (g' : Dˣ)
    (hg' : IsRegular F D g') : ∃ g : GeneralLinear n F, Corresponds F D g g' := by
  have h := exists_corresponds F D g' hg'
  rwa [reducedDegree_eq_of_finrank hn] at h

/-- `Dˣ` has a regular element (characteristic zero). -/
theorem exists_isRegular [CharZero F] : ∃ g' : Dˣ, IsRegular F D g' := by
  obtain ⟨g', -, hg'⟩ := exists_isRegular_mem F D isOpen_univ (Set.mem_univ (1 : Dˣ))
  exact ⟨g', hg'⟩

/-- Linear independence of the traces of pairwise inequivalent irreducible finite-dimensional
smooth representations of `Dˣ`, tested on the elements of `Dˣ` that correspond to regular
elliptic elements of `GL_n(F)` (characteristic zero, `D` of dimension `n ^ 2`). -/
theorem coeff_eq_zero_of_traceSum_corresponds [CharZero F] {n : ℕ}
    (hn : Module.finrank F D = n ^ 2) {ι : Type} [Fintype ι]
    (τ : ι → SmoothRep.{0, u, uW} ℂ Dˣ) [∀ i, FiniteDimensional ℂ (τ i)]
    (hirr : ∀ i, (τ i).representation.IsIrreducible)
    (hne : Pairwise fun i j => ¬ Nonempty ((τ i).representation.Equiv (τ j).representation))
    (c : ι → ℂ)
    (h : ∀ (g : GeneralLinear n F) (g' : Dˣ), Corresponds F D g g' →
      ∑ i, c i * LinearMap.trace ℂ (τ i) ((τ i).representation g') = 0) :
    c = 0 :=
  coeff_eq_zero_of_traceSum_isRegular F D τ hirr hne c fun g' hg' => by
    obtain ⟨g, hg⟩ := exists_corresponds_of_finrank F D hn g' hg'
    exact h g g' hg

end Division

end Langlands.JacquetLanglands
