import Langlands.Representation.RealReductive.ZuckermanCompactIntertwiners
import Langlands.Representation.Archimedean.ChevalleyEilenbergSquare
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Euler characteristic of compact multiplicities -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean HarishChandraPair Module

attribute [local instance 100] LieRing.ofAssociativeRing

section Relative

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (s : LieSubalgebra ℂ L) (q : ℕ)

/-- The relative differential with codomain restricted to cocycles. -/
def relativeDifferential : relativeCochains π s q →ₗ[ℂ] relativeCocycles π s (q + 1) :=
  ((chevalleyEilenbergD π q).comp (relativeCochains π s q).subtype).codRestrict _ (fun z => by
    refine ⟨chevalleyEilenbergD_mem_relativeCochains π s z.property, LinearMap.mem_ker.mpr ?_⟩
    funext x
    change chevalleyEilenbergDifferential π (q + 1) (chevalleyEilenbergD π q z.val) x = 0
    rw [← chevalleyEilenbergD_apply, chevalleyEilenbergD_square, zero_apply])

@[simp] theorem relativeDifferential_apply (z : relativeCochains π s q) (x : Fin (q + 1) → L) :
    (relativeDifferential π s q z).val x = chevalleyEilenbergDifferential π q z.val x :=
  chevalleyEilenbergD_apply π q z.val x

theorem range_relativeDifferential :
    LinearMap.range (relativeDifferential π s q) = relativeCoboundaries π s (q + 1) := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w.val, w.property, funext fun x => (relativeDifferential_apply π s q w x).symm⟩
  · rintro ⟨w, hw, h⟩
    exact ⟨⟨w, hw⟩, cocycles_ext s (q + 1) fun x =>
      (relativeDifferential_apply π s q ⟨w, hw⟩ x).trans (congrFun h x)⟩

theorem ker_relativeDifferential :
    LinearMap.ker (relativeDifferential π s q) =
      (relativeCocycles π s q).comap (relativeCochains π s q).subtype := by
  ext z
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    refine ⟨z.property, LinearMap.mem_ker.mpr ?_⟩
    funext x
    change chevalleyEilenbergDifferential π q z.val x = 0
    rw [← relativeDifferential_apply π s q, h]
    rfl
  · intro h
    exact cocycles_ext s (q + 1) fun x =>
      (relativeDifferential_apply π s q z x).trans (congrFun (LinearMap.mem_ker.mp h.2) x)

theorem finrank_relativeCochains [FiniteDimensional ℂ (relativeCochains π s q)] :
    finrank ℂ (relativeCochains π s q) = finrank ℂ (relativeLieAlgebraCohomology π s q) +
      finrank ℂ (relativeCoboundaries π s q) + finrank ℂ (relativeCoboundaries π s (q + 1)) := by
  have hle : relativeCocycles π s q ≤ relativeCochains π s q := inf_le_left
  let : FiniteDimensional ℂ (relativeCocycles π s q) := Submodule.finiteDimensional_of_le hle
  have h := LinearMap.finrank_range_add_finrank_ker (relativeDifferential π s q)
  rw [range_relativeDifferential, ker_relativeDifferential,
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq, add_comm] at h
  rw [← h, Submodule.finrank_quotient_add_finrank]

/-- Integer Euler characteristic for relative cohomology with finite cochain spaces. -/
theorem relativeEuler (hfin : ∀ i, FiniteDimensional ℂ (relativeCochains π s i))
    (n : ℕ) (htop : Subsingleton (relativeCochains π s (n + 1))) :
    (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * finrank ℂ (relativeLieAlgebraCohomology π s i)) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * finrank ℂ (relativeCochains π s i) := by
  let (i : ℕ) : FiniteDimensional ℂ (relativeCochains π s i) := hfin i
  let b (i : ℕ) := (-1 : ℤ) ^ i * finrank ℂ (relativeCoboundaries π s i)
  have hb : b 0 = 0 := by
    have hzero : Subsingleton (relativeCoboundaries π s 0) := by
      rw [relativeCoboundaries]
      infer_instance
    unfold b
    rw [finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
  have ht : b (n + 1) = 0 := by
    have hle : relativeCocycles π s (n + 1) ≤ relativeCochains π s (n + 1) := inf_le_left
    let : FiniteDimensional ℂ (relativeCocycles π s (n + 1)) := Submodule.finiteDimensional_of_le hle
    have hz : finrank ℂ (relativeCoboundaries π s (n + 1)) = 0 :=
      Nat.eq_zero_of_le_zero ((Submodule.finrank_le _).trans
        ((Submodule.finrank_mono hle).trans_eq finrank_zero_of_subsingleton))
    simp [b, hz]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  trans ∑ i ∈ Finset.range (n + 1), (b (i + 1) - b i)
  · apply Finset.sum_congr rfl
    intro i _
    rw [finrank_relativeCochains]
    simp only [b, pow_succ, Nat.cast_add]
    ring
  · rw [Finset.sum_range_sub, ht, hb, sub_zero]

theorem subsingleton_relativeCochains [FiniteDimensional ℂ L] (h : finrank ℂ L < q) :
    Subsingleton (relativeCochains π s q) := by
  have hz (z : relativeCochains π s q) (x : Fin q → L) : z.val x = 0 := by
    apply z.val.map_linearDependent
    intro hi
    exact h.not_ge (by simpa using hi.fintype_card_le_finrank)
  exact ⟨fun z w => Subtype.ext (AlternatingMap.ext fun x => (hz z x).trans (hz w x).symm)⟩

end Relative

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {V : Type w} [AddCommGroup V] [Module ℂ V]
  (ρ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
  (E : ModuleRep.{v, u, u} R.compactPair) [FiniteDimensional ℂ E.Space]
  (t : LieSubalgebra ℂ R.kAlgebra)

theorem finite_compactIntertwiners (q : ℕ)
    (hfin : FiniteDimensional ℂ (relativeCochains (homAction ρ E) t q)) :
    FiniteDimensional ℂ (E.groupAction.IntertwiningMap (groupAction ρ t q)) := by
  have hle : relativeCocycles (homAction ρ E) t q ≤ relativeCochains (homAction ρ E) t q :=
    inf_le_left
  let : FiniteDimensional ℂ (relativeCocycles (homAction ρ E) t q) :=
    Submodule.finiteDimensional_of_le hle
  let e := compactIntertwinerEquiv ρ E t q
  exact FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective

/-- In the presence of concentration in degree `q`, compute the signed compact
multiplicity by the Euler characteristic of the cochains. -/
theorem signed_multiplicity_eq_euler
    (hfin : ∀ i, FiniteDimensional ℂ (relativeCochains (homAction ρ E) t i))
    (q n : ℕ) (hq : q ≤ n)
    (htop : Subsingleton (relativeCochains (homAction ρ E) t (n + 1)))
    (hvan : ∀ i ≤ n, i ≠ q → Subsingleton (relativeLieAlgebraCohomology (homAction ρ E) t i)) :
    (-1 : ℤ) ^ q * finrank ℂ (E.groupAction.IntertwiningMap (groupAction ρ t q)) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * finrank ℂ (relativeCochains (homAction ρ E) t i) := by
  rw [← (compactIntertwinerEquiv ρ E t q).finrank_eq, ← relativeEuler _ _ hfin n htop]
  symm
  apply Finset.sum_eq_single_of_mem q (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))
  intro i hi hne
  have := hvan i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hne
  rw [finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

end Langlands.RealReductive.Zuckerman
