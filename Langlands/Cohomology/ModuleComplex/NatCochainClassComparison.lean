import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.QuasiIso

/-! # Cycle and boundary tests for comparison in one degree -/

noncomputable section

universe u

open CategoryTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Cohomology.ModuleComplex

variable {R : Type u} [CommRing R]

private lemma homologyClass_eq_iff_boundary (S : ShortComplex (ModuleCat.{u} R)) (x y : S.cycles) :
    S.homologyπ x = S.homologyπ y ↔ S.iCycles x - S.iCycles y ∈ LinearMap.range S.f.hom := by
  have fac (z : S.cycles) : S.homologyι (S.homologyπ z) = S.pOpcycles (S.iCycles z) :=
    ConcreteCategory.congr_hom S.homology_π_ι z
  rw [← S.moduleCat_pOpcycles_eq_iff, ← fac x, ← fac y]
  exact ((ModuleCat.mono_iff_injective S.homologyι).mp inferInstance).eq_iff.symm

private lemma homologyClass_eq_zero_iff_boundary (S : ShortComplex (ModuleCat.{u} R)) (x : S.cycles) :
    S.homologyπ x = 0 ↔ S.iCycles x ∈ LinearMap.range S.f.hom := by
  simpa using homologyClass_eq_iff_boundary S x 0

private lemma shortComplex_quasiIso_iff_cycle_tests {S T : ShortComplex (ModuleCat.{u} R)}
    (a : S ⟶ T) :
    ShortComplex.QuasiIso a ↔
      (∀ x : S.X₂, S.g x = 0 → a.τ₂ x ∈ LinearMap.range T.f.hom → x ∈ LinearMap.range S.f.hom) ∧
      (∀ y : T.X₂, T.g y = 0 → ∃ x : S.X₂, S.g x = 0 ∧ a.τ₂ x - y ∈ LinearMap.range T.f.hom) := by
  have cycle_natural (x : S.cycles) :
      T.iCycles (ShortComplex.cyclesMap a x) = a.τ₂ (S.iCycles x) :=
    ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i a) x
  have homology_natural (x : S.cycles) :
      ShortComplex.homologyMap a (S.homologyπ x) = T.homologyπ (ShortComplex.cyclesMap a x) :=
    ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality a) x
  have surjS := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance
  have surjT := (ModuleCat.epi_iff_surjective T.homologyπ).mp inferInstance
  rw [ShortComplex.quasiIso_iff, ConcreteCategory.isIso_iff_bijective]
  constructor
  · rintro ⟨hinj, hsurj⟩
    constructor
    · intro x hx hb
      let z : S.cycles := S.cyclesMk x hx
      have hz : S.iCycles z = x := S.i_cyclesMk x hx
      have ha : ShortComplex.homologyMap a (S.homologyπ z) = 0 := by
        rw [homology_natural, homologyClass_eq_zero_iff_boundary, cycle_natural, hz]
        exact hb
      have he : S.homologyπ z = 0 :=
        hinj (ha.trans (map_zero (ShortComplex.homologyMap a).hom).symm)
      exact hz ▸ (homologyClass_eq_zero_iff_boundary S z).mp he
    · intro y hy
      let z : T.cycles := T.cyclesMk y hy
      have hz : T.iCycles z = y := T.i_cyclesMk y hy
      obtain ⟨v, hv⟩ := hsurj (T.homologyπ z)
      obtain ⟨x, rfl⟩ := surjS v
      have hx : S.g (S.iCycles x) = 0 := ConcreteCategory.congr_hom S.iCycles_g x
      rw [homology_natural, homologyClass_eq_iff_boundary, cycle_natural, hz] at hv
      exact ⟨S.iCycles x, hx, hv⟩
  · rintro ⟨hinj, hsurj⟩
    constructor
    · apply (injective_iff_map_eq_zero (ShortComplex.homologyMap a).hom).mpr
      intro v hv
      obtain ⟨x, rfl⟩ := surjS v
      change ShortComplex.homologyMap a (S.homologyπ x) = 0 at hv
      rw [homology_natural, homologyClass_eq_zero_iff_boundary, cycle_natural] at hv
      exact (homologyClass_eq_zero_iff_boundary S x).mpr
        (hinj _ (ConcreteCategory.congr_hom S.iCycles_g x) hv)
    · intro v
      obtain ⟨y, rfl⟩ := surjT v
      obtain ⟨x, hx, hxy⟩ := hsurj (T.iCycles y) (ConcreteCategory.congr_hom T.iCycles_g y)
      let z : S.cycles := S.cyclesMk x hx
      have hz : S.iCycles z = x := S.i_cyclesMk x hx
      refine ⟨S.homologyπ z, ?_⟩
      rw [homology_natural, homologyClass_eq_iff_boundary, cycle_natural, hz]
      exact hxy

/-- A map of nonnegative module cochain complexes is a quasi-isomorphism
in degree `n` precisely when it reflects boundaries among cycles and
lifts every target cycle modulo boundaries in that degree. -/
theorem natCochain_quasiIsoAt_iff_cycle_tests {K L : CochainComplex (ModuleCat.{u} R) ℕ}
    (a : K ⟶ L) (n : ℕ) :
    QuasiIsoAt a n ↔
      (∀ x : K.X n, K.d n (n + 1) x = 0 →
        a.f n x ∈ LinearMap.range (L.d (n - 1) n).hom → x ∈ LinearMap.range (K.d (n - 1) n).hom) ∧
      (∀ y : L.X n, L.d n (n + 1) y = 0 →
        ∃ x : K.X n, K.d n (n + 1) x = 0 ∧ a.f n x - y ∈ LinearMap.range (L.d (n - 1) n).hom) := by
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff]
    exact shortComplex_quasiIso_iff_cycle_tests _
  | succ n =>
    rw [quasiIsoAt_iff' a n (n + 1) (n + 2) (by simp) (by simp)]
    exact shortComplex_quasiIso_iff_cycle_tests _

end Langlands.Cohomology.ModuleComplex
