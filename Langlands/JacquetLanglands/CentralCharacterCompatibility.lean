import Langlands.JacquetLanglands.TwistCompatibility
import Langlands.JacquetLanglands.DivisionTraceIndependence
import Langlands.JacquetLanglands.TransportedEllipticCharacter
import Langlands.BaseChange.ShintaniCentralCharacter
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.JacquetLanglands.CharacterStatements

/-!
# Central characters of Jacquet–Langlands pairs
-/

noncomputable section

namespace Langlands.JacquetLanglands

open MeasureTheory Langlands.CentralSimple Langlands.Classification
open scoped _root_.Polynomial

universe u uG uV uW


section Schur

/-- An irreducible admissible representation of `GL_n(F)` has a central character along the
scalar matrices. -/
theorem exists_hasScalarCharacter_generalLinear {F : Type u} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear n F) V) (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible) :
    ∃ ω : Fˣ →* ℂˣ, HasScalarCharacter ρ GeneralLinear.scalar ω := by
  obtain ⟨χ, ⟨_, hχ⟩, _⟩ := admissibleSchur_centralCharacter ρ hρ hirr
  exact ⟨χ.comp GeneralLinear.scalarToCenter, fun z w => hχ (GeneralLinear.scalarToCenter z) w⟩

/-- The scalars `Fˣ` as a subgroup of the centre of `Dˣ`. -/
def scalarToCenterUnits (F : Type u) [Field F] (D : Type u) [DivisionRing D] [Algebra F D] :
    Fˣ →* Subgroup.center Dˣ :=
  (Units.map (algebraMap F D : F →* D)).codRestrict _ fun a =>
    Subgroup.mem_center_iff.mpr fun g => by
      apply Units.ext
      simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass]
      exact (Algebra.commutes (a : F) (g : D)).symm

/-- An irreducible admissible representation of `Dˣ` has a central character along `Fˣ`. -/
theorem exists_hasScalarCharacter_divisionUnits {F : Type u} [Field F] {D : Type u}
    [DivisionRing D] [Algebra F D] [TopologicalSpace D] [IsTopologicalRing D]
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ Dˣ W) (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible) :
    ∃ ω : Fˣ →* ℂˣ, HasScalarCharacter ρ (Units.map (algebraMap F D : F →* D)) ω := by
  obtain ⟨χ, ⟨_, hχ⟩, _⟩ := admissibleSchur_centralCharacter ρ hρ hirr
  exact ⟨χ.comp (scalarToCenterUnits F D), fun z w => hχ (scalarToCenterUnits F D z) w⟩

end Schur

section Main

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {D : Type u} [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
  [TopologicalSpace D] [IsModuleTopology F D] {n : ℕ}
  {V : Type uV} {W : Type uW} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Given finite-dimensionality of irreducible representations of `Dˣ`, the two members of a
Jacquet–Langlands pair have the same central character (characteristic zero). -/
theorem IsJacquetLanglandsPair.exists_centralCharacter [CharZero F]
    (hFD : IrreducibleDivisionUnitsFiniteDimensional.{u, uW} F D)
    {ρ : Representation ℂ (GeneralLinear n F) V} {ρ' : Representation ℂ Dˣ W}
    (h : IsJacquetLanglandsPair F D n ρ ρ') :
    ∃ ω : Fˣ →* ℂˣ, HasScalarCharacter ρ GeneralLinear.scalar ω ∧
      HasScalarCharacter ρ' (Units.map (algebraMap F D : F →* D)) ω := by
  have := generalLinear_t2Space F n
  have := generalLinear_locallyCompactSpace F n
  have := generalLinear_totallyDisconnectedSpace F n
  have := units_isTopologicalGroup F D
  have := units_t2Space F D
  have := units_locallyCompactSpace F D
  have := units_totallyDisconnectedSpace F D
  have := isTopologicalRing F D
  obtain ⟨hdim, hirr, hess, hirr', hρ, hρ', hc⟩ := h
  have : FiniteDimensional ℂ W := hFD ρ' hρ'.1 hirr'
  have : Nontrivial W := by
    have := (Representation.irreducible_iff_isSimpleModule_asModule ρ').mp hirr'
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ Dˣ) ρ'.asModule
  obtain ⟨ω, hω⟩ := exists_hasScalarCharacter_generalLinear ρ hρ hirr
  obtain ⟨ω', hω'⟩ := exists_hasScalarCharacter_divisionUnits (F := F) ρ' hρ' hirr'
  refine ⟨ω, hω, ?_⟩
  suffices hωω : ω' = ω by
    rw [← hωω]
    exact hω'
  obtain ⟨g', hg'K, hreg⟩ := exists_isRegular_mem F D (isOpen_setOf_eq_one ρ' hρ'.1)
    (show (1 : Dˣ) ∈ {g : Dˣ | ρ' g = 1} from map_one ρ')
  have hg'1 : ρ' g' = 1 := hg'K
  have hdeg := reducedDegree_eq_of_finrank hdim
  obtain ⟨g, hg⟩ := exists_corresponds F D g' hreg
  subst hdeg
  set d : ℂ := (Module.finrank ℂ W : ℂ) with hd
  have hd0 : d ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have htr : LinearMap.trace ℂ W (ρ' g') = d := by
    rw [hg'1, LinearMap.trace_one]
  have hscal : ∀ z : Fˣ, ρ' (Units.map (algebraMap F D : F →* D) z) = (ω' z : ℂ) • 1 := by
    intro z
    ext v
    rw [hω' z v, LinearMap.smul_apply, Module.End.one_apply]
  have htrz : ∀ z : Fˣ,
      LinearMap.trace ℂ W (ρ' (Units.map (algebraMap F D : F →* D) z * g')) = (ω' z : ℂ) * d := by
    intro z
    rw [map_mul, hscal z, hg'1, smul_mul_assoc, one_mul, map_smul, LinearMap.trace_one,
      smul_eq_mul]
  ext z
  obtain ⟨c₁, hc₁, hc₁'⟩ := hc g g' hg
  obtain ⟨c₂, hc₂, hc₂'⟩ := hc _ _ (hg.scalar_mul z)
  have e₁ : c₁ = d := (hasCharacterValue_trace ρ' hρ' g').unique hc₁' ▸ htr
  have e₂ : c₂ = (ω' z : ℂ) * d :=
    (hasCharacterValue_trace ρ' hρ' _).unique hc₂' ▸ htrz z
  have ht := Langlands.BaseChange.hasCharacterValue_mul_left_of_scalar
    (z := GeneralLinear.scalar z) (a := (ω z : ℂ)) hc₁ (hω z)
  have heq := ht.unique hc₂
  rw [e₁, e₂] at heq
  have hs : ((-1 : ℂ) ^ (reducedDegree F D - 1) * d) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hd0
  have : (ω z : ℂ) * ((-1 : ℂ) ^ (reducedDegree F D - 1) * d) =
      (ω' z : ℂ) * ((-1 : ℂ) ^ (reducedDegree F D - 1) * d) := by
    rw [heq]
    ring
  exact (mul_right_cancel₀ hs this).symm

/-- Central-character compatibility of the Jacquet–Langlands relation, given
finite-dimensionality of irreducible representations of `Dˣ` (characteristic zero). -/
theorem jacquetLanglandsCentralCharacterCompatibility [CharZero F]
    (hFD : IrreducibleDivisionUnitsFiniteDimensional.{u, uW} F D) :
    JacquetLanglandsCentralCharacterCompatibility.{u, uV, uW} F D n :=
  fun _ _ h => h.exists_centralCharacter hFD

end Main

end Langlands.JacquetLanglands
