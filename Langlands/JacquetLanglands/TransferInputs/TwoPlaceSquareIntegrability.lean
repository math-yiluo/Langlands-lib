import Langlands.JacquetLanglands.DivisionTraceIndependence
import Langlands.JacquetLanglands.TransferInputs.TwoPlaceGrouping
import Langlands.LocalField.PadicRealization
import Langlands.Representation.Classification.GenericEllipticCharacter
import Langlands.Representation.Classification.SegmentSpecialSquareIntegrabilityCriterionProof

/-! # Square integrability from a finite two-place character identity -/

noncomputable section

namespace Langlands.JacquetLanglands

open Classification HarmonicAnalysis

universe u uV uW

private theorem exists_corresponds_of_fixes_family
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {D : Type u} [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
    [TopologicalSpace D] [IsModuleTopology F D]
    {n : ℕ} (hn : Module.finrank F D = n ^ 2)
    {I : Type} [Fintype I] (τ : I → SmoothRep.{0, u, uW} ℂ Dˣ)
    [∀ i, FiniteDimensional ℂ (τ i)] :
    ∃ (x : GeneralLinear n F) (x' : Dˣ), Corresponds F D x x' ∧
      ∀ i, (τ i).representation x' = 1 := by
  have := units_isTopologicalGroup F D
  let U : Set Dˣ := ⋂ i, {g | (τ i).representation g = 1}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_setOf_eq_one (τ i).representation (τ i).isSmooth
  have h1 : (1 : Dˣ) ∈ U := Set.mem_iInter.mpr fun i => map_one (τ i).representation
  obtain ⟨x', hx'U, hx'reg⟩ := exists_isRegular_mem F D hU h1
  obtain ⟨x, hx⟩ := exists_corresponds_of_finrank F D hn x' hx'reg
  exact ⟨x, x', hx, Set.mem_iInter.mp hx'U⟩

private theorem isSquareIntegrable_of_generic_elliptic_value
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {r : ℕ} (ψ : UnitaryAdditiveCharacter F)
    (π : SmoothRep.{0, u, uV} ℂ (GeneralLinear (r + 1) F))
    (hπ : Whittaker.IsGeneric ψ r π.representation)
    (c : UnitaryCentralCharacter π.representation)
    {g : GeneralLinear (r + 1) F} (hg : IsRegularElliptic g) {a : ℂ} (ha : a ≠ 0) :
    haveI := generalLinear_t2Space F (r + 1)
    haveI := generalLinear_locallyCompactSpace F (r + 1)
    haveI := generalLinear_totallyDisconnectedSpace F (r + 1)
    HasCharacterValue π.representation hπ.2.1 g a → IsSquareIntegrable π.representation := by
  have := generalLinear_t2Space F (r + 1)
  have := generalLinear_locallyCompactSpace F (r + 1)
  have := generalLinear_totallyDisconnectedSpace F (r + 1)
  intro hval
  let L := LocalFieldData.ofInstances F
  let p := ringChar L.ResidueField
  let : Fact p.Prime := ⟨L.residueCharacteristic_prime⟩
  let : CharP L.ResidueField p := ⟨ringChar.spec L.ResidueField⟩
  let K := L.toPadicField p
  let T := L.toPadicTopologicalData p
  have hSQ : T.IsEssentiallySquareIntegrable π.representation := by
    by_contra h
    have hzero := padicGenericEllipticCharacterVanishing.{u, uV} p K T r ψ
      π π.representation hπ h g hg
    exact ha (hval.unique hzero)
  let := hπ.1
  let : Nontrivial π := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ (GeneralLinear (r + 1) F)) π.representation.asModule
  exact isSquareIntegrable_of_essential_of_unitaryCentralCharacter T (Nat.succ_pos r) hSQ c

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : Type u} [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
  [TopologicalSpace D] [IsModuleTopology F D]
  {F₂ : Type} [Field F₂] [ValuativeRel F₂] [TopologicalSpace F₂]
  [IsNonarchimedeanLocalField F₂] [CharZero F₂]
  {D₂ : Type} [DivisionRing D₂] [Algebra F₂ D₂] [FiniteDimensional F₂ D₂]
  [Algebra.IsCentral F₂ D₂] [TopologicalSpace D₂] [IsModuleTopology F₂ D₂]

/-- In a finite two-place character identity with a distinguished `B ⊗ 1` and
positive natural multiplicities, generic split factors with unitary central
characters are square-integrable. Grouping then gives the nested identity. -/
theorem hasTwoPlaceCharacterIdentity_of_generic_finite_family {r : ℕ}
    (hn₁ : Module.finrank F D = (r + 1) ^ 2)
    (hn₂ : Module.finrank F₂ D₂ = (r + 1) ^ 2)
    (π₁ : SmoothRep.{0, u, uV} ℂ (GeneralLinear (r + 1) F))
    (π₂ : SmoothRep.{0, 0, 0} ℂ (GeneralLinear (r + 1) F₂))
    (ψ₁ : UnitaryAdditiveCharacter F) (ψ₂ : UnitaryAdditiveCharacter F₂)
    (hπ₁ : Whittaker.IsGeneric ψ₁ r π₁.representation)
    (hπ₂ : Whittaker.IsGeneric ψ₂ r π₂.representation)
    (ω₁ : UnitaryCentralCharacter π₁.representation)
    (ω₂ : UnitaryCentralCharacter π₂.representation)
    {I : Type} [Fintype I]
    (τ : I → SmoothRep.{0, u, uW} ℂ Dˣ) (σ : I → SmoothRep.{0, 0, 0} ℂ D₂ˣ)
    [∀ i, FiniteDimensional ℂ (τ i)] [∀ i, FiniteDimensional ℂ (σ i)]
    (hτ : ∀ i, IsAdmissible (τ i).representation)
    (hσ : ∀ i, IsAdmissible (σ i).representation)
    (hτirr : ∀ i, (τ i).representation.IsIrreducible)
    (hσirr : ∀ i, (σ i).representation.IsIrreducible)
    (m : I → ℕ) (hm : ∀ i, 0 < m i)
    (i₀ : I) (B : SmoothRep.{0, u, uW} ℂ Dˣ)
    (hB : Nonempty ((τ i₀).representation.Equiv B.representation))
    (htriv : Nonempty ((σ i₀).representation.Equiv (Representation.trivial ℂ D₂ˣ ℂ))) :
    haveI := generalLinear_t2Space F (r + 1)
    haveI := generalLinear_locallyCompactSpace F (r + 1)
    haveI := generalLinear_totallyDisconnectedSpace F (r + 1)
    haveI := units_isTopologicalGroup F D
    haveI := units_t2Space F D
    haveI := units_locallyCompactSpace F D
    haveI := units_totallyDisconnectedSpace F D
    haveI := generalLinear_t2Space F₂ (r + 1)
    haveI := generalLinear_locallyCompactSpace F₂ (r + 1)
    haveI := generalLinear_totallyDisconnectedSpace F₂ (r + 1)
    haveI := units_isTopologicalGroup F₂ D₂
    haveI := units_t2Space F₂ D₂
    haveI := units_locallyCompactSpace F₂ D₂
    haveI := units_totallyDisconnectedSpace F₂ D₂
    (∀ (x : GeneralLinear (r + 1) F) (x' : Dˣ) (y : GeneralLinear (r + 1) F₂) (y' : D₂ˣ),
      Corresponds F D x x' → Corresponds F₂ D₂ y y' →
      ∃ (a b : ℂ) (c d : I → ℂ),
        HasCharacterValue π₁.representation hπ₁.2.1 x a ∧
        HasCharacterValue π₂.representation hπ₂.2.1 y b ∧
        (∀ i, HasCharacterValue (τ i).representation (hτ i) x' (c i)) ∧
        (∀ i, HasCharacterValue (σ i).representation (hσ i) y' (d i)) ∧
        a * b = ∑ i, c i * ((m i : ℂ) * d i)) →
    HasTwoPlaceCharacterIdentity.{u, uV, uW} (F := F) (r + 1) B := by
  have := generalLinear_t2Space F (r + 1)
  have := generalLinear_locallyCompactSpace F (r + 1)
  have := generalLinear_totallyDisconnectedSpace F (r + 1)
  have := units_isTopologicalGroup F D
  have := units_t2Space F D
  have := units_locallyCompactSpace F D
  have := units_totallyDisconnectedSpace F D
  have := generalLinear_t2Space F₂ (r + 1)
  have := generalLinear_locallyCompactSpace F₂ (r + 1)
  have := generalLinear_totallyDisconnectedSpace F₂ (r + 1)
  have := units_isTopologicalGroup F₂ D₂
  have := units_t2Space F₂ D₂
  have := units_locallyCompactSpace F₂ D₂
  have := units_totallyDisconnectedSpace F₂ D₂
  intro hid
  obtain ⟨x, x', hx, hfixτ⟩ := exists_corresponds_of_fixes_family hn₁ τ
  obtain ⟨y, y', hy, hfixσ⟩ := exists_corresponds_of_fixes_family hn₂ σ
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hab⟩ := hid x x' y y' hx hy
  have hc_dim (i : I) : c i = (Module.finrank ℂ (τ i) : ℂ) := by
    have h := hasCharacterValue_trace (τ i).representation (hτ i) x'
    rw [hfixτ i, LinearMap.trace_one] at h
    exact (hc i).unique h
  have hd_dim (i : I) : d i = (Module.finrank ℂ (σ i) : ℂ) := by
    have h := hasCharacterValue_trace (σ i).representation (hσ i) y'
    rw [hfixσ i, LinearMap.trace_one] at h
    exact (hd i).unique h
  let weight (i : I) := Module.finrank ℂ (τ i) * (m i * Module.finrank ℂ (σ i))
  have hweight : 0 < weight i₀ := by
    let := hτirr i₀
    let := hσirr i₀
    let : Nontrivial (τ i₀) :=
      IsSimpleModule.nontrivial (MonoidAlgebra ℂ Dˣ) (τ i₀).representation.asModule
    let : Nontrivial (σ i₀) :=
      IsSimpleModule.nontrivial (MonoidAlgebra ℂ D₂ˣ) (σ i₀).representation.asModule
    exact Nat.mul_pos Module.finrank_pos (Nat.mul_pos (hm i₀) Module.finrank_pos)
  have hsum : 0 < ∑ i, weight i :=
    lt_of_lt_of_le hweight (Finset.single_le_sum (fun i _ => Nat.zero_le (weight i))
      (Finset.mem_univ i₀))
  have hne : a * b ≠ 0 := by
    rw [hab]
    simp only [hc_dim, hd_dim, ← Nat.cast_mul]
    change (∑ i, (weight i : ℂ)) ≠ 0
    rw [← Nat.cast_sum]
    exact_mod_cast hsum.ne'
  have hs₁ := isSquareIntegrable_of_generic_elliptic_value ψ₁ π₁ hπ₁ ω₁ hx.1
    (fun h => hne (by rw [h, zero_mul])) ha
  have hs₂ := isSquareIntegrable_of_generic_elliptic_value ψ₂ π₂ hπ₂ ω₂ hy.1
    (fun h => hne (by rw [h, mul_zero])) hb
  exact hasTwoPlaceCharacterIdentity_of_finite_family hn₂ π₁ π₂ hs₁ hs₂ hπ₁.1 hπ₂.1
    τ σ hτ hσ hτirr hσirr m hm i₀ B hB htriv hid

end Langlands.JacquetLanglands
