import Langlands.BushnellKutzko.PeriodOneLatticeCoordinates
import Langlands.BushnellKutzko.SimpleCharacterTransferRelative
import Langlands.BushnellKutzko.SimpleCharacterTransferComparison
import Langlands.BushnellKutzko.SubfieldLayerLifting
import Langlands.Group.GL.CartanProof

/-! # Cartan decomposition of the centralizer units for a maximal order

For a lattice chain of period one over a discrete valuation ring, every automorphism of the
ambient vector space is a product `k₁ d k₂` of two units of the chain and an element `d` which is
diagonal, with powers of a fixed uniformizer as entries, in a fixed integral basis of the zeroth
lattice. For a pure stratum `[𝔄, n, r, β]` whose period equals `e(F[β] | F)`, the chain of `𝔄`
is a chain of period one over `𝔬_{F[β]}`, and this gives the Cartan decomposition
`B^× = U(𝔅) D U(𝔅)` of the centralizer units used in BK93 (5.2.8).
-/

noncomputable section

open IsLocalRing ValuativeRel
open scoped WithZero

namespace Langlands.BushnellKutzko

open GeneralLinear.Iwasawa

section DiscreteValuation

variable {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K]

/-- The valuation of the maximal ideal of a discrete valuation ring `O` on its fraction field
has `O` as its integers and any prescribed irreducible element of `O` as a uniformizing
element. -/
theorem exists_valuation_isUniformizingElement {π : O} (hπ : Irreducible π) :
    ∃ (v : Valuation K ℤᵐ⁰) (h : algebraMap O K π ≠ 0),
      v.Integers O ∧ IsUniformizingElement v (Units.mk0 _ h) := by
  let p := IsDiscreteValuationRing.maximalIdeal O
  let v := p.valuation K
  have hv : v.Integers O :=
    ⟨IsFractionRing.injective O K, p.valuation_le_one (K := K),
      fun _ hx => IsDiscreteValuationRing.exists_lift_of_le_one hx⟩
  have h0 : algebraMap O K π ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O K)).2 hπ.ne_zero
  have hπv : v (algebraMap O K π) = WithZero.exp (-1) := by
    change p.valuation K (algebraMap O K π) = _
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact p.intValuation_singleton hπ.ne_zero hπ.maximalIdeal_eq
  refine ⟨v, h0, hv, ?_, fun x hx => ?_⟩
  · change v (algebraMap O K π) < 1
    rw [hπv, WithZero.exp_lt_one_iff]
    norm_num
  · refine ⟨-WithZero.log (v x), ?_⟩
    change v x = v (algebraMap O K π) ^ (-WithZero.log (v x))
    rw [hπv, ← WithZero.exp_zsmul]
    simp [WithZero.exp_log ((v.ne_zero_iff).2 hx)]

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] in
/-- For a valuation with integers `O`, the integral range of the Cartan decomposition is the
group of invertible matrices with entries in `O` and inverse entries in `O`. -/
theorem integralRange_eq_integralMatrices {v : Valuation K ℤᵐ⁰} (hv : v.Integers O) (n : ℕ) :
    integralRange v n = IntegralMatrices.subgroup O K n := by
  ext g
  rw [IntegralMatrices.mem_subgroup_iff hv.hom_inj, integralRange]
  change g ∈ IntegralMatrices.subgroup v.integer K n ↔ _
  rw [IntegralMatrices.mem_subgroup_iff (Valuation.integer.integers v).hom_inj]
  have he (a : K) : a ∈ (algebraMap O K).range ↔ a ∈ (algebraMap v.integer K).range :=
    ⟨fun ⟨x, hx⟩ => ⟨⟨a, hx ▸ hv.map_le_one x⟩, rfl⟩,
      fun ⟨x, hx⟩ => hv.exists_of_le_one (hx ▸ x.2)⟩
  simp only [he]

end DiscreteValuation

namespace LatticeChain

variable {O K V : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] [AddCommGroup V] [Module O V] [Module K V]
  [IsScalarTower O K V] (L : LatticeChain O K V)

/-- The zeroth lattice of a chain over a discrete valuation ring has a finite basis. -/
theorem exists_basis_latticeZero :
    ∃ n : ℕ, Nonempty (Module.Basis (Fin n) O (L.lattice 0)) := by
  have := L.isLattice 0
  have : Module.IsTorsionFree O K := Module.IsTorsionFree.trans_faithfulSMul O K K
  exact ⟨_, ⟨Module.finBasis O (L.lattice 0)⟩⟩

/-- **Cartan decomposition for a chain of period one.** Fix an integral basis `a` of the zeroth
lattice and an irreducible element `π` of `O`. Every automorphism `y` of `V` is `k₁ d k₂` with
`k₁, k₂` units of the chain and `d` acting on the extended basis by `d (a j) = π ^ (λ j) • a j`
for an antitone exponent tuple `λ`. -/
theorem exists_cartan_periodOne (hL : L.period = 1) {n : ℕ}
    (a : Module.Basis (Fin n) O (L.lattice 0)) {π : O} (hπ : Irreducible π)
    (y : (Module.End K V)ˣ) :
    ∃ lam : Fin n → ℤ, Antitone lam ∧
      ∃ k₁ ∈ L.unitFiltration 0, ∃ k₂ ∈ L.unitFiltration 0, ∃ d : (Module.End K V)ˣ,
        (∀ j, (d : Module.End K V) (L.extendedBasis a j) =
          algebraMap O K π ^ lam j • L.extendedBasis a j) ∧ y = k₁ * d * k₂ := by
  obtain ⟨v, h0, hv, hϖ⟩ := exists_valuation_isUniformizingElement (K := K) hπ
  let e := L.matrixEquiv a
  obtain ⟨lam, hlam, K₁, hK₁, K₂, hK₂, hy⟩ :=
    GeneralLinear.Cartan.exists_cartan hϖ n (e y)
  rw [integralRange_eq_integralMatrices hv] at hK₁ hK₂
  refine ⟨lam, hlam, e.symm K₁, ?_, e.symm K₂, ?_, e.symm (torus (Units.mk0 _ h0) lam), ?_, ?_⟩
  · rw [← L.matrixEquiv_mem_integral_iff a hL, MulEquiv.apply_symm_apply]
    exact hK₁
  · rw [← L.matrixEquiv_mem_integral_iff a hL, MulEquiv.apply_symm_apply]
    exact hK₂
  · intro j
    change (LinearMap.toMatrixAlgEquiv (L.extendedBasis a)).symm
      (torus (Units.mk0 _ h0) lam).val (L.extendedBasis a j) = _
    rw [LinearMap.toMatrixAlgEquiv_symm, Matrix.toLinAlgEquiv_self, torus_val]
    simp [Matrix.diagonal_apply, Units.val_zpow_eq_zpow_val]
  · apply e.injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
      MulEquiv.apply_symm_apply]
    exact hy

end LatticeChain

section Subfield

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type*} [AddCommGroup V] [Module F V]
  (L : LatticeChain 𝒪[F] F V)
  (E : Type*) [Field E] [Algebra F E] [Module E V] [IsScalarTower F E V]
  (hE : ∀ a : Eˣ, subfieldUnits F E V a ∈ L.stabilizer)
  [IsDiscreteValuationRing (subfieldIntegers F E)] [IsFractionRing (subfieldIntegers F E) E]

namespace LatticeChain

/-- If the period of a lattice chain equals the ramification index of a field `E` normalizing
it, then the same lattices form a chain of period one over `𝔬_E`. -/
theorem subfieldChain_period_eq_one (hper : L.period = subfieldRamificationIndex F E) :
    (L.subfieldChain E hE).period = 1 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (subfieldIntegers F E)
  have h1 := L.fieldShift_uniformizer_mul_ramification E hE hϖ
  have h2 := L.subfieldChain_period_eq_shift E hE hϖ
  change (L.fieldShift E hE (subfieldIntegerUnit E hϖ.ne_zero)).toAdd * _ = _ at h1
  rw [← h2, hper] at h1
  have hpos : 0 < subfieldRamificationIndex F E := hper ▸ L.period_pos
  have hne : (subfieldRamificationIndex F E : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
  have h : ((L.subfieldChain E hE).period : ℤ) = 1 :=
    mul_right_cancel₀ hne (h1.trans (one_mul _).symm)
  exact_mod_cast h

/-- **Cartan decomposition of `End_E(V)^×` for a chain of period `e(E|F)`.** Let `E` be a field
normalizing the lattice chain `L` with `L.period = e(E|F)`. Fix an `𝔬_E`-basis `a` of the zeroth
lattice and a uniformizer `ϖ` of `𝔬_E`. Every `E`-linear automorphism `y` of `V` is `k₁ d k₂`
where `k₁, k₂` restrict to units of the chain and `d` acts on the `E`-basis extending `a` by
`d (a j) = ϖ ^ (λ j) • a j` for an antitone exponent tuple `λ`. -/
theorem exists_subfield_cartan (hper : L.period = subfieldRamificationIndex F E) {n : ℕ}
    (a : Module.Basis (Fin n) (subfieldIntegers F E) ((L.subfieldChain E hE).lattice 0))
    {ϖ : subfieldIntegers F E} (hϖ : Irreducible ϖ) (y : (Module.End E V)ˣ) :
    ∃ lam : Fin n → ℤ, Antitone lam ∧
      ∃ k₁ : (Module.End E V)ˣ, relativeEndUnits E k₁ ∈ L.unitFiltration 0 ∧
      ∃ k₂ : (Module.End E V)ˣ, relativeEndUnits E k₂ ∈ L.unitFiltration 0 ∧
      ∃ d : (Module.End E V)ˣ,
        (∀ j, (d : Module.End E V) ((L.subfieldChain E hE).extendedBasis a j) =
          (ϖ : E) ^ lam j • (L.subfieldChain E hE).extendedBasis a j) ∧ y = k₁ * d * k₂ := by
  let C := L.subfieldChain E hE
  obtain ⟨lam, hlam, k₁, hk₁, k₂, hk₂, d, hd, hy⟩ :=
    C.exists_cartan_periodOne (L.subfieldChain_period_eq_one E hE hper) a hϖ y
  have hC (i : ℤ) (v : V) : v ∈ C.lattice i ↔ v ∈ L.lattice i :=
    L.mem_subfieldChain_lattice E hE i v
  exact ⟨lam, hlam, k₁, (L.mem_unitFiltration_restrictScalars_iff C hC 0 k₁).2 hk₁,
    k₂, (L.mem_unitFiltration_restrictScalars_iff C hC 0 k₂).2 hk₂, d, hd, hy⟩

end LatticeChain

end Subfield

section Stratum

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type*} [AddCommGroup V] [Module F V]

set_option linter.style.haveILetI false in
set_option synthInstance.maxHeartbeats 40000 in
set_option maxHeartbeats 600000 in
/-- **Cartan decomposition `B^× = U(𝔅) D U(𝔅)` for a maximal order (BK93 (5.2.8)).** Let
`[𝔄, n, r, β]` be a pure stratum whose chain period equals `e(F[β]|F)`, so that
`𝔅 = 𝔄 ∩ End_{F[β]}(V)` is a maximal order, and put `E = F[β]`. For every `𝔬_E`-basis `a` of
the zeroth lattice and every uniformizer `ϖ` of `𝔬_E`, every `y ∈ B^×` is `k₁ d k₂` with
`k₁, k₂ ∈ U(𝔅)` and `d` the restriction of scalars of an `E`-linear automorphism acting on the
`E`-basis extending `a` by `d (a j) = ϖ ^ (λ j) • a j`, `λ` antitone. -/
theorem Stratum.exists_centralizer_cartan (S : Stratum 𝒪[F] F V) (hS : S.IsPure)
    (hper : S.chain.period = elementRamificationIndex F S.b) :
    letI := hS.1.fst.toField
    haveI : FiniteDimensional F (elementAlgebra S.b) :=
      S.chain.finiteDimensional_subfield (elementAlgebra S.b)
    haveI := subfieldIntegers_isDiscreteValuationRing F (elementAlgebra S.b)
    haveI := subfieldIntegers_isFractionRing F (elementAlgebra S.b)
    ∀ {n : ℕ} (a : Module.Basis (Fin n) (subfieldIntegers F (elementAlgebra S.b))
        ((S.chain.subfieldChain (elementAlgebra S.b) hS.1.snd).lattice 0))
      {ϖ : subfieldIntegers F (elementAlgebra S.b)}, Irreducible ϖ →
      ∀ y ∈ centralizerUnitGroup S.b, ∃ lam : Fin n → ℤ, Antitone lam ∧
        ∃ k₁ ∈ relativeUnitFiltration S.chain S.b 0, ∃ k₂ ∈ relativeUnitFiltration S.chain S.b 0,
        ∃ d : (Module.End (elementAlgebra S.b) V)ˣ,
          (∀ j, (d : Module.End (elementAlgebra S.b) V)
              ((S.chain.subfieldChain (elementAlgebra S.b) hS.1.snd).extendedBasis a j) =
            (ϖ : elementAlgebra S.b) ^ lam j •
              (S.chain.subfieldChain (elementAlgebra S.b) hS.1.snd).extendedBasis a j) ∧
          y = k₁ * relativeEndUnits (elementAlgebra S.b) d * k₂ := by
  letI := hS.1.fst.toField
  haveI : FiniteDimensional F (elementAlgebra S.b) :=
    S.chain.finiteDimensional_subfield (elementAlgebra S.b)
  haveI := subfieldIntegers_isDiscreteValuationRing F (elementAlgebra S.b)
  haveI := subfieldIntegers_isFractionRing F (elementAlgebra S.b)
  intro n a ϖ hϖ y hy
  let E := elementAlgebra S.b
  have hper' : S.chain.period = subfieldRamificationIndex F E := by
    rw [hper, elementRamificationIndex, dite_eq_left_of_eq_true (eq_true hS.1.fst)]
  rw [← relativeEndUnits_range_eq_centralizer S.b hS.1.fst] at hy
  obtain ⟨x, rfl⟩ := hy
  obtain ⟨lam, hlam, k₁, hk₁, k₂, hk₂, d, hd, hx⟩ :=
    S.chain.exists_subfield_cartan E hS.1.snd hper' a hϖ x
  have hcen (k : (Module.End E V)ˣ) : relativeEndUnits E k ∈ centralizerUnitGroup S.b := by
    rw [← relativeEndUnits_range_eq_centralizer S.b hS.1.fst]
    exact ⟨k, rfl⟩
  refine ⟨lam, hlam, relativeEndUnits E k₁, ⟨hcen k₁, hk₁⟩, relativeEndUnits E k₂,
    ⟨hcen k₂, hk₂⟩, d, hd, ?_⟩
  rw [hx, map_mul, map_mul]

end Stratum

end Langlands.BushnellKutzko
