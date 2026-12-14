import Langlands.Covering.KazhdanPatterson.KPTameSeriesVector
import Langlands.Covering.KazhdanPatterson.KPSphericalPositiveTransfer

/-! # Comparing normalized Cartan sums at a prescribed lattice character -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa Multiplicative ValuativeRel Conductor
open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r : ℕ}

section Models

variable {G C G' C' : Type*} [Group G] [Group C] [Group G'] [Group C']
  (M : CoverSphericalModel (valuation F) r G C) (N : CoverSphericalModel (valuation F) r G' C')

/-- Cartan sum in the normalized basis, parametrized before inserting the half modulus. -/
def CoverSphericalModel.normalizedCartanSum (b : SphericalDominantExponents r)
    (z : Multiplicative (Fin (r+1) → ℤ) →* ℂˣ) : ℂ :=
  M.cartanFactor b * M.cartanSum b (z * M.latticeModulus)

/-- The recursion preserves the character obtained by removing the lattice half modulus. -/
theorem CoverSphericalModel.normalized_cartanSum_eq [TopologicalSpace G'] [IsTopologicalGroup G']
    (hM : M.HasSphericalRecursion) (hN : N.HasSphericalRecursion)
    (hn : M.n = 1) (hπ : N.ϖ = M.ϖ) (hc : IsCompact (N.κ.range : Set G'))
    (hop : IsOpen (N.κ.range : Set G')) (z : Multiplicative (Fin (r+1) → ℤ) →* ℂˣ)
    (hz : z (ofAdd 1) = M.χ M.tC) (hz' : z (ofAdd 1) = N.χ N.tC)
    (b : SphericalDominantExponents r) :
    N.normalizedCartanSum b z = M.normalizedCartanSum b z := by
  have hw : (z * M.latticeModulus) (ofAdd 1) = M.χ M.tC := by
    rw [MonoidHom.mul_apply, M.latticeModulus_one, mul_one, hz]
  have hw' : (z * N.latticeModulus) (ofAdd 1) = N.χ N.tC := by
    rw [MonoidHom.mul_apply, N.latticeModulus_one, mul_one, hz']
  have ho := ord_eq_one_of_isUniformizingElement M.hϖ
  unfold normalizedCartanSum cartanFactor
  rw [← N.sphericalEigenvalue_normalizedCartanFunction b _ hw',
    ← M.sphericalEigenvalue_normalizedCartanFunction b _ hw]
  apply M.eigenvalue_eq_of_perm N b _ hw hn hπ ho hc hop _ hw'
  intro V _ _ hV w
  exact M.permAverage_eq_of_recursion N b V hM hN (hz.symm.trans hz')
    (hV.trans (M.cartanStabilizer_le N b hn hπ)) hV ho (by rwa [hπ]) w z hz

end Models

variable {n : ℕ} [NeZero n] {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  (hD : IsKPNormalizedIntegralSplitData σ D hn)
  (hζ : (primitiveRoots n F).Nonempty)
  (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hσ : ∀ a b : Fin (r + 1) → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (χt : Subgroup.center σ.Extension →* ℂˣ)
  (hε : ∀ a, χt ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a)
  (hunr : ∀ z : Subgroup.center σ.Extension, z.val ∈ D.lift.range → χt z = 1)
  (χ : Fˣ →* ℂˣ) (hu : ∀ a : Fˣ, GeneralLinear.scalar a ∈
    integralSubgroup (FML.ringOfIntegers F) r → χ a = 1)

local notation "M" => linearSphericalModel hϖ χ hu
local notation "N" => kpCoverSphericalModel hD hζ hn1 hA H c hH hσ hϖ ε χt hε hunr

/-- The two sums at a common tuple differ by the ratio of the two half moduli.
Only the restriction of the central characters to a uniformizer needs to be specified. -/
theorem kpTame_cartanSum_eq (z : Fin (r+1) → ℂˣ)
    (hz : kpLatticeCharacter z (ofAdd 1) = χ ϖ)
    (hz' : (kpLatticeCharacter z * (N).latticeModulus) (ofAdd 1) = χt (N).tC)
    (b : SphericalDominantExponents r) :
    let a := uniformizerDiagonal ϖ b.val
    ((kpDiagonalHalfModulus F (a ^ n) : ℂ) / (kpDiagonalHalfModulus F a : ℂ)) *
      (N).cartanSum b (kpLatticeCharacter z * (N).latticeModulus) =
      (M).cartanSum b (kpLatticeCharacter z * (M).latticeModulus) := by
  let := D.topology
  let := D.isTopologicalGroup
  let := LocalFieldTopology.t2Space F
  have hco : IsCompact ((N).κ.range : Set σ.Extension) ∧ IsOpen ((N).κ.range : Set σ.Extension) := by
    rw [show (N).κ.range = D.lift.range from range_kpSphericalIntegralLift hD]
    exact hD.compact_open
  rw [MonoidHom.mul_apply, (N).latticeModulus_one, mul_one] at hz'
  have h := (M).normalized_cartanSum_eq N
    (CoverSphericalModel.linear_recursion hϖ (ord_eq_one_of_isUniformizingElement hϖ) χ hu)
    (kpCover_recursion hD hζ hn1 hA H c hH hσ hϖ ε χt hε hunr) rfl rfl hco.1 hco.2
    (kpLatticeCharacter z) hz hz' b
  have hfac : (M).cartanFactor b = (kpDiagonalHalfModulus F (uniformizerDiagonal ϖ b.val) : ℂ) := by
    unfold CoverSphericalModel.cartanFactor
    rw [show (M).n = 1 from rfl, pow_one]
    rfl
  unfold CoverSphericalModel.normalizedCartanSum at h
  rw [hfac] at h
  dsimp only
  rw [div_mul_eq_mul_div, div_eq_iff (kpDiagonalHalfModulus_ne_zero _), mul_comm _ (kpDiagonalHalfModulus F _ : ℂ)]
  exact h

end Langlands.KazhdanPatterson
