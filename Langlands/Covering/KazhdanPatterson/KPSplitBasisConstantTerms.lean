import Langlands.Covering.KazhdanPatterson.KPSphericalRadicalIntegral
import Langlands.Covering.KazhdanPatterson.KPSphericalPositiveTransfer
import Langlands.Covering.KazhdanPatterson.KPSplitTransferFromBasis

/-! # The constant term identity for matching spherical coset functions -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange GeneralLinear GeneralLinear.Iwasawa Conductor Multiplicative MeasureTheory
open GeneralLinear.BlockShape (singletons)
open NormalizedTwoCocycle.Extension (projection projection_surjective sectionMap inl)
open TwistedVanDijk (unipotentSubgroup_locallyCompact unipotentSubgroup_secondCountable)

attribute [local instance] trivialCoefficientAction LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology unipotentSubgroup_locallyCompact
  unipotentSubgroup_secondCountable glMeasurableSpace glBorelSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r m n : ℕ}

/-- The basis comparison at the section of the diagonal power, for every diagonal. -/
def KPSplitBasisConstantTerms
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
    (D : LocalSplitData (projection σ)) (χt : Subgroup.center σ.Extension →* ℂˣ) (χ : Fˣ →* ℂˣ) : Prop :=
  ∀ (a b : Fin r → Fˣ) f ft, kpDominantDiagonal b →
    IsSphericalCosetFunction (TwistedVanDijk.integralGL F r) scalar χ (diagonalUnits b)
      (kpDiagonalHalfModulus F b) f →
    IsSphericalCosetFunction D.lift.range (Subgroup.center σ.Extension).subtype χt
      (sectionMap σ (diagonalUnits (b ^ n))) (kpDiagonalHalfModulus F (b ^ n)) ft →
    kpCoveredSplitConstantTerm σ hn ft a (sectionMap σ (diagonalUnits (a ^ n))) =
      kpSplitConstantTerm f a

local notation "B" => singletons (m + 1)
local notation "U" => GeneralLinear.BlockShape.unipotentSubgroup B F
local notation "μᵤ" => orbitalDescentRadicalHaar (E := F) B
local notation "K" => TwistedVanDijk.integralGL F (m + 1)

private def singletonUpper (y : U) : upperUnipotent (m + 1) F :=
  ⟨y.val, (B).unipotentSubgroup_le_upperUnipotent y.2⟩

private theorem singleton_measure (x : upperUnipotent (m + 1) F) :
    MeasurableSet {y : U | (x⁻¹ * singletonUpper y).val ∈ integralSubgroup (ValuativeRel.valuation F).integer m} ∧
    μᵤ {y : U | (x⁻¹ * singletonUpper y).val ∈ integralSubgroup (ValuativeRel.valuation F).integer m} = 1 := by
  let w : U := ⟨x.val, by rw [BlockShape.singletons_unipotentSubgroup]; exact x.2⟩
  let S : Set (U) := {y | y.val ∈ K}
  rw [integralSubgroup_eq_entrywise]
  change MeasurableSet ((w⁻¹ * ·) ⁻¹' S) ∧ μᵤ ((w⁻¹ * ·) ⁻¹' S) = 1
  constructor
  · have hs : IsOpen S := (TwistedVanDijk.isOpen_integralGL (m+1)).preimage continuous_subtype_val
    exact (hs.preimage (continuous_const.mul continuous_id)).measurableSet
  · rw [measure_preimage_mul]
    exact orbitalDescentRadicalHaar_integral B

private theorem diagonal_slice {E C : Type*} [Group E] [Group C]
    (M : CoverSphericalModel (ValuativeRel.valuation F) m E C)
    (L : (Fin (m + 1) → Fˣ) →* E)
    (hL : ∀ b, L (uniformizerDiagonal M.ϖ b) = M.t (ofAdd b))
    (hunit : ∀ u, (∀ i, u i ∈ FML.unitGroup F) → L u ∈ M.κ.range)
    (ho : FML.ord F (M.ϖ : F) = 1) (a : Fin (m + 1) → Fˣ) (b : Fin (m + 1) → ℤ)
    {u : Fin (m + 1) → Fˣ} (hu : ∀ i, u i ∈ FML.unitGroup F)
    (ha : a = uniformizerDiagonal M.ϖ b * u) (d : SphericalDominantExponents m) (z : ℂ) :
    (kpDiagonalHalfModulus F (a ^ M.n) : ℂ) *
        (∫ y : U, (z • M.normalizedCartanFunction d) (L a * M.nU (singletonUpper y)) ∂μᵤ) =
      z * ((M.latticeModulus (ofAdd b) : ℂ) *
        ∫ y : U, M.normalizedCartanFunction d (M.t (ofAdd b) * M.nU (singletonUpper y)) ∂μᵤ) := by
  have hφ := (M.isSphericalCosetFunction_normalizedCartanFunction d).isSphericalHeckeFunction
    M.κ.range M.χ M.ζ_comm
  have hm := kpDiagonalHalfModulus_mul_scalar_units_pow (uniformizerDiagonal M.ϖ b) u 1 M.n hu
  rw [show (fun _ : Fin (m + 1) => (1 : Fˣ)) = 1 from rfl, mul_one] at hm
  rw [ha, hm, M.latticeModulus_eq_halfModulus ho b, mul_comm (uniformizerDiagonal M.ϖ b) u,
    map_mul, hL]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, hφ.left_mul _ (hunit u hu), integral_const_mul]
  ring

set_option maxHeartbeats 1200000 in
/-- The diagonal constant terms of matching basis elements agree, with the powered
section on the cover and integral radical of measure one. -/
theorem kpSplitBasisConstantTerms [NeZero n]
    {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
    {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
    (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (hζ : (primitiveRoots n F).Nonempty) (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (hσ : ∀ a b : Fin r → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (χt : Subgroup.center σ.Extension →* ℂˣ) (χ : Fˣ →* ℂˣ)
    (hε : ∀ a : rootsOfUnity n F, χt ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a)
    (hunr : ∀ z : Subgroup.center σ.Extension, z.val ∈ D.lift.range → χt z = 1)
    (hχ : ∀ z, χt ⟨scalarPowerLift σ n z, scalarPowerLift_mem_center σ n hA z⟩ = χ z)
    : KPSplitBasisConstantTerms σ hn D χt χ := by
  cases r with
  | zero =>
    intro a b f ft _ hf hft
    have hd (a : Fin 0 → Fˣ) : diagonalUnits a = 1 := Subsingleton.elim _ _
    have hm (a : Fin 0 → Fˣ) : kpDiagonalHalfModulus F a = 1 := by simp [kpDiagonalHalfModulus]
    have h1 := sphericalCosetFunction_self _ _ hf
    have h1t := sphericalCosetFunction_self _ _ hft
    simp only [hd, hm, Complex.ofReal_one, show sectionMap σ 1 = 1 from rfl] at h1 h1t
    simp only [kpCoveredSplitConstantTerm, kpSplitConstantTerm, hd, hm,
      show sectionMap σ 1 = 1 from rfl, one_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    rw [Subsingleton.elim y 1, map_one, Subgroup.coe_one, h1, h1t]
  | succ m =>
    intro a b f ft hb hf hft
    let π := GroupScheme.SplitTorusValuation.uniformizerUnit F
    have hπ := BruhatTits.SpecialCompact.uniformizerUnit_isUniformizingElement F
    have ho : FML.ord F (π : F) = 1 := LocalField.ord_uniformizer F
    have hur := kpSphericalLinearCharacter_unramified hD hA χt χ hunr hχ
    let M := linearSphericalModel hπ χ hur
    let N := kpCoverSphericalModel hD hζ hn1 hA H c hH hσ hπ ε χt hε hunr
    let L := kpSphericalDiagonalLift H c hA hσ
    let _ := D.topology
    let _ := D.isTopologicalGroup
    have hK : M.κ.range = TwistedVanDijk.integralGL F (m+1) := by
      change (integralSubgroup (FML.ringOfIntegers F) m).subtype.range = _
      rw [Subgroup.range_subtype, integralSubgroup_eq_entrywise]
    have hKt : N.κ.range = D.lift.range := range_kpSphericalIntegralLift hD
    have hL (b : Fin (m + 1) → ℤ) :
        diagonalUnits (uniformizerDiagonal M.ϖ b) = M.t (ofAdd b) := rfl
    have hLt (b : Fin (m + 1) → ℤ) : L (uniformizerDiagonal N.ϖ b) = N.t (ofAdd b) := rfl
    have hu (u : Fin (m + 1) → Fˣ) (hu : ∀ i, u i ∈ FML.unitGroup F) :
        diagonalUnits u ∈ M.κ.range := by
      rw [hK]
      exact (diagonalUnits_mem_integralSubgroup_iff u).2 hu
    have hut (u : Fin (m + 1) → Fˣ) (hu : ∀ i, u i ∈ FML.unitGroup F) :
        L u ∈ N.κ.range := kpSphericalDiagonalLift_mem_range hD H c hA hσ hu
    have hC : M.χ M.tC = N.χ N.tC := (hχ π).symm
    obtain ⟨d, l, u, hu', he⟩ := exists_normalized_uniformizerDiagonal_mul hπ ho hb
    have hf' : IsSphericalCosetFunction M.κ.range M.ζ M.χ (diagonalUnits b)
        (kpDiagonalHalfModulus F (b ^ M.n)) f := by
      rw [hK, show M.n = 1 from rfl, pow_one]
      exact hf
    have hft' : IsSphericalCosetFunction N.κ.range N.ζ N.χ (L b)
        (kpDiagonalHalfModulus F (b ^ N.n)) ft := by
      rw [hKt]
      exact hft
    have hnU (y : (singletons (m+1)).unipotentSubgroup F) :
        kpBlockRadicalLift σ hn (singletons (m+1)) y = N.nU (singletonUpper y) :=
      blockUnipotentSplitting_apply hn (projection_surjective σ) σ.ker_projection_le_center
        (σ.ker_projection_pow n (fun a => Subtype.ext a.property)) _ y
    have hco : IsCompact (N.κ.range : Set σ.Extension) ∧ IsOpen (N.κ.range : Set σ.Extension) := by
      rw [hKt]
      exact hD.compact_open
    have hcmp := M.normalizedRadicalComparison_of_recursion
      (orbitalDescentRadicalHaar (E := F) (singletons (m+1))) singletonUpper singleton_measure N
      (CoverSphericalModel.linear_recursion hπ ho χ hur)
      (kpCover_recursion hD hζ hn1 hA H c hH hσ hπ ε χt hε hunr) hC rfl rfl ho
      (by rw [hK]; exact TwistedVanDijk.isCompact_integralGL _)
      (by rw [hK]; exact TwistedVanDijk.isOpen_integralGL _) hco.1 hco.2 d
    obtain ⟨e, v, hv, ha⟩ := exists_uniformizerDiagonal_mul hπ a
    have hz : M.χ (M.tC ^ l) = N.χ (N.tC ^ l) := by rw [map_zpow, map_zpow, hC]
    rw [M.sphericalCosetFunction_eq_smul_normalizedCartanFunction diagonalUnits hL hu d l hu' he hf',
      N.sphericalCosetFunction_eq_smul_normalizedCartanFunction L hLt hut d l hu' he hft', hz]
    unfold kpCoveredSplitConstantTerm kpSplitConstantTerm
    simp only [hnU]
    let z : ℂ := N.χ (N.tC ^ l)
    have hlin := diagonal_slice M diagonalUnits hL hu ho a e hv ha d z
    rw [show M.n = 1 from rfl, pow_one] at hlin
    exact (diagonal_slice N L hLt hut ho a e hv ha d z).trans
      ((congrArg (z * ·) (hcmp e).symm).trans hlin.symm)

end Langlands.KazhdanPatterson
