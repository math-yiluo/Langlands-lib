import Langlands.BaseChange.CyclicInductionMultiplicationReduction
import Langlands.BaseChange.CyclicInductionGerms
import Langlands.BaseChange.CyclicInductionSphericalSlopeTraceStatement
import Langlands.BaseChange.CyclicInductionPadicCompositeUnitMatching

/-! # Spherical germ expansions and the reduction to compact slope traces -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Langlands.BaseChange

open GeneralLinear Geometric HarmonicAnalysis Hecke JacquetLanglands MeasureTheory
  QuotientIntegration TraceFormula Unramified ValuativeRel Correspondence
open BushnellKutzko BushnellKutzko.SplitTypeJacquet RotationCosetTables CyclicSteinbergRotationTrace

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearMeasurable
  heckeGeneralLinearBorel LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- Write an arbitrary signed determinant order divided by a positive rank in lowest terms. -/
private theorem reducedOrder {m : ℕ} (hm : 0 < m) (a : ℤ) :
    ∃ (e s : ℕ) (d : ℤ), 0 < e ∧ e * s = m ∧ Int.gcd (e : ℤ) d = 1 ∧ a = d * (s : ℤ) := by
  have hs : 0 < Int.gcd (m : ℤ) a := by
    rw [Int.gcd_def, Int.natAbs_natCast]
    exact Nat.gcd_pos_of_pos_left _ hm
  obtain ⟨e, d, hcop, he, hd⟩ := Int.exists_gcd_one hs
  have hpos : 0 < e := pos_of_mul_pos_left (he ▸ (by exact_mod_cast hm : 0 < (m : ℤ)))
    (by positivity)
  refine ⟨e.toNat, Int.gcd (m : ℤ) a, d, Int.pos_iff_toNat_pos.mp hpos, ?_, ?_, hd⟩
  · apply Int.ofNat_injective
    change ((e.toNat * Int.gcd (m : ℤ) a : ℕ) : ℤ) = (m : ℤ)
    rw [Nat.cast_mul, Int.toNat_of_nonneg hpos.le]
    exact he.symm
  · rwa [Int.toNat_of_nonneg hpos.le]

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

private theorem sphericalVolume (l : ℕ) :
    sphericalHaar F l (standardMaximalCompact F.Carrier (l + 1)) = 1 := by
  rw [← coe_sphericalOpenSubgroup F l]
  exact sphericalHaar_self F l

/-- Extract the actual signed trace family witnessing an expansion on a spherical test. -/
theorem IsCyclicCompactGermExpansion.sphericalTrace {l s r e : ℕ}
    {hN : e * (r * s) = l + 1} {hr : 0 < r} {he : 0 < e}
    {π : 𝒪[F.Carrier]} {hπ : Irreducible π} {κ : F.Carrierˣ →* Circle}
    {γ : GeneralLinear (l + 1) F.Carrier} {ν : Measure (LeftQuotient (glCentralizer γ))}
    {d : ℤ} {c : F.Carrierˣ} {g : s.Partition → ℂ}
    (hg : IsCyclicCompactGermExpansion.{u,v} F hN hr he hπ κ (sphericalHaar F l) γ ν d c g)
    (φ : SphericalHeckeAlgebra F l) :
    ∃ t : s.Partition → ℂ, IsCyclicInductionSlopeTrace.{u,v} F hN hr he hπ κ d c φ t ∧
      kappaOrbitalIntegral κ γ ν φ = ∑ β, g β * t β := by
  classical
  obtain ⟨hP, A, hA, hnorm, hsum⟩ := hg
  let J := J0 F.Carrier (blkOf (BlockShape.singletons (l + 1)))
  have hJ : J ≤ (sphericalOpenSubgroup F l).toSubgroup := J0_le_Kint _
  let f := HeckeAlgebra.Corner.toBiInvariant (sphericalHaar F l) (sphericalOpenSubgroup F l)
    (sphericalOpenSubgroup_isCompact F l) φ
  have h := hsum f.val (TestFunction.biInvariant_antitone hJ hJ f.property)
  refine ⟨_, ⟨hP, A, hA, hnorm, fun _ => rfl⟩, ?_⟩
  exact h

/-- The partition trace identity implies the full matching identity. -/
def CyclicInductionTraceReductionStatement : Prop :=
  CyclicInductionSphericalSlopeTraceStatement.{u,v} → CyclicInductionFundamentalLemmaStatement.{u,v}

set_option maxHeartbeats 2600000 in
theorem cyclicInductionTraceReduction : CyclicInductionTraceReductionStatement.{u,v} := by
  classical
  intro htrace
  apply cyclicInductionMultiplicationReduction
  intro p _ F K _ _ _ S m E σ r n h hσ hu hp κ hker B hB a ha heig b hb φ γ' hγ'
  obtain ⟨hreg', z, C, hz, hC, rfl⟩ := hγ'
  have hrank := hσ.2.1
  subst r
  let r := Module.finrank F.Carrier S
  let : FiniteDimensional (Padic p) S := FiniteDimensional.trans (Padic p) F.Carrier S
  let : IsScalarTower (Padic p) S K.Carrier := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsGalois F.Carrier S := hσ.isGalois
  let : TopologicalSpace S := E.canonicalTopologicalData.topology
  let : ValuativeRel S := E.canonicalTopologicalData.valuativeRel
  let : IsNonarchimedeanLocalField S := E.canonicalTopologicalData.localField
  let : MeasurableSpace (GeneralLinear (m + 1) S) := heckeGeneralLinearMeasurable E _
  let : BorelSpace (GeneralLinear (m + 1) S) := heckeGeneralLinearBorel E _
  have hκ := continuous_kappa_of_unramified F E κ hu.symm hker
  have hB' (y : S) : y ∈ 𝒪[S] ↔ ∀ i, B.repr y i ∈ 𝒪[F.Carrier] := by
    simp only [mem_integer_iff_residueNormalizedAbsoluteValue_le_one]
    exact hB y
  have hC' (y : K.Carrier) : y ∈ 𝒪[K.Carrier] ↔ ∀ i, C.repr y i ∈ 𝒪[S] := hC y
  let γ := multiplicationMatrix C z
  have hreg := (isRegularSemisimple_restrictionEmbeddingAtRank B h γ).mpr hreg'
  obtain ⟨e, s, d, he, hes, hcop, ho⟩ := reducedOrder (Nat.succ_pos m)
    (E.canonicalTopologicalData.ord (determinant γ : S))
  have hF : e * (r * s) = n + 1 := by rw [mul_left_comm, hes, Nat.mul_comm]; exact h.symm
  have hE : e * (1 * s) = m + 1 := by rw [one_mul, hes]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F.Carrier]
  obtain ⟨πE, hπE⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[S]
  obtain ⟨c, hc⟩ := exists_cyclicGermScalingUnit F d
  obtain ⟨cE, hcE⟩ := exists_cyclicGermScalingUnit E d
  intro μTE _ _ μTF _ _ νE νF hνE hνF hmap
  let : (sphericalHaar E m).IsHaarMeasure := sphericalHaar_isHaar E m
  obtain ⟨gF, gE, hgF, hgE⟩ := cyclicInductionGermExistence F E K hu.symm κ hκ hker
    (Nat.succ_pos m) h he hF hE B C σ hσ z hreg d hcop ho hπ hπE c cE hc hcE
    (sphericalHaar F n) (sphericalHaar E m) (sphericalVolume F n) (sphericalVolume E m)
    μTF μTE νF νE hνF hνE
  have hcoeff := cyclicInductionGerms F K S hu.symm κ hκ hker z hz hp h B C hB' hC' σ hσ a ha heig
    hreg d he hF hE hcop ho hπ hπE c cE hc hcE (sphericalHaar F n) (sphericalHaar E m)
    (sphericalVolume F n) (sphericalVolume E m) μTF μTE hmap.symm νF νE hνF hνE gF gE hgF hgE
  obtain ⟨tF, htF, hsumF⟩ := IsCyclicCompactGermExpansion.sphericalTrace F hgF φ
  obtain ⟨tE, htE, hsumE⟩ := IsCyclicCompactGermExpansion.sphericalTrace E hgE (b φ)
  have ht := htrace p F E σ r n m Module.finrank_pos h hσ hu hp κ hκ hker b hb φ e s he
    hF hE d hcop c cE hc hcE hπ hπE tF tE htF htE
  rw [kappaOrbitalIntegral_one] at hsumE
  rw [hsumF, hsumE, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β _
  rw [← mul_assoc, hcoeff, ht]

end Langlands.BaseChange
