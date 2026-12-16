import Langlands.Covering.KazhdanPatterson.KPSectionOpposite
import Langlands.Covering.KazhdanPatterson.KPCoveredCellExact
import Langlands.Covering.KazhdanPatterson.KPCoveredCellGeneric
import Langlands.BaseChange.StandardIwahoriBlockFactorization
import Langlands.BaseChange.CyclicJacquetColumnFixed

/-! # Detection of spherical representations by oppositely ordered section exponents -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands
open BaseChange Jacquet CharZeroLocalField ValuativeRel
open BushnellKutzko.SplitTypeJacquet (J0 blkOf)
open private parahoric_lower_le_principalLevel from Langlands.BaseChange.CyclicJacquetColumnFixed
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  (hD : IsKPNormalizedIntegralSplitData σ D hn)

local notation "B" => singletons (m+1)
local notation "I" => (B).leviCongruenceOpenSubgroup F
local notation "J" => kpLiftedUpperIwahori σ D
local notation "J₀" => J0 F (blkOf B)
local notation "T" => kpParabolicTriple σ D hn B

set_option maxHeartbeats 1000000

include hD in
/-- The lifted upper Iwahori lies in the product of the canonical upper
unipotent subgroup and the level used by the regular cells. -/
theorem kpLiftedUpperIwahori_factor_cell :
    letI := D.topology
    ∀ k ∈ J, ∃ u ∈ (T).U, ∃ a ∈ D.liftSubgroup I, k = u * a := by
  let _ := D.topology
  intro k hk
  obtain ⟨⟨x, rfl⟩, hx⟩ := hk
  change projection σ (D.lift x) ∈ J₀ at hx
  rw [D.projects] at hx
  obtain ⟨l, hl, d, hd, u, hu, he⟩ := standardIwahoriBlockFactorization F B _ (inv_mem hx)
  have hl' : l ∈ (B).leviCongruenceSubgroup F :=
    (B).principalLevel_le_leviCongruenceSubgroup F
      (parahoric_lower_le_principalLevel B B le_rfl hl)
  have hd' : d ∈ (B).leviCongruenceSubgroup F := by
    apply (show Conductor.principalLevelSubgroup F m 0 ⊓ (B).leviSubgroup F ≤
      (B).leviCongruenceSubgroup F from le_sup_left)
    refine ⟨?_, hd.2⟩
    change d ∈ Conductor.principalLevelSubgroup F m 0
    rw [Conductor.principalLevelSubgroup_zero]
    change d ∈ Conductor.integralSubgroup 𝒪[F] m
    rw [Conductor.mem_integralSubgroup, ← GeneralLinearGroup.mem_integralSubgroup]
    exact iwahori_le_integralSubgroup hd.1
  let y : D.base := ⟨u, by
    change u ∈ D.base.toSubgroup
    rw [hD.1]
    exact iwahori_le_integralSubgroup hu.1⟩
  let z : D.base := ⟨l*d, kpCellLevel_le_base σ D hD (mul_mem hl' hd')⟩
  have hxy : x⁻¹ = z * y := Subtype.ext he
  have hy : D.lift y ∈ (T).U := hD.2.2.2 y (by
    rw [← singletons_unipotentSubgroup]
    exact hu.2)
  have hz : D.lift z ∈ D.liftSubgroup I := ⟨z, mul_mem hl' hd', rfl⟩
  refine ⟨_, inv_mem hy, _, inv_mem hz, ?_⟩
  rw [← _root_.mul_inv_rev, ← map_mul, ← hxy, map_inv, inv_inv]

/-- Projection onto integral torus invariants of the Borel Jacquet module
from the upper Iwahori invariants. -/
def kpSectionIwahoriJacquet (hD : IsKPNormalizedIntegralSplitData σ D hn) :
    letI := D.topology
    ∀ A : Langlands.SmoothRep.{0,0,0} ℂ σ.Extension,
    fixedVectors A.representation (J).toSubgroup →ₗ[ℂ]
      fixedVectors (action A.representation (T).U (T).M (T).normalizes) (kpCoveredCellLevel σ D) := by
  let _ := D.topology
  intro A
  refine ((Jacquet.mk A.representation (T).U).comp
    (fixedVectors A.representation (J).toSubgroup).subtype).codRestrict _ ?_
  intro x t
  have ht : t.val.val ∈ D.lift.range := ((D.mem_liftSubgroup_iff I _).mp t.property).1
  have htJ : t.val.val ∈ J := by
    refine ⟨ht, mem_iwahori_of_mem_integralSubgroup_of_mem_upperTriangular ?_ ?_⟩
    · obtain ⟨k, hk⟩ := ht
      rw [← hk, D.projects]
      exact hD.1 ▸ k.property
    · rw [← diagonalUnits_kpTorusCoordinates σ t.val, mem_upperTriangularSubgroup_iff]
      intro i j hij
      rw [diagonalUnits_val, Matrix.diagonal_apply_ne _ hij.ne']
  change action A.representation (T).U (T).M (T).normalizes t.val
    (Jacquet.mk A.representation (T).U x.val) = Jacquet.mk A.representation (T).U x.val
  rw [action_mk]
  exact congrArg (Jacquet.mk A.representation (T).U) (x.property ⟨_, htJ⟩)

variable (hnp : n.Coprime (residueChar F)) {ϖ : Fˣ}

include hnp in
theorem kpSectionIwahoriJacquet_surjective (hϖ : valuation F (ϖ : F) < 1) :
    letI := D.topology
    ∀ A : Langlands.SmoothRep.{0,0,0} ℂ σ.Extension, A.IsAdmissible →
      Function.Surjective (kpSectionIwahoriJacquet hD A) := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ := D.t2Space
  let _ := D.locallyCompactSpace
  let _ := D.totallyDisconnectedSpace
  intro A hA x
  let w : StrictWeight (m+1) := ⟨fun i => -(i.val : ℤ), fun _ _ h =>
    neg_lt_neg (Int.ofNat_lt.mpr (Fin.lt_def.mp h))⟩
  have hs := fixedJacquetMap_surjective_of_iwahoriContraction A.representation A.isSmooth
    (D.isCompact_liftSubgroup I ((B).isCompact_leviCongruenceOpenSubgroup F))
    (kpCoveredRegularCell_contraction σ D hn (kpCellLevel_le_base σ D hD) hnp (kpCell_strict hϖ w))
    (T).normalizes (hA.2 (D.liftOpenSubgroup I))
  obtain ⟨y, rfl⟩ := hs x
  refine ⟨⟨_, Compact.averageMap_mem_fixedVectors A.representation A.isSmooth J
    (isCompact_kpLiftedUpperIwahori hD) y.val⟩, Subtype.ext ?_⟩
  apply map_averageMap_of_forall_eq A.representation A.isSmooth J (isCompact_kpLiftedUpperIwahori hD)
    (Jacquet.mk A.representation (T).U) y.val (Jacquet.mk A.representation (T).U y.val)
  intro k
  obtain ⟨u, hu, a, ha, he⟩ := kpLiftedUpperIwahori_factor_cell hD k k.property
  have hy : A.representation a y.val = y.val := y.property ⟨a, ha⟩
  rw [he, map_mul, Module.End.mul_apply, hy]
  exact Jacquet.mk_apply_subgroup A.representation (T).U ⟨u, hu⟩ y.val

variable (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hσ : ∀ t u : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

/-- The total section multiplicity is bounded by the Iwahori dimension. -/
theorem card_kpSectionCellExponents_le (hϖ : valuation F (ϖ : F) < 1) :
    letI := D.topology
    ∀ (A : Langlands.SmoothRep.{0,0,0} ℂ σ.Extension) (hA : A.IsAdmissible),
      (kpSectionCellExponents σ D H c hσ hn (kpCellLevel_le_base σ D hD) hnp hϖ
        A.representation hA).card ≤ kpLevelDimension J A := by
  let _ := D.topology
  intro A hA
  let := hA.2 J
  have hs := kpSectionIwahoriJacquet_surjective hD hnp hϖ A hA
  dsimp only [kpSectionCellExponents]
  erw [@card_kpLatticeExponents _ _ _ _ (Module.Finite.of_surjective _ hs) _]
  exact LinearMap.finrank_le_finrank_of_surjective hs

/-- In all tame degrees, an exponent with nonincreasing norms detects a
spherical irreducible representation, including at reducibility ratios. -/
theorem kpSpherical_of_antitone_sectionExponent [NeZero n]
    (hζ : (primitiveRoots n F).Nonempty)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hϖ : IsUniformizingElement (valuation F) ϖ)
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} (X : KPGenuineSmoothRep.{0,0} σ D.topology ε)
    (z : Fin (m+1) → ℂˣ) (hord : Antitone fun i => ‖(z i : ℂ)‖) :
    letI := D.topology
    ∀ (hX : X.obj.IsAdmissible), X.obj.IsIrreducible →
      z ∈ kpSectionCellExponents σ D H c hσ hn (kpCellLevel_le_base σ D hD) hnp hϖ.1
        X.obj.representation hX → fixedVectors X.obj.representation D.lift.range ≠ ⊥ := by
  let _ := D.topology
  intro hX hi hz
  obtain ⟨P, hp, hk, he⟩ := exists_kpSectionCellEmbedding σ D hn H c hσ (kpCellLevel_le_base σ D hD)
    hnp hϖ.1 X z hX hi hz
  rw [kpCoveredCellLevel_eq σ D hn hD] at hk
  have htame : (n : 𝓀[F]) ≠ 0 := fun h =>
    (residueChar_prime F).coprime_iff_not_dvd.mp hnp.symm
      ((CharP.cast_eq_zero_iff 𝓀[F] (ringChar 𝓀[F]) n).mp h)
  have htuple : P.sectionTuple H c hσ ϖ = z := funext he
  apply P.fixed_of_antitone hD H c hσ hζ hH htame hn1 hϖ hk (by rwa [htuple]) X.obj hp
  intro hb
  have hc := card_kpSectionCellExponents_le hD hnp H c hσ hϖ.1 X.obj hX
  rw [kpLevelDimension, hb, finrank_bot, Nat.le_zero, Multiset.card_eq_zero] at hc
  rw [hc] at hz
  exact Multiset.notMem_zero _ hz

end Langlands.KazhdanPatterson
