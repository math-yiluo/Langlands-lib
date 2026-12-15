import Langlands.Covering.KazhdanPatterson.KPCellExponentMatch
import Langlands.Covering.KazhdanPatterson.KPFixedLevelInduction
import Langlands.Representation.Character.CompositionFactorCharacter

/-! # Multiplicities and exact sequences for covered regular cells -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear.BlockShape JacquetLanglands BaseChange Jacquet CharZeroLocalField
open HarmonicAnalysis _root_.MeasureTheory Langlands.SmoothRep
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (ho : Odd n)
  (hD : ((singletons (r+1)).leviCongruenceOpenSubgroup F).toSubgroup ≤ D.base.toSubgroup)
  (hnp : n.Coprime (residueChar F)) {ϖ : Fˣ} (hϖ : ValuativeRel.valuation F (ϖ : F) < 1)
set_option quotPrecheck false in
local notation "I" => (singletons (r+1)).leviCongruenceOpenSubgroup F
local notation "E" => kpCoveredCellExponents σ D hn ho hD hnp hϖ

/-- Multiplicity of a normalized tuple on the covered regular cell. -/
def kpCoveredCellCount :
    letI := D.topology
    ∀ (A : Langlands.SmoothRep.{0,0,0} ℂ σ.Extension), A.IsAdmissible → (Fin (r+1) → ℂˣ) → ℕ := by
  let _ := D.topology
  intro A hA z
  exact (E A.representation hA).count z

set_option maxHeartbeats 1200000 in
/-- Normalized exponents are additive on exact sequences with the given kernel action. -/
theorem kpCoveredCellExponents_add [Fintype (rootsOfUnity n F)] (ε : rootsOfUnity n F →* ℂˣ) :
    letI := D.topology
    ∀ (A M C : Langlands.SmoothRep.{0,0,0} ℂ σ.Extension) (hA : A.IsAdmissible)
      (hM : M.IsAdmissible) (hC : C.IsAdmissible)
      (f : A.representation.IntertwiningMap M.representation)
      (g : M.representation.IntertwiningMap C.representation),
    IsShortExact f g → (∀ z x, M.representation (inl σ z) x = (ε z : ℂ) • x) →
      E M.representation hM = E A.representation hA + E C.representation hC := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ := D.t2Space
  let _ := D.locallyCompactSpace
  let _ := D.totallyDisconnectedSpace
  let : MeasurableSpace σ.Extension := borel _
  have : BorelSpace σ.Extension := ⟨rfl⟩
  intro A M C hA hM hC f g hex hε
  have h₁ (z) (x : A) : A.representation (inl σ z) x = (ε z : ℂ) • x := by
    apply hex.1
    rw [f.isIntertwining, hε, map_smul]
  have h₂ (z) (x : C) : C.representation (inl σ z) x = (ε z : ℂ) • x := by
    obtain ⟨y, rfl⟩ := hex.2.1 x
    rw [← g.isIntertwining, hε, map_smul]
  let μ := (Measure.haar : Measure σ.Extension)
  have hm : (μ.real (D.liftSubgroup I : Set σ.Extension) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ENNReal.toReal_pos (ne_of_gt ((D.isOpen_liftSubgroup I).measure_pos μ
      ⟨1, (D.liftSubgroup I).one_mem⟩))
      (D.isCompact_liftSubgroup I ((singletons (r+1)).isCompact_leviCongruenceOpenSubgroup F)).measure_ne_top).ne'
  have hc : (Fintype.card (rootsOfUnity n F) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply kpCellCharacterSum_injective
  funext w
  unfold kpCellCharacterSum
  rw [Multiset.map_add, Multiset.sum_add]
  apply mul_left_cancel₀ (mul_ne_zero hc hm)
  rw [mul_add, ← kpProjectedRegularCell_expansion σ D hn ho hD hnp hϖ ε _ hε w μ hM,
    ← kpProjectedRegularCell_expansion σ D hn ho hD hnp hϖ ε _ h₁ w μ hA,
    ← kpProjectedRegularCell_expansion σ D hn ho hD hnp hϖ ε _ h₂ w μ hC,
    Character.distribution_eq_add_of_isShortExact μ A M C hA hM hC f g hex]
  rfl

/-- The lattice exponents count the entire fixed space with multiplicity. -/
theorem card_kpLatticeExponents {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Multiplicative (Fin d → ℤ) →* Module.End ℂ V) :
    (kpLatticeExponents ρ).card = Module.finrank ℂ V := by
  have h := trace_eq_kpLatticeExponents ρ 1
  simpa using h.symm

set_option maxHeartbeats 1000000 in
theorem card_kpCoveredCellExponents_le :
    letI := D.topology
    ∀ (A : Langlands.SmoothRep.{0,0,0} ℂ σ.Extension) (hA : A.IsAdmissible),
      (E A.representation hA).card ≤ kpLevelDimension (D.liftOpenSubgroup I) A := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ := D.t2Space
  let _ := D.locallyCompactSpace
  let _ := D.totallyDisconnectedSpace
  intro A hA
  let w : StrictWeight (r+1) := ⟨fun i => -(i.val : ℤ), fun _ _ h =>
    neg_lt_neg (Int.ofNat_lt.mpr (Fin.lt_def.mp h))⟩
  let := hA.2 (D.liftOpenSubgroup I)
  have hs := fixedJacquetMap_surjective_of_iwahoriContraction A.representation A.isSmooth
    (D.isCompact_liftSubgroup I ((singletons (r+1)).isCompact_leviCongruenceOpenSubgroup F))
    (kpCoveredRegularCell_contraction σ D hn hD hnp (kpCell_strict hϖ w))
    (kpParabolicTriple σ D hn (singletons (r+1))).normalizes (hA.2 (D.liftOpenSubgroup I))
  dsimp only [kpCoveredCellExponents]
  erw [@card_kpLatticeExponents _ _ _ _ (Module.Finite.of_surjective _ hs) _]
  exact LinearMap.finrank_le_finrank_of_surjective hs

local notation "m" => kpCoveredCellCount σ D hn ho hD hnp hϖ

theorem kpCoveredCellCount_vanish_of_level_zero :
    letI := D.topology
    ∀ (A : Langlands.SmoothRep.{0,0,0} ℂ σ.Extension) (hA : A.IsAdmissible),
    kpLevelDimension (D.liftOpenSubgroup I) A = 0 → ∀ z, m A hA z = 0 := by
  let _ := D.topology
  intro A hA hI z
  have h := card_kpCoveredCellExponents_le σ D hn ho hD hnp hϖ A hA
  rw [hI, Nat.le_zero, Multiset.card_eq_zero] at h
  simp only [kpCoveredCellCount, h, Multiset.count_zero]

theorem kpCoveredCellCount_add [Fintype (rootsOfUnity n F)] (ε : rootsOfUnity n F →* ℂˣ) :
    letI := D.topology
    ∀ (M : Langlands.SmoothRep.{0,0,0} ℂ σ.Extension) (hM : M.IsAdmissible)
      (S : Subrepresentation M.representation) (hS : (M.subrepresentation S).IsAdmissible)
      (hQ : (M.quotient S).IsAdmissible),
    (∀ z x, M.representation (inl σ z) x = (ε z : ℂ) • x) →
    ∀ z, m M hM z = m (M.subrepresentation S) hS z + m (M.quotient S) hQ z := by
  let _ := D.topology
  intro M hM S hS hQ hε z
  have he : LinearMap.range (hom (M.subtype S)).toLinearMap =
      LinearMap.ker (hom (M.mkQ S)).toLinearMap := by
    change LinearMap.range S.toSubmodule.subtype = LinearMap.ker S.toSubmodule.mkQ
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  have hadd := kpCoveredCellExponents_add σ D hn ho hD hnp hϖ ε _ M _ hS hM hQ
    (hom (M.subtype S)) (hom (M.mkQ S)) ⟨M.subtype_injective S, M.mkQ_surjective S, he⟩ hε
  simp only [kpCoveredCellCount, hadd, Multiset.count_add]

end Langlands.KazhdanPatterson
