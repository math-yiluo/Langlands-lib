import Langlands.Covering.KazhdanPatterson.KPSectionWeylTrace
import Langlands.Covering.KazhdanPatterson.KPTameSphericalCharacter
import Langlands.Covering.KazhdanPatterson.KPNormalizedWeylIntertwiningProof
import Langlands.Representation.Category.ClassInvariants

/-! # Ordered section multiplicities of spherical subquotients -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa GeneralLinear.BlockShape JacquetLanglands BaseChange Jacquet CharZeroLocalField
open HarmonicAnalysis _root_.MeasureTheory Langlands.SmoothRep
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  (hD : IsKPNormalizedIntegralSplitData σ D hn)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hσ : ∀ a b : Fin (r+1) → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)
  (hnp : n.Coprime (residueChar F)) {ϖ : Fˣ} (hϖ : ValuativeRel.valuation F (ϖ : F) < 1)
local notation "I" => (singletons (r+1)).leviCongruenceOpenSubgroup F
local notation "E" => kpSectionCellExponents σ D H c hσ hn (kpCellLevel_le_base σ D hD) hnp hϖ

/-- Multiplicity of a normalized tuple for the power section on the regular cell. -/
def kpSectionCellCount :
    letI := D.topology
    ∀ (A : Langlands.SmoothRep.{0,0,0} ℂ σ.Extension), A.IsAdmissible → (Fin (r+1) → ℂˣ) → ℕ := by
  let _ := D.topology
  intro A hA z
  exact (E A.representation hA).count z

set_option maxHeartbeats 1200000 in
/-- Normalized exponents are additive on exact sequences with the given kernel action. -/
theorem kpSectionCellExponents_add [Fintype (rootsOfUnity n F)] (ε : rootsOfUnity n F →* ℂˣ) :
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
  rw [mul_add, ← kpSectionCell_expansion σ D H c hσ hn (kpCellLevel_le_base σ D hD) hnp hϖ ε _ hε w μ hM,
    ← kpSectionCell_expansion σ D H c hσ hn (kpCellLevel_le_base σ D hD) hnp hϖ ε _ h₁ w μ hA,
    ← kpSectionCell_expansion σ D H c hσ hn (kpCellLevel_le_base σ D hD) hnp hϖ ε _ h₂ w μ hC,
    Character.distribution_eq_add_of_isShortExact μ A M C hA hM hC f g hex]
  rfl

local notation "U" => kpLiftOpenSubgroup σ D
local notation "J" => kpLiftedUpperIwahori σ D
local notation "m" => kpSectionCellCount hD H c hσ hnp hϖ

private theorem section_exact :
    letI := D.topology
    ∀ (A : Langlands.SmoothRep.{0,0,0} ℂ σ.Extension) (S : Subrepresentation A.representation),
      IsShortExact (hom (A.subtype S)) (hom (A.mkQ S)) := by
  let _ := D.topology
  intro A S
  refine ⟨A.subtype_injective S, A.mkQ_surjective S, ?_⟩
  change LinearMap.range S.toSubmodule.subtype = LinearMap.ker S.toSubmodule.mkQ
  rw [Submodule.range_subtype, Submodule.ker_mkQ]

theorem kpSectionCellCount_add [Fintype (rootsOfUnity n F)]
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
    letI := D.topology
    ∀ (A : Langlands.SmoothRep.{0,0,0} ℂ σ.Extension) (hA : A.IsAdmissible)
      (S : Subrepresentation A.representation) (hS : (A.subrepresentation S).IsAdmissible)
      (hQ : (A.quotient S).IsAdmissible), genuineSmoothProperty (inl σ) ε A →
      ∀ z, m A hA z = m (A.subrepresentation S) hS z + m (A.quotient S) hQ z := by
  let _ := D.topology
  intro A hA S hS hQ hε z
  have he := kpSectionCellExponents_add hD H c hσ hnp hϖ ε.val _ A _ hS hA hQ
    _ _ (section_exact (D := D) A S) hε
  simp only [kpSectionCellCount, he, Multiset.count_add]

include hD in
private theorem section_cofinal :
    letI := D.topology
    ∀ K : OpenSubgroup σ.Extension, ∃ V : OpenSubgroup σ.Extension, IsCompact (V : Set σ.Extension) ∧ V ≤ K := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  intro K
  exact ⟨U ⊓ K, (isCompact_kpLiftOpenSubgroup hD).inter_right K.isClosed, inf_le_right⟩

open ValuativeRel
variable [NeZero n] [Fintype (rootsOfUnity n F)] (hζ : (primitiveRoots n F).Nonempty)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
  (hu : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "N" => kpSectionCellCount hD H c hσ hnp hu.1

include hζ hH hn1 in
/-- The vanishing criterion also holds before passage to irreducible factors. -/
theorem kpSectionCellCount_vanish (z : Fin (r+1) → ℂˣ) (ho : Antitone fun i => ‖(z i : ℂ)‖) :
    letI := D.topology
    ∀ (A : Langlands.SmoothRep.{0,0,0} ℂ σ.Extension) (hA : A.IsAdmissible),
      genuineSmoothProperty (inl σ) ε A → kpLevelDimension U A = 0 → N A hA z = 0 := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ := D.t2Space
  let _ := D.locallyCompactSpace
  let _ := D.totallyDisconnectedSpace
  intro A hA
  let hc := section_cofinal hD
  refine kpFixedLevelInduction J (isCompact_kpLiftedUpperIwahori hD) hc A
    (fun W => ∀ (hW : W.IsAdmissible), genuineSmoothProperty (inl σ) ε W →
      kpLevelDimension U W = 0 → N W hW z = 0) ?_ ?_ ?_ hA hA
  · intro W hW hJ _ _ _
    have h := card_kpSectionCellExponents_le hD hnp H c hσ hu.1 W hW
    have h0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (h.trans hJ.le))
    simp only [kpSectionCellCount, h0, Multiset.count_zero]
  · intro W hW hi _ hg hK
    apply Multiset.count_eq_zero.mpr
    intro hz
    have hs := kpSpherical_of_antitone_sectionExponent hD hnp H c hσ hζ hH hn1 hu
      (ε := ε) ⟨W, hg⟩ z ho hW hi hz
    let := hW.2 U
    let : Nontrivial (fixedVectors W.representation (U).toSubgroup) := Submodule.nontrivial_iff_ne_bot.mpr hs
    exact (Module.finrank_pos (R := ℂ) (M := fixedVectors W.representation (U).toSubgroup)).ne' hK
  · intro W hW S hs hq _ hg hK
    obtain ⟨hS, hQ⟩ := kpLevel_admissible hc W hW S
    have gs := GenuineSmoothRep.property_of_injective (inl σ) ε (W.subtype S) (W.subtype_injective S) hg
    have gq := GenuineSmoothRep.property_of_surjective (inl σ) ε (W.mkQ S) (W.mkQ_surjective S) hg
    rw [kpLevelDimension_add U (isCompact_kpLiftOpenSubgroup hD) W hW S] at hK
    rw [kpSectionCellCount_add hD H c hσ hnp hu.1 ε W hW S hS hQ hg z,
      hs hS gs (by omega), hq hQ gq (by omega), add_zero]

omit [NeZero n] [Fintype (rootsOfUnity n F)] in
open _root_.CategoryTheory in
private theorem section_exact_iso :
    letI := D.topology
    ∀ (W A : Langlands.SmoothRep.{0,0,0} ℂ σ.Extension) (T : Subrepresentation W.representation)
      (e : A ≅ W.quotient T), IsShortExact (hom (W.subtype T)) ((hom e.inv).comp (hom (W.mkQ T))) := by
  let _ := D.topology
  intro W A T e
  refine ⟨W.subtype_injective T, (hom_hom_surjective e.symm).comp (W.mkQ_surjective T), ?_⟩
  rw [(section_exact (D := D) W T).2.2]
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  change _ ↔ hom e.inv (hom (W.mkQ T) x) = 0
  exact (map_eq_zero_iff _ (hom_hom_injective e.symm)).symm

include hζ hH hn1 in
/-- A spherical subquotient exhausts the multiplicities of the ordered tuples
whenever the ambient fixed space has dimension one. -/
theorem kpSectionCellCount_subquotient (z : Fin (r+1) → ℂˣ) (ho : Antitone fun i => ‖(z i : ℂ)‖) :
    letI := D.topology
    ∀ (M A : Langlands.SmoothRep.{0,0,0} ℂ σ.Extension) (hM : M.IsAdmissible) (hA : A.IsAdmissible),
      genuineSmoothProperty (inl σ) ε M → kpLevelDimension U M = 1 →
      A.IsSubquotient M → fixedVectors A.representation D.lift.range ≠ ⊥ → N A hA z = N M hM z := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  intro M A hM hA hg hdim hsub hfix
  obtain ⟨S, T, ⟨e⟩⟩ := hsub
  let W := M.subrepresentation S
  let Q := W.quotient T
  obtain ⟨hW, hC⟩ := kpLevel_admissible (section_cofinal hD) M hM S
  obtain ⟨hT, hQ⟩ := kpLevel_admissible (section_cofinal hD) W hW T
  have gw := GenuineSmoothRep.property_of_injective (inl σ) ε (M.subtype S) (M.subtype_injective S) hg
  have gc := GenuineSmoothRep.property_of_surjective (inl σ) ε (M.mkQ S) (M.mkQ_surjective S) hg
  have gt := GenuineSmoothRep.property_of_injective (inl σ) ε (W.subtype T) (W.subtype_injective T) gw
  have hp : 0 < kpLevelDimension U Q := by
    let := hQ.2 U
    let : Nontrivial (fixedVectors Q.representation (U).toSubgroup) :=
      Submodule.nontrivial_iff_ne_bot.mpr ((fixedVectors_ne_bot_iff_of_equiv (SmoothRep.equivOfIso e) _).mp hfix)
    exact Module.finrank_pos
  have h₁ := kpLevelDimension_add U (isCompact_kpLiftOpenSubgroup hD) M hM S
  have h₂ := kpLevelDimension_add U (isCompact_kpLiftOpenSubgroup hD) W hW T
  change kpLevelDimension U M = kpLevelDimension U W + kpLevelDimension U (M.quotient S) at h₁
  change kpLevelDimension U W = kpLevelDimension U (W.subrepresentation T) + kpLevelDimension U Q at h₂
  have hzC := kpSectionCellCount_vanish hD H c hσ hnp hζ hH hn1 hu ε z ho _ hC gc (by omega)
  have hzT := kpSectionCellCount_vanish hD H c hσ hnp hζ hH hn1 hu ε z ho _ hT gt (by omega)
  have hadd := kpSectionCellExponents_add hD H c hσ hnp hu.1 ε.val _ W A hT hW hA _ _
    (section_exact_iso (D := D) W A T e) gw
  rw [kpSectionCellCount_add hD H c hσ hnp hu.1 ε M hM S hW hC hg z, hzC, add_zero]
  change N A hA z = N W hW z
  unfold kpSectionCellCount at hzT ⊢
  rw [hadd, Multiset.count_add, hzT, zero_add]

include hζ hH hn1 in
/-- Ordered multiplicity in a spherical subquotient of a canonical tame
principal series equals its full Weyl multiplicity. -/
theorem kpSectionCellCount_spherical (P : KPPrincipalSeriesCharacter σ D ε)
    (hP : P.IsCanonicalTame σ D c) (z : Fin (r+1) → ℂˣ) (ho : Antitone fun i => ‖(z i : ℂ)‖) :
    letI := D.topology
    ∀ (A : Langlands.SmoothRep.{0,0,0} ℂ σ.Extension) (hA : A.IsAdmissible),
      A.IsSubquotient (P.principalSeries hn).obj → fixedVectors A.representation D.lift.range ≠ ⊥ →
      N A hA z = (weylTupleMultiset (P.sectionTuple H c hσ ϖ)).count z := by
  let _ := D.topology
  intro A hA hsub hfix
  have hs := hilbertNormResiduePairing_skew hζ hH
  have hdim : kpLevelDimension U (P.principalSeries hn).obj = 1 :=
    Module.rank_eq_one_iff_finrank_eq_one.mp
      (KPPrincipalSeriesCharacter.rank_fixedVectors_principalSeries_eq_one σ D hn H c
        (fun a => Subtype.ext a.property) hσ hs (Nat.succ_pos r) hD P P hP rfl)
  refine (kpSectionCellCount_subquotient hD H c hσ hnp hζ hH hn1 hu ε z ho _ A
    (P.isAdmissible_principalSeries hn) hA (P.principalSeries hn).property hdim hsub hfix).trans ?_
  exact congrArg (Multiset.count z) (P.sectionExponents_eq_weyl hD H c hσ hnp hu.1 hs hP)

end Langlands.KazhdanPatterson
