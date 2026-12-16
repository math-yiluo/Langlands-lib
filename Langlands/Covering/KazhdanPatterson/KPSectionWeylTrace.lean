import Langlands.Covering.KazhdanPatterson.KPSectionDetection
import Langlands.Covering.KazhdanPatterson.KPPrincipalBorelJacquetProof
import Langlands.Covering.KazhdanPatterson.KPSphericalIntertwinerProof
import Langlands.Covering.KazhdanPatterson.KPWeylStabilizer
import Langlands.Representation.Filtration.FixedCentralTrace

/-! # Weyl multiplicities for section exponents of a tame principal series -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands
open BaseChange Jacquet CharZeroLocalField ValuativeRel ClosedSemidirect Multiplicative
open private section_scale_eq from Langlands.Covering.KazhdanPatterson.KPSectionCellInducing
open NormalizedTwoCocycle.Extension (projection sectionMap projection_sectionMap)
attribute [local instance] trivialCoefficientAction LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace LocalFieldTopology.generalLinear_nonarchimedean

section Normalization
variable {G : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
  (T : Triple G) (A : Langlands.SmoothRep.{0,0,0} ℂ G) (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
local notation "J" => (trivialRadicalCharacter T).normalizedLocalizationFunctor.obj A
local notation "ρ" => Jacquet.action A.representation T.U T.M T.normalizes
local notation "L" => K.toSubgroup.comap T.M.subtype
local notation "e" => (Jacquet.Localization.trivialEquiv A.representation T.U T.M T.normalizes).symm

private theorem normalized_apply (m : T.M) (x : Jacquet.Coinvariants A.representation T.U) :
    (J).representation m (e x) = (T.inverseHalfModulus m : ℂ) • e (ρ m x) :=
  congrArg ((T.inverseHalfModulus m : ℂ) • ·) (LinearMap.congr_fun ((e).isIntertwining' m) x).symm

/-- The inverse half modulus twist does not change compact open invariants
in the comparison of ordinary coinvariants with normalized localization. -/
def sectionNormalizedFixedEquiv (hK : IsCompact (K : Set G)) :
    fixedVectors ρ L ≃ₗ[ℂ] fixedVectors (J).representation L := by
  have h (k : L) (x : Jacquet.Coinvariants A.representation T.U) :
      (J).representation k.val (e x) = e (ρ k.val x) := by
    have hδ := halfModulus_eq_one_of_mem_compactOpen (T := T) (m := k.val) K hK k.property
    rw [normalized_apply, T.inverseHalfModulus_eq_inv, MonoidHom.inv_apply, hδ, inv_one,
      Units.val_one, one_smul]
  refine (e).toLinearEquiv.ofSubmodules _ _ ?_
  ext y
  obtain ⟨x, rfl⟩ := (e).surjective y
  rw [Submodule.mem_map_equiv]
  change (e).toLinearEquiv.symm ((e).toLinearEquiv x) ∈ fixedVectors ρ L ↔ _
  rw [LinearEquiv.symm_apply_apply]
  exact ⟨fun hx k => (h k x).trans (congrArg (e) (hx k)),
    fun hx k => (e).injective ((h k x).symm.trans (hx k))⟩

include hK in
private theorem normalized_trace (z : Subgroup.center T.M) :
    LinearMap.trace ℂ _ ((T.inverseHalfModulus z.val : ℂ) • fixedCentralEnd ρ L z) =
    LinearMap.trace ℂ _ (fixedCentralEnd (J).representation L z) := by
  let E := sectionNormalizedFixedEquiv T A K hK
  have he : fixedCentralEnd (J).representation L z = E.conj
      ((T.inverseHalfModulus z.val : ℂ) • fixedCentralEnd ρ L z) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := E.surjective y
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    apply Subtype.ext
    change (J).representation z.val (e x.val) = e ((T.inverseHalfModulus z.val : ℂ) • ρ z.val x.val)
    rw [normalized_apply, map_smul]
  rw [he, LinearMap.trace_conj']

include hK in
private theorem normalized_lattice_trace {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {m n : ℕ} (t : (Fin (m+1) → Fˣ) →* Subgroup.center T.M)
    (ht : ∀ a, (((kpDiagonalHalfModulus F (a ^ n))⁻¹ : ℝ) : ℂ) = (T.inverseHalfModulus (t a).val : ℂ))
    (ϖ : Fˣ) (w : StrictWeight (m+1))
    (hf : FiniteDimensional ℂ (fixedVectors ρ L)) :
    kpCellCharacterSum (kpLatticeExponents (kpCellLattice A.representation T.normalizes K.toSubgroup t n ϖ)) w =
    LinearMap.trace ℂ _ (fixedCentralEnd (J).representation L (t (uniformizerDiagonal ϖ w.val))) := by
  let a := uniformizerDiagonal ϖ w.val
  refine (trace_eq_kpLatticeExponents (kpCellLattice A.representation T.normalizes K.toSubgroup t n ϖ)
    (ofAdd w.val)).symm.trans ?_
  change LinearMap.trace ℂ _ ((((kpDiagonalHalfModulus F (a ^ n))⁻¹ : ℝ) : ℂ) •
    fixedCentralEnd ρ L (t a)) = _
  rw [ht]
  exact normalized_trace T A K hK (t a)

end Normalization

open _root_.CategoryTheory in
private theorem filtered_trace {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : Langlands.SmoothRep.{0,0,0} ℂ G) (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (hf : FiniteDimensional ℂ (fixedVectors A.representation U.toSubgroup))
    {m : ℕ} {ι : Type} [Fintype ι] (e : Fin m ≃ ι) (C : ObjectRepFiltration (Rep.of A.representation) m)
    (τ : ι → Langlands.SmoothRep.{0,0,0} ℂ G)
    (hC : ∀ i, Nonempty (C.gradedRepresentation i ≅ Rep.of (τ (e i)).representation))
    (z : Subgroup.center G) :
    LinearMap.trace ℂ _ (fixedCentralEnd A.representation U.toSubgroup z) =
      ∑ i : ι, LinearMap.trace ℂ _ (fixedCentralEnd (τ i).representation U.toSubgroup z) := by
  have : FiniteDimensional ℂ (fixedVectors (Rep.of A.representation).ρ U.toSubgroup) := hf
  refine (ObjectRepFiltration.trace_fixedCentralEnd U hU C A.isSmooth z).trans ?_
  refine Fintype.sum_equiv e _ _ ?_
  intro i
  obtain ⟨b⟩ := hC i
  exact trace_fixedCentralEnd_equiv (Representation.equivOfIso b) _ z

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  (hD : IsKPNormalizedIntegralSplitData σ D hn)
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hσ : ∀ t u : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (hnp : n.Coprime (residueChar F)) {ϖ : Fˣ} (hϖ : valuation F (ϖ : F) < 1)
local notation "B" => singletons (m+1)
local notation "I" => (B).leviCongruenceOpenSubgroup F
local notation "K" => D.liftOpenSubgroup I
local notation "M" => leviPreimage B σ
local notation "T" => kpParabolicTriple σ D hn B
local notation "S" => kpTorusPowerSection σ H c n (fun a => Subtype.ext a.property) hσ
local notation "L" => kpCoveredCellLevel σ D
local notation "E" => kpSectionCellExponents σ D H c hσ hn (kpCellLevel_le_base σ D hD) hnp hϖ
local notation "W" => Equiv.Perm (Fin (m+1))

set_option maxHeartbeats 1600000

include hD hnp hϖ in
private theorem finite_section_fixed (X : KPGenuineSmoothRep.{0,0} σ D.topology ε) :
    letI := D.topology
    ∀ (_ : X.obj.IsAdmissible), FiniteDimensional ℂ (fixedVectors
      (Jacquet.action X.obj.representation (T).U (T).M (T).normalizes)
      ((K).toSubgroup.comap (T).M.subtype)) := by
  let _ := D.topology
  intro hX
  have := hX.2 (kpLiftedUpperIwahori σ D)
  exact Module.Finite.of_surjective _ (kpSectionIwahoriJacquet_surjective hD hnp hϖ X.obj hX)

include hD hnp hϖ in
private theorem finite_normalized_fixed (X : KPGenuineSmoothRep.{0,0} σ D.topology ε) :
    letI := D.topology
    ∀ (_ : X.obj.IsAdmissible), FiniteDimensional ℂ (fixedVectors
      ((kpNormalizedJacquet σ D hn ε B).obj X).obj.representation L) := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ := D.locallyCompactSpace
  let _ := D.nonarchimedeanGroup
  intro hX
  have hK := D.isCompact_liftSubgroup I ((B).isCompact_leviCongruenceOpenSubgroup F)
  have := finite_section_fixed hD hnp hϖ X hX
  let f := sectionNormalizedFixedEquiv T X.obj K hK
  exact Module.Finite.of_surjective f.toLinearMap f.surjective

/-- The exponent sum on a strict weight is the trace of the corresponding
power section on integral invariants of the normalized Borel Jacquet module. -/
theorem kpSectionCellCharacterSum_trace (X : KPGenuineSmoothRep.{0,0} σ D.topology ε) :
    letI := D.topology
    let Y := ((kpNormalizedJacquet σ D hn ε B).obj X).obj
    ∀ (hX : X.obj.IsAdmissible) (w : StrictWeight (m+1)),
      kpCellCharacterSum (E X.obj.representation hX) w = LinearMap.trace ℂ _
        (fixedCentralEnd Y.representation L (S (uniformizerDiagonal ϖ w.val))) := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ := D.t2Space
  let _ := D.locallyCompactSpace
  let _ := D.totallyDisconnectedSpace
  let _ := D.nonarchimedeanGroup
  intro Y hX w
  have hK := D.isCompact_liftSubgroup I ((B).isCompact_leviCongruenceOpenSubgroup F)
  exact normalized_lattice_trace T X.obj K hK S (n := n) (section_scale_eq σ D hn H c hσ)
    ϖ w (finite_section_fixed hD hnp hϖ X hX)

namespace KPPrincipalSeriesCharacter
variable (P : KPPrincipalSeriesCharacter σ D ε)

/-- The coordinate convention for the Weyl twist uses the inverse permutation. -/
theorem sectionTuple_weylTwist {w : W} {g : σ.Extension} (hg : projection σ g = permutation (m+1) F w)
    (ϖ : Fˣ) :
    (P.weylTwist hg).sectionTuple H c hσ ϖ = P.sectionTuple H c hσ ϖ ∘ w.symm := by
  funext i
  change (P.weylTwist hg).centralCharacter (S (uniformizerDiagonal ϖ (Pi.single i 1))) =
    P.centralCharacter (S (uniformizerDiagonal ϖ (Pi.single (w.symm i) 1)))
  rw [centralCharacter_weylTwist, kpWeylTwist_apply, centerCongr_torusPermutationConj_kpTorusPowerSection]
  congr 2
  funext j
  by_cases hj : j = w.symm i
  · subst j
    simp [uniformizerDiagonal]
  · have hji : w j ≠ i := fun h => hj (w.eq_symm_apply.mpr h)
    simp [uniformizerDiagonal, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hji]

variable (hskew : ∀ a b, H b a = (H a b)⁻¹) (hP : P.IsCanonicalTame σ D c)

include hD hP hskew in
private theorem section_trace_line (ϖ : Fˣ) (w : StrictWeight (m+1)) :
    letI := D.topology
    LinearMap.trace ℂ _ (fixedCentralEnd P.torusRepresentation.obj.representation L
      (S (uniformizerDiagonal ϖ w.val))) = tupleWeightCharacter (P.sectionTuple H c hσ ϖ) (ofAdd w.val) := by
  let _ := D.topology
  have hA : ∀ a : rootsOfUnity n F, a ^ n = 1 := fun a => Subtype.ext a.property
  have hdim := (LinearEquiv.ofBijective _ (P.torusFixedEval_bijective σ D hn H c hA hσ hskew hD hP)).finrank_eq
  rw [Module.finrank_self] at hdim
  have := P.finite_torusRepresentation hn
  rw [kpCoveredCellLevel_eq σ D hn hD,
    trace_fixedCentralEnd_scalar _ _ _ _ (P.torusRepresentation_apply_center _), hdim,
    Nat.cast_one, mul_one]
  exact congrArg (fun x : ℂˣ => (x : ℂ)) (P.sectionTuple_lattice H c hσ ϖ hA (ofAdd w.val))

set_option maxHeartbeats 3600000 in
include hskew hP in
/-- The full multiset, with each permutation counted even for repeated parameters. -/
theorem sectionExponents_eq_weyl :
    letI := D.topology
    E (P.principalSeries hn).obj.representation (P.isAdmissible_principalSeries hn) =
      weylTupleMultiset (P.sectionTuple H c hσ ϖ) := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ := D.t2Space
  let _ := D.locallyCompactSpace
  let _ := D.totallyDisconnectedSpace
  let _ := D.nonarchimedeanGroup
  let X := P.principalSeries hn
  let Y := ((kpNormalizedJacquet σ D hn ε B).obj X).obj
  let U : OpenSubgroup M := ⟨L, (D.isOpen_liftSubgroup I).preimage continuous_subtype_val⟩
  have hK := D.isCompact_liftSubgroup I ((B).isCompact_leviCongruenceOpenSubgroup F)
  have hU : IsCompact (U : Set M) := (T).closed_M.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have hX := P.isAdmissible_principalSeries hn
  have hf := finite_normalized_fixed hD hnp hϖ X hX
  let g (v : W) := sectionMap σ (permutation (m+1) F v)
  have hg (v : W) : projection σ (g v) = permutation (m+1) F v := projection_sectionMap σ _
  obtain ⟨d, e, C, _, hC⟩ := (kpPrincipalBorelJacquet F (m+1) n σ D hn ε P g hg).1
  apply kpCellCharacterSum_injective
  funext w
  let z := S (uniformizerDiagonal ϖ w.val)
  refine (kpSectionCellCharacterSum_trace hD H c hσ hnp hϖ X hX w).trans ?_
  refine (filtered_trace Y U hU hf e C (fun v => (P.weylTwist (hg v)).torusRepresentation.obj)
    hC z).trans ?_
  unfold kpCellCharacterSum weylTupleMultiset
  rw [Multiset.map_map]
  change _ = ∑ v : W, tupleWeightCharacter (P.sectionTuple H c hσ ϖ ∘ v) (ofAdd w.val)
  refine Fintype.sum_equiv (Equiv.inv W) _ _ ?_
  intro i
  let Q := P.weylTwist (hg i)
  have hQ : Q.IsCanonicalTame σ D c := hP.weylTwist (hg i) (permutationSection_mem_range hD i)
  refine (Q.section_trace_line hD H c hσ hskew hQ ϖ w).trans ?_
  dsimp only [Q]
  rw [P.sectionTuple_weylTwist]
  rfl

end KPPrincipalSeriesCharacter
end Langlands.KazhdanPatterson
