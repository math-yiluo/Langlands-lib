import Langlands.Covering.KazhdanPatterson.KPCoveredCellInducing
import Langlands.Covering.KazhdanPatterson.KPIntegralIwasawa
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesIrreducibilityProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalLocalComponentProof

/-! # Sphericity from a covered exponent away from reducibility ratios -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands BaseChange CharZeroLocalField
open NormalizedTwoCocycle.Extension (projection sectionMap)
open private inverseSymbol_mul_swap from Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesIrreducibilityStatement
attribute [local instance] trivialCoefficientAction LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
local notation "B" => singletons (r+1)
set_option quotPrecheck false in
local notation "I" => (B).leviCongruenceOpenSubgroup F

/-- The torus sees the same level in the regular cell and in the full integral lift. -/
theorem kpCoveredCellLevel_eq (hD : IsKPNormalizedIntegralSplitData σ D hn) :
    kpCoveredCellLevel σ D = kpTorusIntegralSubgroup σ D := by
  ext x
  change x.val ∈ D.liftSubgroup I ↔ x.val ∈ D.lift.range
  rw [D.mem_liftSubgroup_iff]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  have hx : projection σ x.val ∈ D.base.toSubgroup := by
    obtain ⟨k, hk⟩ := h
    rw [← hk, D.projects]
    exact k.property
  rw [hD.1, ← diagonalUnits_kpTorusCoordinates σ x, diagonalUnits_mem_integralSubgroup_iff] at hx
  rw [← diagonalUnits_kpTorusCoordinates σ x]
  exact kpRegularCell_diagonal_unit _ fun i => (mem_unitGroup_iff_valuation _).mp (hx i)

/-- If the containing principal series is irreducible, the fixed torus vector
lifts to a spherical vector of the embedded representation. -/
theorem kpSpherical_of_cellEmbedding (hD : IsKPNormalizedIntegralSplitData σ D hn)
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} (P : KPPrincipalSeriesCharacter σ D ε)
    (hk : letI := D.topology; fixedVectors P.torusRepresentation.obj.representation (kpCoveredCellLevel σ D) ≠ ⊥) :
    letI := D.topology
    ∀ X : Langlands.SmoothRep.{0,0,0} ℂ σ.Extension, X.IsIrreducible →
      X.IsSubrepresentation (P.principalSeries hn).obj → (P.principalSeries hn).obj.IsIrreducible →
      fixedVectors X.representation D.lift.range ≠ ⊥ := by
  let _ := D.topology
  rintro X hi ⟨f, hf⟩ hP
  have : X.representation.IsIrreducible := hi
  have : (P.principalSeries hn).obj.representation.IsIrreducible := hP
  have : Nontrivial X := CuspidalSupport.nontrivial_of_isIrreducible X.representation
  let j := SmoothRep.hom f
  have hj : j ≠ 0 := by
    intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    exact hx (hf (show j x = j 0 by rw [h]; rfl))
  have hs := (Representation.IsIrreducible.surjective_or_eq_zero j).resolve_right hj
  rw [kpCoveredCellLevel_eq σ D hn hD] at hk
  let e := kpPrincipalSeriesFixedVectorsEquiv σ D hn ε hD (Nat.succ_pos r) P
  have : Nontrivial (fixedVectors P.torusRepresentation.obj.representation (kpTorusIntegralSubgroup σ D)) :=
    Submodule.nontrivial_iff_ne_bot.mpr hk
  obtain ⟨v, hv⟩ := exists_ne (0 : fixedVectors P.torusRepresentation.obj.representation
    (kpTorusIntegralSubgroup σ D))
  let w := e.symm v
  obtain ⟨x, hx⟩ := hs w.val
  refine (Submodule.ne_bot_iff _).mpr ⟨x, fun k => hf ?_, fun h => hv ?_⟩
  · change j (X.representation k.val x) = j x
    rw [j.isIntertwining, hx]
    exact w.property k
  · apply e.symm.injective
    rw [map_zero]
    exact Subtype.ext (hx.symm.trans (by rw [h, map_zero]; rfl))

variable (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t u : Fin (r+1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The correction in the power of the diagonal section disappears in odd degree. -/
theorem kpCoveredCellDiagonal_eq_powerSection (ho : Odd n) (t : Fin (r+1) → Fˣ) :
    kpCoveredCellDiagonal σ t = kpTorusPowerSection σ H c n hA hσ t := by
  apply Subtype.ext
  apply Subtype.ext
  change sectionMap σ (diagonalUnits t) ^ n = sectionMap σ (diagonalUnits (t ^ n))
  obtain ⟨m, hm⟩ := ho
  have hc : n.choose 2 = n * m := by
    rw [Nat.choose_two_right, show n - 1 = 2 * m by omega,
      show n * (2 * m) = 2 * (n * m) by ring, Nat.mul_div_cancel_left _ two_pos]
  rw [sectionMap_diagonalUnits_pow σ H c hσ, hc, pow_mul, hA, one_pow, map_one, one_mul]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpRootPowerCharacter_cell (ho : Odd n) (ϖ : Fˣ)
    (ω : Subgroup.center (leviPreimage B σ) →* ℂˣ) (i j : Fin (r+1)) :
    kpRootPowerCharacter σ H c n hA hσ ω i j ϖ =
      ω (kpCellCoordinate σ ϖ i) / ω (kpCellCoordinate σ ϖ j) := by
  have he (k : Fin (r+1)) : uniformizerDiagonal ϖ (Pi.single k (1 : ℤ)) = Pi.mulSingle k ϖ := by
    funext l
    change ϖ ^ ((Pi.single k (1 : ℤ) : Fin (r+1) → ℤ) l) = _
    by_cases h : l = k
    · subst l; simp
    · simp [Pi.single_eq_of_ne h, Pi.mulSingle_eq_of_ne h]
  unfold kpCellCoordinate
  rw [kpCoveredCellDiagonal_eq_powerSection σ H c hA hσ ho,
    kpCoveredCellDiagonal_eq_powerSection σ H c hA hσ ho, he, he, div_eq_mul_inv]
  change ω (kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle i ϖ * (Pi.mulSingle j ϖ)⁻¹)) = _
  rw [map_mul, map_inv, map_mul, map_inv]

/-- Coordinate ratios avoiding the two absolute value specializations at `ϖ`. -/
def KPCellRatioCondition (ϖ : Fˣ) (z : Fin (r+1) → ℂˣ) : Prop :=
  ∀ i j, i < j → z i / z j ≠ kpAbsoluteValueCharacter F ϖ ∧
    z i / z j ≠ (kpAbsoluteValueCharacter F ϖ)⁻¹

set_option maxHeartbeats 2500000 in
theorem kpSpherical_of_cellRatio [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (hc : (typeASteinbergProjection (r+1) F).ker ≤ Subgroup.center (TypeASteinbergGroup (r+1) F))
    (ψ : (typeASteinbergProjection (r+1) F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)
    (ho : Odd n) (hnp : n.Coprime (residueChar F)) {ϖ : Fˣ}
    (hϖ : ValuativeRel.valuation F (ϖ : F) < 1) {z : Fin (r+1) → ℂˣ}
    (hz : KPCellRatioCondition ϖ z) :
    let s := steinbergKPCocycle hc ψ n hn hA H c
    ∀ (L : LocalSplitData (projection s)), IsKPNormalizedIntegralSplitData s L hn →
    ∀ (hI : (I).toSubgroup ≤ L.base.toSubgroup) {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
      (X : KPGenuineSmoothRep.{0,0} s L.topology ε),
    letI := L.topology
    ∀ (hX : X.obj.IsAdmissible), X.obj.IsIrreducible →
    z ∈ kpCoveredCellExponents s L hn ho hI hnp hϖ X.obj.representation hX →
    fixedVectors X.obj.representation L.lift.range ≠ ⊥ := by
  intro s L hL hI ε X
  let _ := L.topology
  intro hX hi hm
  obtain ⟨P, hP, hk, he⟩ := exists_kpCoveredCellEmbedding s L hn ho hI hnp hϖ X z hX hi hm
  apply kpSpherical_of_cellEmbedding s L hn hL P hk X.obj hi hP
  apply kpPrincipalSeriesIrreducibility F (r+1) n hζ hn H hH c hc ψ hψ (Nat.succ_pos r) L ε
    P.subgroup P.maximal P.character P.continuous_character P.coefficient
  intro i j hij
  let hs := steinbergKPCocycle_diagonal hc ψ n hn hA H c (fun i => hψ (TypeARoot.simple i))
    (inverseSymbol_mul_swap hζ H hH)
  have hr := kpRootPowerCharacter_cell s H c hA hs ho ϖ P.centralCharacter i j
  rw [he, he] at hr
  exact ⟨fun h => (hz i j hij).1 (hr.symm.trans (DFunLike.congr_fun h ϖ)),
    fun h => (hz i j hij).2 (hr.symm.trans (DFunLike.congr_fun h ϖ))⟩

end Langlands.KazhdanPatterson
