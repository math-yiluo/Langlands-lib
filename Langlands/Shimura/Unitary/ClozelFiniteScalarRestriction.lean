import Langlands.Shimura.Unitary.ClozelRestrictionEquivariance
import Langlands.Shimura.Unitary.ClozelSimilitudeSummand
import Langlands.Shimura.Levels
import Langlands.Representation.Smooth.SmoothPart.BasicProof
import Langlands.Global.FiniteAdelicGroupCompactOpenBasisProof
import Langlands.Global.AdelicL2FiniteVectorAtLevel

/-! # Unitary restriction on finite-adelically smooth scalar-character vectors -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set Topology
open scoped CategoryTheory.MonObj InnerProductSpace

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Shimura.HarrisClozel (IsClosedIrreducible)

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower E F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))

set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

local notation "G" => D.rationalGroupScheme
local notation "U" => D.rationalUnitaryGroupScheme
local notation "S₀" => (Gm (Spec (CommRingCat.of ℚ))).toGrp
local notation "Gₐ" => AdelicGroupPoints ℚ G
local notation "Gf" => FiniteAdelicGroupPoints ℚ G
local notation "Uₐ" => AdelicGroupPoints ℚ U
local notation "Sₐ" => AdelicGroupPoints ℚ S₀
local notation "H" => Lp ℂ 2 (canonicalMeasure ℚ G)
local notation "H₀" => Lp ℂ 2 (canonicalMeasure ℚ U)
local notation "unitary" => AdelicGroupPoints.map ℚ U G D.rationalUnitaryInclusion
local notation "levelImage" K => Subgroup.map (ofFinite ℚ G).toMonoidHom K

variable (hG : IsConnectedReductive D.rationalGroupScheme)
  (ψ : AdelicGroupPoints ℚ (Gm (Spec (CommRingCat.of ℚ))).toGrp →ₜ* ℂˣ)

local notation "π" => canonicalL2RightAction ℚ G centralSplitTorusCharacter.{0} hG
local notation "πf" => (π).comp (ofFinite ℚ G).toMonoidHom

/-- The scalar-character component on which the finite adelic group acts smoothly. -/
abbrev ClozelFiniteScalarL2 :=
  D.ClozelScalarL2 hG ψ ⊓ Langlands.smoothVectors (πf)

private theorem mem_fixedScalarLevel_of_le {L L' : Subgroup Gf} (hle : L' ≤ L)
    {v : H} (hv : v ∈ D.ClozelFixedScalarL2 hG ψ L) :
    v ∈ D.ClozelFixedScalarL2 hG ψ L' := by
  obtain ⟨hfix, hχ⟩ := (D.mem_clozelFixedScalarL2 hG ψ L v).mp hv
  refine (D.mem_clozelFixedScalarL2 hG ψ L' v).mpr ⟨fun k => ?_, hχ⟩
  exact hfix ⟨k.val, Subgroup.map_mono hle k.property⟩

private theorem mem_finiteScalar_of_mem_fixedScalar (L : CompactOpenLevel Gf)
    {v : H} (hv : v ∈ D.ClozelFixedScalarL2 hG ψ L.subgroup) :
    v ∈ D.ClozelFiniteScalarL2 hG ψ := by
  obtain ⟨hfix, hχ⟩ := (D.mem_clozelFixedScalarL2 hG ψ L.subgroup v).mp hv
  refine ⟨hχ, L.openSubgroup, fun k => ?_⟩
  exact hfix ⟨ofFinite ℚ G k.val, k.val, k.property, rfl⟩

private theorem exists_compactLevel_of_finiteScalar (v : D.ClozelFiniteScalarL2 hG ψ) :
    ∃ L : CompactOpenLevel Gf, v.val ∈ D.ClozelFixedScalarL2 hG ψ L.subgroup := by
  obtain ⟨hχ, K, hK⟩ := v.property
  have hb := (finiteAdelicGroupCompactOpenBasis ℚ G).2
  obtain ⟨L, hLc, hLK⟩ := hb.mem_iff.mp K.mem_nhds_one
  refine ⟨⟨L, hLc⟩, (D.mem_clozelFixedScalarL2 hG ψ L.toSubgroup v.val).mpr ⟨?_, hχ⟩⟩
  rintro ⟨_, l, hl, rfl⟩
  exact hK ⟨l, hLK hl⟩

variable (hU : IsConnectedReductive D.rationalUnitaryGroupScheme) (hD : D.IsDivision)
  [CompactSpace (CanonicalQuotient ℚ D.rationalGroupScheme)]
  [CompactSpace (CanonicalQuotient ℚ D.rationalUnitaryGroupScheme)]
  {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ) [Module.Finite ℚ A]
  (hpos : 3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished)
  (hψ : ∀ s, ‖(ψ s : ℂ)‖ = 1)

private def compactLevelRestriction (L : CompactOpenLevel Gf) :
    D.ClozelFixedScalarL2 hG ψ L.subgroup →L[ℂ] H₀ :=
  (D.exists_clozelFixedScalarRestriction hG ψ L.subgroup hU hD C hpos
    L.openSubgroup.isOpen L.isCompact hψ).choose

private theorem compactLevelRestriction_on_continuous (L : CompactOpenLevel Gf) :
    ∀ f, D.compactLevelRestriction hG ψ hU hD C hpos hψ L
      (D.clozelFixedScalarToL2 hG ψ L.subgroup f) =
        D.clozelFixedScalarContinuousRestriction ψ L.subgroup hU hD f :=
  (D.exists_clozelFixedScalarRestriction hG ψ L.subgroup hU hD C hpos
    L.openSubgroup.isOpen L.isCompact hψ).choose_spec

private def finiteScalarRestrictionFun (v : D.ClozelFiniteScalarL2 hG ψ) : H₀ :=
  let h := D.exists_compactLevel_of_finiteScalar hG ψ v
  D.compactLevelRestriction hG ψ hU hD C hpos hψ h.choose ⟨v.val, h.choose_spec⟩

private theorem commonLevel_le (K L : CompactOpenLevel Gf) :
    (K.heckeLevel L 1).subgroup ≤ K.subgroup ∧
      (K.heckeLevel L 1).subgroup ≤ L.subgroup := by
  constructor
  · intro k hk
    exact hk.1
  · intro k hk
    have h2 : (1 : Gf)⁻¹ * k * ((1 : Gf)⁻¹)⁻¹ ∈ L.subgroup := hk.2
    simpa using h2

include hψ in
private theorem finiteScalarRestrictionFun_atLevel
    (v : D.ClozelFiniteScalarL2 hG ψ) (L : CompactOpenLevel Gf)
    (w : D.ClozelFixedScalarL2 hG ψ L.subgroup) (hv : w.val = v.val) :
    D.finiteScalarRestrictionFun hG ψ hU hD C hpos hψ v =
      D.compactLevelRestriction hG ψ hU hD C hpos hψ L w := by
  let h := D.exists_compactLevel_of_finiteScalar hG ψ v
  let K := h.choose
  let M := K.heckeLevel L 1
  obtain ⟨hMK, hML⟩ := D.commonLevel_le K L
  let vK : D.ClozelFixedScalarL2 hG ψ K.subgroup := ⟨v.val, h.choose_spec⟩
  let vM : D.ClozelFixedScalarL2 hG ψ M.subgroup :=
    ⟨v.val, D.mem_fixedScalarLevel_of_le hG ψ hMK vK.property⟩
  let R := D.compactLevelRestriction hG ψ hU hD C hpos hψ
  let hR := D.compactLevelRestriction_on_continuous hG ψ hU hD C hpos hψ
  change R K vK = R L w
  have hK := D.clozelFixedScalarRestriction_agree hG ψ K.subgroup M.subgroup hU hD
    K.isCompact hMK (R K) (R M) (hR K) (hR M) vK vM rfl
  have hL := D.clozelFixedScalarRestriction_agree hG ψ L.subgroup M.subgroup hU hD
    L.isCompact hML (R L) (R M) (hR L) (hR M) w vM hv.symm
  exact hK.symm.trans hL

/-- Bounded restriction at compact open levels gives a linear map on the
finite-adelically smooth scalar-character submodule. -/
def clozelFiniteScalarRestriction : D.ClozelFiniteScalarL2 hG ψ →ₗ[ℂ] H₀ where
  toFun := D.finiteScalarRestrictionFun hG ψ hU hD C hpos hψ
  map_add' v w := by
    obtain ⟨K, hv⟩ := D.exists_compactLevel_of_finiteScalar hG ψ v
    obtain ⟨L, hw⟩ := D.exists_compactLevel_of_finiteScalar hG ψ w
    let M := K.heckeLevel L 1
    obtain ⟨hMK, hML⟩ := D.commonLevel_le K L
    let vM : D.ClozelFixedScalarL2 hG ψ M.subgroup :=
      ⟨v.val, D.mem_fixedScalarLevel_of_le hG ψ hMK hv⟩
    let wM : D.ClozelFixedScalarL2 hG ψ M.subgroup :=
      ⟨w.val, D.mem_fixedScalarLevel_of_le hG ψ hML hw⟩
    let ht := D.finiteScalarRestrictionFun_atLevel hG ψ hU hD C hpos hψ
    rw [ht (v + w) M (vM + wM) rfl, ht v M vM rfl, ht w M wM rfl, map_add]
  map_smul' c v := by
    obtain ⟨K, hv⟩ := D.exists_compactLevel_of_finiteScalar hG ψ v
    let vK : D.ClozelFixedScalarL2 hG ψ K.subgroup := ⟨v.val, hv⟩
    let ht := D.finiteScalarRestrictionFun_atLevel hG ψ hU hD C hpos hψ
    rw [ht (c • v) K (c • vK) rfl, ht v K vK rfl, map_smul]
    rfl

/-- Restriction on the smooth submodule agrees with every bounded restriction
that agrees with pointwise restriction on continuous vectors. -/
theorem clozelFiniteScalarRestriction_eq_at_level (L : CompactOpenLevel Gf)
    (res : D.ClozelFixedScalarL2 hG ψ L.subgroup →L[ℂ] H₀)
    (hr : ∀ f, res (D.clozelFixedScalarToL2 hG ψ L.subgroup f) =
      D.clozelFixedScalarContinuousRestriction ψ L.subgroup hU hD f)
    (w : D.ClozelFixedScalarL2 hG ψ L.subgroup) :
    D.clozelFiniteScalarRestriction hG ψ hU hD C hpos hψ
      ⟨w.val, D.mem_finiteScalar_of_mem_fixedScalar hG ψ L w.property⟩ = res w := by
  let R := D.compactLevelRestriction hG ψ hU hD C hpos hψ L
  let hR := D.compactLevelRestriction_on_continuous hG ψ hU hD C hpos hψ L
  change D.finiteScalarRestrictionFun hG ψ hU hD C hpos hψ _ = _
  rw [D.finiteScalarRestrictionFun_atLevel hG ψ hU hD C hpos hψ _ L w rfl]
  exact D.clozelFixedScalarRestriction_agree hG ψ L.subgroup L.subgroup hU hD
    L.isCompact le_rfl res R hr hR w w rfl

private theorem conjugatedLevel_respects (u : Uₐ) (L : CompactOpenLevel Gf) :
    let d := AdelicGroupPoints.finite ℚ G (unitary u)
    let L' := L.heckeLevel L d
    ∀ k : levelImage (L'.subgroup),
      (unitary u)⁻¹ * (k : Gₐ) * unitary u ∈ levelImage (L.subgroup) := by
  dsimp only
  rintro ⟨_, k, hk, rfl⟩
  change (unitary u)⁻¹ * ofFinite ℚ G k * unitary u ∈ _
  rw [finite_conjugation]
  exact ⟨_, (CompactOpenLevel.heckeRight L L
    (AdelicGroupPoints.finite ℚ G (unitary u))).respects k hk, rfl⟩

theorem mem_clozelFiniteScalarL2_unitaryTranslate (u : Uₐ)
    (v : D.ClozelFiniteScalarL2 hG ψ) :
    π (unitary u) v.val ∈ D.ClozelFiniteScalarL2 hG ψ := by
  obtain ⟨L, hL⟩ := D.exists_compactLevel_of_finiteScalar hG ψ v
  let L' := L.heckeLevel L (AdelicGroupPoints.finite ℚ G (unitary u))
  let w := D.clozelFixedScalarRightTranslate hG ψ L.subgroup L'.subgroup
    (unitary u) (D.conjugatedLevel_respects u L) ⟨v.val, hL⟩
  exact D.mem_finiteScalar_of_mem_fixedScalar hG ψ L' w.property

/-- Restriction of finite-adelically smooth scalar-character vectors intertwines
the included full adelic unitary group. -/
theorem clozelFiniteScalarRestriction_unitaryTranslate (u : Uₐ)
    (v : D.ClozelFiniteScalarL2 hG ψ) :
    D.clozelFiniteScalarRestriction hG ψ hU hD C hpos hψ
      ⟨π (unitary u) v.val, D.mem_clozelFiniteScalarL2_unitaryTranslate hG ψ u v⟩ =
        canonicalL2RightAction ℚ U centralSplitTorusCharacter.{0} hU u
          (D.clozelFiniteScalarRestriction hG ψ hU hD C hpos hψ v) := by
  obtain ⟨L, hL⟩ := D.exists_compactLevel_of_finiteScalar hG ψ v
  let L' := L.heckeLevel L (AdelicGroupPoints.finite ℚ G (unitary u))
  let w : D.ClozelFixedScalarL2 hG ψ L.subgroup := ⟨v.val, hL⟩
  let w' := D.clozelFixedScalarRightTranslate hG ψ L.subgroup L'.subgroup
    (unitary u) (D.conjugatedLevel_respects u L) w
  let R := D.compactLevelRestriction hG ψ hU hD C hpos hψ
  let hR := D.compactLevelRestriction_on_continuous hG ψ hU hD C hpos hψ
  change D.finiteScalarRestrictionFun hG ψ hU hD C hpos hψ _ =
    canonicalL2BoundedRightAction hU u (D.finiteScalarRestrictionFun hG ψ hU hD C hpos hψ v)
  rw [D.finiteScalarRestrictionFun_atLevel hG ψ hU hD C hpos hψ _ L' w' rfl,
    D.finiteScalarRestrictionFun_atLevel hG ψ hU hD C hpos hψ v L w rfl]
  exact D.clozelFixedScalarRestriction_rightTranslate hG ψ L.subgroup L'.subgroup hU hD
    L.isCompact (R L) (R L') (hR L) (hR L') u (D.conjugatedLevel_respects u L) w

local notation "πU" => canonicalL2RightAction ℚ U centralSplitTorusCharacter.{0} hU

variable (T₀ : Subrepresentation (canonicalL2RightAction ℚ D.rationalUnitaryGroupScheme
  centralSplitTorusCharacter.{0} hU)) (hT₀ : IsClosedIrreducible T₀)

/-- Restriction followed by orthogonal projection to the chosen unitary summand. -/
def clozelProjectedFiniteScalarRestriction : D.ClozelFiniteScalarL2 hG ψ →ₗ[ℂ] H₀ :=
  letI : CompleteSpace T₀.toSubmodule := hT₀.2.1.completeSpace_coe
  T₀.toSubmodule.starProjection.toLinearMap.comp
    (D.clozelFiniteScalarRestriction hG ψ hU hD C hpos hψ)

theorem clozelProjectedFiniteScalarRestriction_mem (v : D.ClozelFiniteScalarL2 hG ψ) :
    D.clozelProjectedFiniteScalarRestriction hG ψ hU hD C hpos hψ T₀ hT₀ v ∈ T₀.toSubmodule := by
  letI : CompleteSpace T₀.toSubmodule := hT₀.2.1.completeSpace_coe
  exact T₀.toSubmodule.starProjection_apply_mem _

theorem clozelProjectedFiniteScalarRestriction_unitaryTranslate (u : Uₐ)
    (v : D.ClozelFiniteScalarL2 hG ψ) :
    D.clozelProjectedFiniteScalarRestriction hG ψ hU hD C hpos hψ T₀ hT₀
      ⟨π (unitary u) v.val, D.mem_clozelFiniteScalarL2_unitaryTranslate hG ψ u v⟩ =
    πU u (D.clozelProjectedFiniteScalarRestriction hG ψ hU hD C hpos hψ T₀ hT₀ v) := by
  letI : CompleteSpace T₀.toSubmodule := hT₀.2.1.completeSpace_coe
  change T₀.toSubmodule.starProjection
      (D.clozelFiniteScalarRestriction hG ψ hU hD C hpos hψ _) =
    πU u (T₀.toSubmodule.starProjection (D.clozelFiniteScalarRestriction hG ψ hU hD C hpos hψ v))
  rw [D.clozelFiniteScalarRestriction_unitaryTranslate hG ψ hU hD C hpos hψ u v]
  exact starProjection_canonicalL2RightAction hU T₀.toSubmodule T₀.apply_mem_toSubmodule u _

include hT₀ in
/-- The selected similitude summand has a finite vector for the archimedean
compact subgroup with nonzero projected unitary restriction. -/
theorem exists_clozelSimilitudeSummand_projectedRestriction
    (Kinf : Subgroup Gₐ) (hKinf : IsCompact (Kinf : Set Gₐ)) :
    ∃ (e : ℕ) (χ : HeckeCharacter ℚ) (V : Submodule ℂ H),
      let ψ := clozelUnitaryScalarCharacterOnPoints χ
      e ≤ 1 ∧
      (∀ t : ℝˣ, χ.onIdeles (RationalIdeleSign.realInclusion t) =
        RationalIdeleSign.complexOfRealUnit t ^ e) ∧
      (∀ x : Ideles ℚ, ‖(χ.onIdeles x : ℂ)‖ = ((IdeleAbsoluteValue.full ℚ x : NNReal) : ℝ) ^ e) ∧
      Langlands.Analysis.IsIrreducibleSubrepresentation π V ∧
      V ≤ D.ClozelScalarL2 hG ψ ∧
      ∃ w : D.ClozelFiniteScalarL2 hG ψ, w.val ∈ V ∧ IsCanonicalL2FiniteVector hG Kinf w.val ∧
        D.clozelProjectedFiniteScalarRestriction hG ψ hU hD C hpos
          (norm_clozelUnitaryScalarCharacterOnPoints χ) T₀ hT₀ w ≠ 0 := by
  obtain ⟨e, χ, L, V, he, hinf, hnorm, hLc, hV, hχ, res, hr, w, v, hw, hv, hne⟩ :=
    D.exists_clozelSimilitudeSummand hG hU C hD hpos T₀ hT₀
  let ψ := clozelUnitaryScalarCharacterOnPoints χ
  let K : CompactOpenLevel Gf := ⟨L, hLc⟩
  let hψ := norm_clozelUnitaryScalarCharacterOnPoints χ
  letI : CompleteSpace T₀.toSubmodule := hT₀.2.1.completeSpace_coe
  let P := T₀.toSubmodule.starProjection
  let ℓ := P.comp res
  have hℓ : ℓ w ≠ 0 := by
    intro hz
    apply hne
    rw [← Submodule.starProjection_eq_self_iff.mpr hv,
      T₀.toSubmodule.inner_starProjection_left_eq_right]
    exact (congrArg (inner ℂ v) hz).trans (inner_zero_right v)
  let Y := D.ClozelFixedScalarL2 hG ψ L.toSubgroup
  let B : Set Y := {z | z.val ∈ V ∧ IsCanonicalL2FiniteVector hG Kinf z.val}
  have hwL (l : Gf) (hl : l ∈ L.toSubgroup) : π (ofFinite ℚ G l) w.val = w.val :=
    ((D.mem_clozelFixedScalarL2 hG ψ L.toSubgroup w.val).mp w.property).1
      ⟨ofFinite ℚ G l, l, hl, rfl⟩
  have hdense := mem_closure_canonicalFiniteVectors_atLevel hG Kinf hKinf L.toSubgroup
    L.isOpen hLc V hV.1 hV.2.2.1 w.val hw hwL
  have hwB : w ∈ closure B := by
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    apply closure_mono _ hdense
    rintro z ⟨hz, hzfin, hzL⟩
    have hzY : z ∈ Y := (D.mem_clozelFixedScalarL2 hG ψ L.toSubgroup z).mpr
      ⟨by
        rintro ⟨_, l, hl, rfl⟩
        exact hzL l hl, hχ hz⟩
    exact ⟨⟨z, hzY⟩, ⟨hz, hzfin⟩, rfl⟩
  obtain ⟨z, hzB, hz⟩ : ∃ z ∈ B, ℓ z ≠ 0 := by
    by_contra! h
    have hclosed : IsClosed {z : Y | ℓ z = 0} := isClosed_eq ℓ.continuous continuous_const
    exact hℓ (closure_minimal h hclosed hwB)
  let w' : D.ClozelFiniteScalarL2 hG ψ :=
    ⟨z.val, D.mem_finiteScalar_of_mem_fixedScalar hG ψ K z.property⟩
  refine ⟨e, χ, V, he, hinf, hnorm, hV, hχ, w', hzB.1, hzB.2, ?_⟩
  change P
    (D.clozelFiniteScalarRestriction hG ψ hU hD C hpos hψ w') ≠ 0
  rw [D.clozelFiniteScalarRestriction_eq_at_level hG ψ hU hD C hpos hψ K res hr z]
  exact hz

end Langlands.Shimura.CentralSimpleUnitaryData
