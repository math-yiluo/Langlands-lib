import Langlands.Shimura.Unitary.ClozelCanonicalQuotientCompatibility
import Langlands.Shimura.Unitary.ClozelFiniteLevelApproximation
import Langlands.Shimura.Unitary.ClozelScalarCharacterOfSummand
import Langlands.Shimura.Unitary.ClozelUnitaryCovariantRepresentative
import Langlands.Global.AdelicCanonicalContinuousL2
import Langlands.Global.AdelicCanonicalL2ContinuousRepresentative
import Langlands.Analysis.Local.QuotientTopology

/-! # A nonzero unitary period on the compact Harris similitude quotient -/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry MeasureTheory Set Topology
open scoped CategoryTheory.MonObj InnerProductSpace

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Shimura.HarrisClozel (IsClosedIrreducible)
open Langlands.Global.LeftCosetSpace Langlands.QuotientIntegration

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower E F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ) [Module.Finite ℚ A]
  (hD : D.IsDivision) (hpos : 3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished)
  (hU : IsConnectedReductive D.rationalUnitaryGroupScheme)

set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

local notation "R" => CommRingCat.of ℚ
local notation "G" => D.rationalGroupScheme
local notation "U" => D.rationalUnitaryGroupScheme
local notation "S₀" => (Gm (Spec R)).toGrp
local notation "S" => AlgebraInvolution.SchemeModel.scalarTorus D.rationalBasis D.rationalInvolution
local notation "scalar" => AdelicGroupPoints.map ℚ S₀ G S
local notation "unitary" => AdelicGroupPoints.map ℚ U G D.rationalUnitaryInclusion
local notation "Sₐ" => AdelicGroupPoints ℚ S₀
local notation "Gₐ" => AdelicGroupPoints ℚ G
local notation "Gf" => FiniteAdelicGroupPoints ℚ G
local notation "Uₐ" => AdelicGroupPoints ℚ U
local notation "J" => D.clozelIntermediateAdelicSubgroup
local notation "i" => D.clozelUnitaryToIntermediate
local notation "Γ" => canonicalRationalSubgroup ℚ G
local notation "Δ" => canonicalRationalSubgroup ℚ U
local notation "Γq" => AdelicGroupPoints.rationalSubgroup ℚ G
local notation "X" => CanonicalQuotient ℚ G
local notation "Y" => CanonicalQuotient ℚ U
local notation "μ" => canonicalMeasure ℚ U
local notation "H" => Lp ℂ 2 μ
local notation "π" => canonicalL2RightAction ℚ U centralSplitTorusCharacter.{0} hU

private theorem clozel_scalar_commute (s : Sₐ) (x : Gₐ) : Commute (scalar s) x :=
  commute_of_mem_center
    (AlgebraInvolution.SchemeModel.scalarTorus_isCentral D.rationalBasis D.rationalInvolution
      ((algSpec R).obj (op (CommAlgCat.of ℚ (Adeles ℚ)))) s) x

include hpos in
/-- A closed irreducible unitary summand has a nonzero pairing with the
restriction of a continuous finite-level function of the normalized scalar character. -/
theorem exists_clozelFiniteLevelPeriod (T : Subrepresentation π) (hT : IsClosedIrreducible T) :
    letI : CompactSpace Y := (D.compactCanonicalRationalQuotients C hD).1
    ∃ (e : ℕ) (χ : HeckeCharacter ℚ) (L : OpenSubgroup Gf) (f : C(X, ℂ)) (v : H),
      e ≤ 1 ∧
      (∀ t : ℝˣ, χ.onIdeles (RationalIdeleSign.realInclusion t) =
        RationalIdeleSign.complexOfRealUnit t ^ e) ∧
      (∀ x : Ideles ℚ, ‖(χ.onIdeles x : ℂ)‖ = ((IdeleAbsoluteValue.full ℚ x : NNReal) : ℝ) ^ e) ∧
      IsCompact (L : Set Gf) ∧
      (∀ (k : L) (q : X), f (LeftCosetSpace.rightTranslate Γ (ofFinite ℚ G k) q) = f q) ∧
      (∀ (s : Sₐ) (q : X), f (LeftCosetSpace.rightTranslate Γ (scalar s) q) =
        (clozelUnitaryScalarCharacterOnPoints χ s : ℂ) * f q) ∧
      v ∈ T.toSubmodule ∧
      inner ℂ v (canonicalContinuousToL2 hU
        (f.comp ⟨D.clozelUnitaryQuotientMap hD, D.continuous_clozelUnitaryQuotientMap hD⟩)) ≠ 0 := by
  letI : CompactSpace Y := (D.compactCanonicalRationalQuotients C hD).1
  obtain ⟨e, χ, he, hinf, hnorm, hχ⟩ := D.exists_clozelScalarCharacter_of_summand hU T hT
  let ψ := clozelUnitaryScalarCharacterOnPoints χ
  obtain ⟨w, hw, hwne⟩ := (Submodule.ne_bot_iff T.toSubmodule).mp hT.1
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hwne
  obtain ⟨v, hv, hvclose, fU, hUinv, hvrep⟩ :=
    exists_canonicalL2ContinuousRepresentative_close hU T.toSubmodule hT.2.1
      (fun a x hx => T.apply_mem_toSubmodule a hx) w hw (‖w‖ / 2) (by positivity)
  have hvne : v ≠ 0 := by
    intro hz
    rw [hz, zero_sub, norm_neg] at hvclose
    linarith
  let f₀ := D.clozelUnitaryCovariantOfL2Representative hU ψ v fU hUinv hvrep
    (fun s a ha => by
      rw [D.clozelUnitaryScalarCharacterOnPoints_eq_of_unitary_point χ s a ha]
      exact hχ s a ha v hv)
  let equiv := D.clozelIntermediateRestrictionEquiv ψ (clozelUnitaryScalarCharacterOnPoints_rational χ)
  let fJ := D.clozelIntermediateContinuousMap ψ (equiv.symm f₀)
  have hJ (u : Uₐ) : fJ (i u) = fU u :=
    congrArg (fun z : D.clozelUnitaryCovariantFunctions ψ => z.val u) (equiv.apply_symm_apply f₀)
  have hi : Continuous i := (unitary).continuous.subtype_mk _
  obtain ⟨Q, hQ, hQcover⟩ := leftQuotient_exists_isCompact_image Δ
    (isClosed_canonicalRationalSubgroup ℚ U centralSplitTorusCharacter hU)
    (K := (Set.univ : Set Y)) isCompact_univ
  let B := canonicalContinuousToL2 hU
  let ε := ‖v‖ / (‖B‖ + 1)
  have hε : 0 < ε := div_pos (norm_pos_iff.mpr hvne) (by positivity)
  obtain ⟨L, hL, fG, hLfix, happrox, hcov⟩ :=
    D.exists_clozelContinuousFiniteLevelApproximation C hpos fJ (i '' Q) (hQ.image hi) ε hε
  have hfq (q : RationalGroupPoints ℚ G) (x : Gₐ) : fG (rational ℚ G q * x) = fG x := by
    let q' : Γq := ⟨rational ℚ G q, q, rfl⟩
    let a := D.clozelIntermediateProduct ((1, q'), 1)
    have ha : (a : Gₐ) = rational ℚ G q := by
      change (D.clozelIntermediateProduct ((1, q'), 1) : Gₐ) = _
      simp only [clozelIntermediateProduct_val, map_one, one_mul, mul_one]
      rfl
    have h := hcov a (ψ 1 : ℂ) (fun j => (equiv.symm f₀).val.property (1, q') j) x
    simpa only [ha, map_one, Units.val_one, one_mul] using h
  have hfs (s : Sₐ) (x : Gₐ) : fG (scalar s * x) = (ψ s : ℂ) * fG x := by
    let a := D.clozelIntermediateProduct ((s, 1), 1)
    have ha : (a : Gₐ) = scalar s := by
      change (D.clozelIntermediateProduct ((s, 1), 1) : Gₐ) = _
      simp only [clozelIntermediateProduct_val, OneMemClass.coe_one, map_one, mul_one]
    have h := hcov a (ψ s : ℂ) (fun j => (equiv.symm f₀).val.property (s, 1) j) x
    rwa [ha] at h
  let f := D.clozelCanonicalContinuousFunction hD e χ hinf fG hfq hfs
  have hfL (k : L) (q : X) : f (LeftCosetSpace.rightTranslate Γ (ofFinite ℚ G k) q) = f q := by
    obtain ⟨x, rfl⟩ := mk_surjective Γ q
    exact hLfix x k
  have hfS (s : Sₐ) (q : X) :
      f (LeftCosetSpace.rightTranslate Γ (scalar s) q) = (ψ s : ℂ) * f q := by
    obtain ⟨x, rfl⟩ := mk_surjective Γ q
    change fG (x * scalar s) = (ψ s : ℂ) * fG x
    rw [← (D.clozel_scalar_commute s x).eq, hfs]
  let f' : C(Y, ℂ) := f.comp
    ⟨D.clozelUnitaryQuotientMap hD, D.continuous_clozelUnitaryQuotientMap hD⟩
  let u' : C(Y, ℂ) := ⟨lift Δ fU (fun a => hUinv a a.property),
    continuous_lift Δ fU _ fU.continuous⟩
  have hu' : B u' = v := by
    apply Lp.ext
    apply (coeFn_canonicalContinuousToL2 hU u').trans
    exact (hvrep.trans (Filter.Eventually.of_forall fun q => by
      change fU q.out = u' q
      conv_rhs => rw [← Quotient.out_eq q]
      rfl)).symm
  have hε' : ‖f' - u'‖ ≤ ε := by
    refine (ContinuousMap.norm_le _ hε.le).mpr fun q => ?_
    have hq : q ∈ leftQuotientMap Δ '' Q := hQcover.symm ▸ (mem_univ q)
    obtain ⟨u, hu, rfl⟩ := hq
    have h := happrox (i u) ⟨u, hu, rfl⟩
    rw [D.clozelUnitaryToIntermediate_val, hJ] at h
    exact h
  have hclose : ‖B f' - v‖ < ‖v‖ := by
    have hsub : B f' - v = B (f' - u') := by rw [map_sub, hu']
    rw [hsub]
    refine (B.le_opNorm _).trans_lt ((mul_le_mul_of_nonneg_left hε' (norm_nonneg B)).trans_lt ?_)
    change ‖B‖ * (‖v‖ / (‖B‖ + 1)) < ‖v‖
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [norm_pos_iff.mpr hvne]
  refine ⟨e, χ, L, f, v, he, hinf, hnorm, hL, hfL, hfS, hv, ?_⟩
  change inner ℂ v (B f') ≠ 0
  intro hzero
  have hnorminner := norm_inner_le_norm v (B f' - v) (𝕜 := ℂ)
  rw [inner_sub_right, hzero, zero_sub, norm_neg, inner_self_eq_norm_sq_to_K,
    norm_pow, RCLike.norm_ofReal, abs_norm] at hnorminner
  have hlt := mul_lt_mul_of_pos_left hclose (norm_pos_iff.mpr hvne)
  nlinarith

end Langlands.Shimura.CentralSimpleUnitaryData
