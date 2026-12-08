import Langlands.Global.CompactQuotientFixedLevelFinitenessProof
import Langlands.Shimura.PEL.HarrisGKDeterminationProof
import Langlands.Shimura.PEL.HarrisKottwitzProductIntegratedAction
import Langlands.Shimura.PEL.HarrisKottwitzNormOneRealRestriction
import Langlands.Shimura.PEL.HarrisRealFinitePartIrreducibility

/-! # The real factor on the canonical automorphic quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzGlobal KottwitzReal Langlands.Analysis Langlands.Archimedean Langlands.Global
  Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
  Langlands.TraceFormula

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "s" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "G₁" => normOne s
local notation "G∞" => InfiniteAdelicGroupPoints ℚ G
local notation "L₂" => Lp ℂ 2 (canonicalMeasure ℚ G)
local notation "Z" => Subgroup.center ((s).Points ℝ)

/-- Take the norm-one component of the real point in the infinite adelic coordinates. -/
def normOneOfInfinite : G∞ →* G₁ :=
  (MonoidHom.snd positiveRealScalars G₁).comp
    ((splitCentreEquiv s).symm.toMonoidHom.comp D.infiniteAdelicPointsContinuousEquiv.toMonoidHom)

omit [IsScalarTower E F A] in
theorem normOneOfInfinite_surjective : Function.Surjective D.normOneOfInfinite := by
  intro g
  refine ⟨D.infiniteAdelicPointsContinuousEquiv.symm g.val, Subtype.ext ?_⟩
  change (normalized s (D.infiniteAdelicPointsContinuousEquiv
    (D.infiniteAdelicPointsContinuousEquiv.symm g.val))).val = g.val
  rw [ContinuousMulEquiv.apply_symm_apply]
  change (scalarPoint s (scale s g.val))⁻¹ * g.val = g.val
  rw [scale_normOne, map_one, inv_one, one_mul]

set_option maxHeartbeats 7300000 in
/-- The infinite right regular action on the canonical quotient factors
through real normalization because the positive split centre acts trivially. -/
theorem canonicalInfiniteAction_eq_normOne (hD : D.IsDivision) (hG : IsConnectedReductive G)
    (g : G∞) :
    canonicalL2BoundedRightAction hG (ofInfinite ℚ G g) =
      D.harrisNormOneRightAction hG (D.normOneOfInfinite g) := by
  let e := D.infiniteAdelicPointsContinuousEquiv
  let u := D.normOneOfInfinite g
  let a := ofInfinite ℚ G g
  let b := ofInfinite ℚ G (e.symm u.val)
  let p := canonicalNormOneProjection ℚ G hG
  have hab : p.proj a = p.proj b := by
    apply (D.normOneAdelicPointsContinuousEquiv hD hG).injective
    rw [D.canonicalNormOneProjection_chart, D.canonicalNormOneProjection_chart]
    simp only [a, b, D.adelicPointsContinuousEquiv_ofInfinite, e, ContinuousMulEquiv.apply_symm_apply]
    have hu : normalized s u.val = u := by
      apply Subtype.ext
      simp [normalized, scale_normOne]
    exact Prod.ext hu.symm rfl
  calc
    _ = canonicalL2BoundedRightAction hG (p.proj a).val :=
      (canonicalL2BoundedRightAction_normOneProjection ℚ G hG a).symm
    _ = canonicalL2BoundedRightAction hG (p.proj b).val :=
      congrArg (fun x : normOneSubgroup ℚ G => canonicalL2BoundedRightAction hG x.val) hab
    _ = _ := canonicalL2BoundedRightAction_normOneProjection ℚ G hG b

/-- The normalized infinite action of a real Hilbert representation. -/
def normalizedInfiniteAction (P : RealRepresentation.{0, 0, 0, 0} D C) :
    G∞ →* (P.Space →L[ℂ] P.Space) :=
  P.restrictNormOneAction.comp D.normOneOfInfinite

omit [IsScalarTower ℚ F A] in
theorem normOneAction_irreducible (P : RealRepresentation.{0, 0, 0, 0} D C)
    {χ : Z →* ℂˣ} (hχ : HasCentralCharacter s P.linearAction χ) :
    IsTopologicallyIrreducible P.restrictNormOneAction := by
  apply (isTopologicallyIrreducible_extendNormOneAction_iff s χ P.restrictNormOneAction).mp
  rw [extendNormOneAction_eq s P.action hχ]
  exact P.irreducible

/-- The whole Hilbert space for the normalized infinite action is irreducible
if the original real representation has a central character. -/
theorem normalizedInfiniteAction_irreducible (P : RealRepresentation.{0, 0, 0, 0} D C)
    {χ : Z →* ℂˣ} (hχ : HasCentralCharacter s P.linearAction χ) :
    IsIrreducibleSubrepresentation (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp
      (D.normalizedInfiniteAction C P)) ⊤ := by
  have h := D.normOneAction_irreducible C P hχ
  let : Nontrivial P.Space := h.1
  refine ⟨isClosed_univ, top_ne_bot, fun _ _ _ => Submodule.mem_top, fun W _ hW hWi => ?_⟩
  refine h.2 W hW fun g x hx => ?_
  obtain ⟨a, ha⟩ := D.normOneOfInfinite_surjective g
  have hax := hWi a x hx
  change P.restrictNormOneAction (D.normOneOfInfinite a) x ∈ W at hax
  rwa [ha] at hax

set_option maxHeartbeats 6500000 in
/-- Infinitesimally equivalent real factors of the same central character
are isometrically equivalent on the norm-one group in the Harris rank range. -/
theorem exists_normOneIsometry_of_infinitesimallyEquivalent
    (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished)
    (P Q : RealRepresentation.{0, 0, 0, 0} D C)
    (hPu : P.IsUnitaryOnNormOne) (hQu : Q.IsUnitaryOnNormOne) {χ : Z →* ℂˣ}
    (hPc : HasCentralCharacter s P.linearAction χ) (hQc : HasCentralCharacter s Q.linearAction χ)
    (hPQ : P.IsInfinitesimallyEquivalent Q) :
    ∃ e : P.Space ≃ₗᵢ[ℂ] Q.Space,
      ∀ (g : G₁) (x : P.Space), e (P.action g.val x) = Q.action g.val (e x) := by
  obtain ⟨e₀, he₀K, he₀L⟩ := hPQ
  have hPirr := harrisRealFinitePartIrreducibility D C hr χ P hPc
  have h := harrisGKDetermination D C P Q hPu hQu χ hPc hQc
    P.finitePart.toSubmodule P.compactAction P.lie P.isGKModule hPirr
    LinearMap.id Function.injective_id (fun _ _ => rfl) (fun _ _ => rfl)
    e₀.toLinearMap e₀.injective he₀K he₀L
  have hex : ∃ e : P.Space ≃L[ℂ] Q.Space,
      ∀ (g : G₁) (x : P.Space), e (P.action g.val x) = Q.action g.val (e x) := by
    rcases h with ⟨e, he⟩ | ⟨e, he⟩
    · exact ⟨e, fun g => he g.val⟩
    · refine ⟨e, fun g x => ?_⟩
      have hpos : 0 < ((multiplier s g.val : ℝˣ) : ℝ) :=
        D.realMultiplier_positive C hr g.val
      have hsign : multiplierSign D g.val = 1 := by rw [multiplierSign, if_pos hpos]
      rw [he, hsign, one_smul]
  obtain ⟨e, he⟩ := hex
  let A₀ := e.toContinuousLinearMap
  have hPnorm := D.normOneAction_irreducible C P hPc
  let : Nontrivial P.Space := hPnorm.1
  have hA₀ : A₀ ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : P.Space)
    intro h₀
    have heq : A₀ x = 0 := congrArg (fun R : P.Space →L[ℂ] Q.Space => R x) h₀
    exact hx (e.injective (heq.trans e.map_zero.symm))
  have hA (g : G₁) (v w : P.Space) :
      inner ℂ (A₀ (P.action g.val v)) (A₀ (P.action g.val w)) =
        inner ℂ (A₀ v) (A₀ w) := by
    change inner ℂ (e (P.action g.val v)) (e (P.action g.val w)) = inner ℂ (e v) (e w)
    rw [he, he]
    exact hQu g (e v) (e w)
  obtain ⟨r, hr, hnorm⟩ := exists_norm_eq_mul_of_invariant_inner P.restrictNormOneAction
    hPu hPnorm A₀ hA hA₀
  let u : P.Space →ₗᵢ[ℂ] Q.Space :=
    { toLinearMap := ((r⁻¹ : ℝ) : ℂ) • e.toLinearMap
      norm_map' := by
        intro x
        change ‖((r⁻¹ : ℝ) : ℂ) • e x‖ = ‖x‖
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
          show ‖e x‖ = r * ‖x‖ from hnorm x, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] }
  have hu : Function.Surjective u := by
    intro y
    refine ⟨e.symm ((r : ℂ) • y), ?_⟩
    change ((r⁻¹ : ℝ) : ℂ) • e (e.symm ((r : ℂ) • y)) = y
    rw [e.apply_symm_apply, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne',
      Complex.ofReal_one, one_smul]
  refine ⟨LinearIsometryEquiv.ofSurjective u hu, fun g x => ?_⟩
  change ((r⁻¹ : ℝ) : ℂ) • e (P.action g.val x) =
    Q.action g.val (((r⁻¹ : ℝ) : ℂ) • e x)
  rw [map_smul, he]

end Langlands.Shimura.CentralSimpleUnitaryData
