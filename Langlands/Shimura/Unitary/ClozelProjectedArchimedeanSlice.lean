import Langlands.Global.AdelicL2FiniteVectorSmoothnessProof
import Langlands.Shimura.Unitary.ClozelArchimedeanCurve
import Langlands.Shimura.Unitary.ClozelProjectedRestrictionDerivative
import Langlands.Shimura.Unitary.ClozelProjectedTensorOccurrence

/-! # The archimedean slice of projected unitary restriction -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical Manifold TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.CentralSimpleUnitaryData

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Global Langlands.GroupScheme RestrictionSplitCentre AdelicGroupPoints
open Langlands.Archimedean (IsIrreducibleGKModule)
open Langlands.Shimura.HarrisClozel (IsClosedIrreducible)

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} {D : CentralSimpleUnitaryData E F A (r + 1)}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ}

local notation "G" => D.rationalGroupScheme
local notation "U" => D.rationalUnitaryGroupScheme
local notation "S₀" => (Gm (Spec (CommRingCat.of ℚ))).toGrp
local notation "H" => Lp ℂ 2 (canonicalMeasure ℚ G)
local notation "H₀" => Lp ℂ 2 (canonicalMeasure ℚ U)
local notation "J" => harrisArchimedeanInvolution (r + 1) (E →+* ℝ) C.distinguished
local notation "K₁" => harrisUnitaryK (r + 1) (E →+* ℝ) C.distinguished
local notation "𝔲" => HarrisUnitaryLieAlgebra (r + 1) (E →+* ℝ)
local notation "ιK" => (D.archimedeanCentralizerChartEquiv C).symm.toMonoidHom.comp
  (harrisUnitaryKInclusion (r + 1) (E →+* ℝ) C.distinguished)
local notation "ιL" => (D.complexLieChartEquiv C).symm.toLieHom.comp
  (harrisUnitaryLieInclusion (r + 1) (E →+* ℝ))
local notation "ι" => AdelicGroupPoints.map ℚ U G D.rationalUnitaryInclusion

variable {d N : ℕ} {hG : IsConnectedReductive D.rationalGroupScheme}
  {K₀ : Subgroup (AdelicGroupPoints ℚ D.rationalGroupScheme)}
  {rho : MatrixRepresentation D.rationalGroupScheme (Fin N)}
  {hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom}
  {V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme))}
  {R : D.JointAutomorphicFormsRealization C hG K₀ rho hsmooth V}
  (S : D.AutomorphicTensorFactors C R.toForms)
  {ψ : AdelicGroupPoints ℚ S₀ →ₜ* ℂˣ} (hχ : V ≤ D.ClozelScalarL2 hG ψ)
  (hU : IsConnectedReductive D.rationalUnitaryGroupScheme) (hD : D.IsDivision)
  [CompactSpace (CanonicalQuotient ℚ D.rationalGroupScheme)]
  [CompactSpace (CanonicalQuotient ℚ D.rationalUnitaryGroupScheme)] [Module.Finite ℚ A]
  (hpos : 3 ≤ r + 1 ∨ ∃ i, i ≠ C.distinguished)
  (hψ : ∀ s, ‖(ψ s : ℂ)‖ = 1)
  (T₀ : Subrepresentation (canonicalL2RightAction ℚ D.rationalUnitaryGroupScheme
    centralSplitTorusCharacter hU))
  (hT₀ : IsClosedIrreducible T₀)

local notation "π" => canonicalL2RightAction ℚ G centralSplitTorusCharacter hG
local notation "πU" => canonicalL2RightAction ℚ U centralSplitTorusCharacter hU
local notation "P" => D.clozelProjectedFiniteScalarRestriction hG ψ hU hD C hpos hψ T₀ hT₀
local notation "Q" => S.projectedUnitaryMap hχ hU hD hpos hψ T₀ hT₀
local notation "Xₐ" => S.archimedean
local notation "Xf" => S.finite

/-- Fix the finite factor in the projected restriction of the tensor realization. -/
def AutomorphicTensorFactors.projectedArchimedeanSlice (y : Xf) : Xₐ →ₗ[ℂ] H₀ :=
  P ∘ₗ R.toFiniteScalar hχ ∘ₗ S.realization.toLinearMap ∘ₗ (TensorProduct.mk ℂ Xₐ Xf).flip y

local notation "slice" => S.projectedArchimedeanSlice hχ hU hD hpos hψ T₀ hT₀

/-- A nonzero projected tensor map is nonzero on some archimedean slice. -/
theorem AutomorphicTensorFactors.exists_projectedArchimedeanSlice_ne_zero (hQ : Q ≠ 0) :
    ∃ y : Xf, slice y ≠ 0 := by
  by_contra! h
  apply hQ
  apply Representation.IntertwiningMap.ext
  apply TensorProduct.ext'
  intro v y
  apply Subtype.ext
  exact DFunLike.congr_fun (h y) v

set_option maxHeartbeats 1600000 in
/-- The compact action on a projected archimedean slice agrees with unitary
right translation. -/
theorem AutomorphicTensorFactors.projectedArchimedeanSlice_compact
    (y : Xf) (k : K₁) (v : Xₐ) :
    slice y (S.compactAction (ιK k) v) =
      πU (D.unitaryArchimedeanAdelic C k) (slice y v) := by
  let k' := ιK k
  have hkChart : D.realChartHomeomorph C k'.val = (J).unitaryInclusion k.val := by
    change (C.realSimilitudesEquiv D.totallyRealBasis)
      ((C.realSimilitudesEquiv D.totallyRealBasis).symm
        ((harrisUnitaryKInclusion (r + 1) (E →+* ℝ) C.distinguished k).val)) = _
    rw [MulEquiv.apply_symm_apply, harrisUnitaryKInclusion_coe]
  have hk : k'.val ∈ D.archimedeanCompact C := by
    rw [D.archimedeanCompact_eq_comap C, Subgroup.mem_comap]
    change D.realChartHomeomorph C k'.val ∈ _
    rw [hkChart, mem_harrisCompactPart_iff]
    exact ⟨(harrisUnitaryKInclusion (r + 1) (E →+* ℝ) C.distinguished k).property, rfl⟩
  let u := D.unitaryArchimedeanAdelic C k
  have ha : ι u = ofInfinite ℚ G (D.infiniteAdelicPointsContinuousEquiv.symm k'.val) := by
    dsimp only [u]
    rw [← D.ofInfinite_unitaryInfiniteAdelic C, map_ofInfinite]
    congr 1
    apply D.infiniteAdelicPointsContinuousEquiv.injective
    rw [D.infiniteAdelicPointsContinuousEquiv_unitaryInfiniteAdelic C,
      ContinuousMulEquiv.apply_symm_apply, ← hkChart, ContinuousMulEquiv.symm_apply_apply]
  let w := S.realization (v ⊗ₜ[ℂ] y)
  let w' := S.realization ((S.compactAction k' v) ⊗ₜ[ℂ] y)
  obtain ⟨z, hz, hzForms⟩ := R.compactTransport k'.val hk w
  have hw' : w' = z := R.injective (by
    simpa only [w', LinearMap.rTensor_tmul] using
      (S.intertwinesCompact k' (v ⊗ₜ[ℂ] y)).trans hzForms.symm)
  have hp : R.toFiniteScalar hχ w' =
      ⟨π (ι u) w.val, D.mem_clozelFiniteScalarL2_unitaryTranslate hG ψ u
        (R.toFiniteScalar hχ w)⟩ := by
    apply Subtype.ext
    change w'.val = canonicalL2BoundedRightAction hG (ι u) w.val
    rw [hw', ha]
    exact hz
  change P (R.toFiniteScalar hχ w') = πU u (P (R.toFiniteScalar hχ w))
  rw [hp]
  exact D.clozelProjectedFiniteScalarRestriction_unitaryTranslate hG ψ hU hD C hpos hψ
    T₀ hT₀ u (R.toFiniteScalar hχ w)

set_option maxHeartbeats 2000000 in
/-- The derivative of the unitary orbit of a projected archimedean slice
is the slice of the infinitesimal action of the included unitary tangent. -/
theorem AutomorphicTensorFactors.projectedArchimedeanSlice_hasDerivAt
    (hK₀ : IsMaximalCompactSubgroup ℚ G K₀)
    (hV : Langlands.Analysis.IsIrreducibleSubrepresentation π V)
    (y : Xf) (c : ℝ → (J).unitary) (X : 𝔲) (hc : IsHarrisUnitaryTangent c X) (v : Xₐ) :
    HasDerivAt (fun t => πU (D.unitaryArchimedeanAdelic C (c t)) (slice y v))
      (slice y (S.lieAction (ιL X) v)) 0 := by
  let := fun s : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ s
  let := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ G hsmooth
  let w := S.realization (v ⊗ₜ[ℂ] y)
  let w' := S.realization ((S.lieAction (ιL X) v) ⊗ₜ[ℂ] y)
  have hw := adelicL2FiniteVectorSmoothness ℚ G hG d hsmooth K₀ hK₀ V hV w.val w.property.1
    ((mem_canonicalL2FiniteSubmodule hG K₀ w.val).mp w.property.2)
  let Rinf := (canonicalL2BoundedRightAction hG).comp (ofInfinite ℚ G).toMonoidHom
  obtain ⟨Y, hY, hd⟩ := D.hasDerivAt_orbit_unitaryInfiniteAdelic C hsmooth Rinf w.val c X hc hw
  let Z := D.adelicLieVector C hsmooth Y
  have hZ : D.complexAdelicLieEquiv C hsmooth (ιL X) = (1 : ℂ) ⊗ₜ[ℝ] Z := by
    change D.complexAdelicLieEquiv C hsmooth
      ((D.complexLieChartEquiv C).symm (harrisUnitaryLieInclusion (r + 1) (E →+* ℝ) X)) = _
    rw [← hY, LieEquiv.symm_apply_apply, D.complexAdelicLieEquiv_tmul]
  obtain ⟨z, hz, hzForms⟩ := R.lieTransport Z (ιL X) hZ w
  have hw' : w' = z := R.injective (by
    simpa only [w', LinearMap.rTensor_tmul] using
      (S.intertwinesLie (ιL X) (v ⊗ₜ[ℂ] y)).trans hzForms.symm)
  have hderiv : HasDerivAt (fun t => π (ι (ofInfinite ℚ U (D.unitaryInfiniteAdelic C (c t))))
      (R.toFiniteScalar hχ w).val) (R.toFiniteScalar hχ w').val 0 := by
    change HasDerivAt (fun t => canonicalL2BoundedRightAction hG
      (ι (ofInfinite ℚ U (D.unitaryInfiniteAdelic C (c t)))) w.val) w'.val 0
    simp only [map_ofInfinite, hw', hz]
    exact hd
  have hproj := D.hasDerivAt_clozelProjectedFiniteScalarRestriction hG ψ hU hD C hpos hψ
    T₀ hT₀ (fun t => D.unitaryInfiniteAdelic C (c t)) (R.toFiniteScalar hχ w)
    (R.toFiniteScalar hχ w') hderiv
  simp only [D.ofInfinite_unitaryInfiniteAdelic C] at hproj
  exact hproj

set_option maxHeartbeats 1200000 in
/-- A nonzero slice of an irreducible restricted archimedean factor embeds that
factor in the chosen unitary summand. -/
theorem AutomorphicTensorFactors.isUnitaryArchimedeanEmbedding_projectedSlice
    (hK₀ : IsMaximalCompactSubgroup ℚ G K₀)
    (hV : Langlands.Analysis.IsIrreducibleSubrepresentation π V)
    (hirr : IsIrreducibleGKModule (S.compactAction.comp ιK) (S.lieAction.comp ιL))
    (y : Xf) (hy : slice y ≠ 0) :
    D.IsUnitaryArchimedeanEmbedding C centralSplitTorusCharacter hU T₀
      (S.compactAction.comp ιK) (S.lieAction.comp ιL) (slice y) := by
  have hK := S.projectedArchimedeanSlice_compact hχ hU hD hpos hψ T₀ hT₀ y
  have hL := S.projectedArchimedeanSlice_hasDerivAt hχ hU hD hpos hψ T₀ hT₀ hK₀ hV y
  have hkerK (k : K₁) (v : Xₐ) (hv : v ∈ LinearMap.ker (slice y)) :
      S.compactAction (ιK k) v ∈ LinearMap.ker (slice y) := by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hK, hv, map_zero]
  have hkerL (X : 𝔲) (v : Xₐ) (hv : v ∈ LinearMap.ker (slice y)) :
      S.lieAction (ιL X) v ∈ LinearMap.ker (slice y) := by
    rw [LinearMap.mem_ker] at hv ⊢
    refine harrisUnitaryRealForm_induction (d := C.distinguished)
      (p := fun Z => slice y (S.lieAction (ιL Z) v) = 0) (Nat.succ_pos r) ?_ ?_ ?_ ?_ X
    · intro Z hZ
      have hd := hL (harrisUnitaryRealCurve Z hZ) Z (isHarrisUnitaryTangent_realCurve hZ) v
      rw [hv] at hd
      simp only [_root_.map_zero] at hd
      exact hd.unique (hasDerivAt_const (0 : ℝ) (0 : H₀))
    · simp only [map_zero, LinearMap.zero_apply]
    · intro Z W hZ hW
      simp only [map_add, LinearMap.add_apply, hZ, hW, add_zero]
    · intro c Z hZ
      simp only [map_smul, LinearMap.smul_apply, hZ, smul_zero]
  refine ⟨LinearMap.ker_eq_bot.mp ?_, fun _ =>
    D.clozelProjectedFiniteScalarRestriction_mem hG ψ hU hD C hpos hψ T₀ hT₀ _, hK, hL⟩
  rcases hirr.2 (LinearMap.ker (slice y)) hkerK hkerL with h | h
  · exact h
  · exact (hy (LinearMap.ker_eq_top.mp h)).elim

end Langlands.Shimura.CentralSimpleUnitaryData
