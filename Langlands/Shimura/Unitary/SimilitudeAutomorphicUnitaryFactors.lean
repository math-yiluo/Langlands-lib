import Langlands.Shimura.PEL.HarrisTaylorCMUnitaryPairCohomology
import Langlands.Shimura.Unitary.SimilitudeAutomorphicTensorFactors
import Langlands.Shimura.Unitary.SimilitudeNormOneRelativeCohomology

/-! # Unitary restriction of a similitude archimedean factor -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution KottwitzReal Langlands.Archimedean HarishChandraPair
open Langlands.Automorphic.PlaceComponent Langlands.Global Langlands.GroupScheme
open RestrictionSplitCentre

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}

local notation "I" => E →+* ℝ
local notation "d₀" => C.distinguished
local notation "P" => D.archimedeanPair C
local notation "κ" => D.archimedeanCentralizerChartEquiv C
local notation "φ" => D.complexLieChartEquiv C
local notation "z" => D.positiveRealScalarStabilizer C
local notation "Z" => ((1 : ℂ) ⊗ₜ[ℝ] D.positiveRealScalarLieGenerator)
local notation "ιK" => (κ).symm.toMonoidHom.comp (harrisUnitaryKInclusion n I d₀)
local notation "ιL" => (φ).symm.toLieHom.comp (harrisUnitaryLieInclusion n I)

variable (D C) in
set_option maxHeartbeats 1300000 in
/-- Include the unitary pair in the actual archimedean pair using the matrix charts. -/
def unitaryArchimedeanPairInclusion :
    (harrisUnitaryPair n I d₀).RelativePairHom P where
  groupHom := ιK
  lieHom := ιL
  map_kAlgebra X hX := (D.actualUnitaryPairInclusion C).map_kAlgebra _
    ((harrisUnitaryToStabilizerPair n I d₀).map_kAlgebra X hX)
  map_ad k X := by
    let f := harrisUnitaryToStabilizerPair n I d₀
    let g := D.actualUnitaryPairInclusion C
    change g.lieHom (f.lieHom ((harrisUnitaryPair n I d₀).ad k X)) =
      (P).ad (g.groupHom (f.groupHom k)) (g.lieHom (f.lieHom X))
    exact (congrArg g.lieHom (f.map_ad k X)).trans (g.map_ad (f.groupHom k) (f.lieHom X))

omit [IsScalarTower ℚ F A] in
set_option maxHeartbeats 1300000 in
private theorem unitaryArchimedeanPairInclusion_tangent
    (c : ℝ → harrisUnitaryK n I d₀) (X : HarrisUnitaryLieAlgebra n I)
    (hc : (harrisUnitaryPair n I d₀).IsTangent c X) :
    (P).IsTangent (fun t => ιK (c t)) (ιL X) := by
  have : Fintype I := Fintype.ofFinite _
  change IsHarrisUnitaryTangent (fun t => (c t).val) X at hc
  have hskew := mem_harrisUnitaryLieModel_iff.mp hc.mem_lieModel
  have hX : harrisUnitaryLieInclusion n I X ∈ harrisRealForm n I d₀ := by
    change (0 : ℂ).im = 0 ∧ X.matrices + harrisArchimedeanInvolution n I d₀ X.matrices =
      algebraMap ℝ (I → Matrix (Fin n) (Fin n) ℂ) (0 : ℂ).re
    simp [hskew]
  rw [← D.complexLieChartEquiv_image_realForm C] at hX
  obtain ⟨_, ⟨Y, rfl⟩, hY⟩ := hX
  change D.archimedeanTangent C (fun t => ιK (c t)) (ιL X)
  refine ⟨?_, Y, ?_, ?_⟩
  · change ιK (c 0) = 1
    rw [show c 0 = 1 from Subtype.ext hc.1, _root_.map_one]
  · change (φ).symm (harrisUnitaryLieInclusion n I X) = _
    rw [← hY, LieEquiv.symm_apply_apply]
  · intro l
    let M := D.realMatrixEquiv C
    let L := (l.comp M.symm.toLinearMap).toContinuousLinearMap
    have hmat : ∀ t, ((ιK (c t)).val).realElement =
        M.symm (harrisUnitaryMatrix (c t).val) := fun _ => rfl
    have hmatY : X.matrices = M (Y : ℝ ⊗[ℚ] A) := by
      have h := congrArg HarrisLieAlgebra.matrices hY
      simp only [D.complexLieChartEquiv_tmul C, one_smul, HarrisLieAlgebra.matrices_mk] at h
      change M (Y : ℝ ⊗[ℚ] A) = X.matrices at h
      exact h.symm
    simp_rw [hmat]
    have hderiv := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc.hasDerivAt_matrix
    change HasDerivAt (fun t => l (M.symm (harrisUnitaryMatrix (c t).val)))
      (l (M.symm X.matrices)) 0 at hderiv
    rwa [hmatY, AlgEquiv.symm_apply_apply] at hderiv

omit [IsScalarTower ℚ F A] in
set_option maxHeartbeats 1000000 in
/-- A module for the actual archimedean pair restricts to a module for the unitary pair. -/
theorem isGKModule_unitaryRestriction {W : Type} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (D.archimedeanCentralizer C) W}
    {π : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W}
    (h : (P).IsGKModule ρ π) :
    (harrisUnitaryPair n I d₀).IsGKModule (ρ.comp ιK) (π.comp ιL) := by
  have hcont : Continuous ιK := by
    apply continuous_induced_rng.mpr
    change Continuous (((D.realChartHomeomorph C).symm) ∘
      (harrisArchimedeanInvolution n I d₀).unitaryInclusion ∘ Subtype.val)
    have hincl : Continuous ((harrisArchimedeanInvolution n I d₀).unitaryInclusion) :=
      continuous_unitaryInclusion
    exact (D.realChartHomeomorph C).symm.continuous.comp (hincl.comp continuous_subtype_val)
  refine ⟨fun v => ?_, fun v l => (h.2.1 v l).comp hcont, ?_, ?_⟩
  · have : Module.Finite ℂ (FiniteVectors.orbitSpan ρ v) := h.1 v
    apply Submodule.finiteDimensional_of_le (S₂ := FiniteVectors.orbitSpan ρ v)
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact FiniteVectors.action_mem_orbitSpan ρ (ιK k) v
  · intro c X hc v l
    exact h.2.2.1 _ _ (unitaryArchimedeanPairInclusion_tangent c X hc) v l
  · intro k X v
    have ha := (D.unitaryArchimedeanPairInclusion C).map_ad k X
    change ιL ((harrisUnitaryPair n I d₀).ad k X) = (P).ad (ιK k) (ιL X) at ha
    change ρ (ιK k) (π (ιL X) v) = π (ιL ((harrisUnitaryPair n I d₀).ad k X)) (ρ (ιK k) v)
    rw [ha]
    exact h.2.2.2 (ιK k) (ιL X) v

variable {d N : ℕ} {hG : IsConnectedReductive D.rationalGroupScheme}
  {K₀ : Subgroup (AdelicGroupPoints ℚ D.rationalGroupScheme)}
  {rho : MatrixRepresentation D.rationalGroupScheme (Fin N)}
  {hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom}
  {V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme))}
  {R : D.JointAutomorphicFormsRealization C hG K₀ rho hsmooth V}
  (S : D.AutomorphicTensorFactors C R.toForms)

private theorem toForms_mul_scalarPoint (hD : D.IsDivision)
    (w : ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀)) (a : positiveRealScalars) (p : D.AdelicPoints) :
    (R.toForms w : D.AdelicPoints → ℂ) (p.1 * scalarPoint D.rationalInvolution a.val, p.2) =
      (R.toForms w : D.AdelicPoints → ℂ) p := by
  have ha : 0 < (a.val : ℝ) := a.property
  have hscalar : D.realScalar (a.val : ℝ) ha.ne' = scalarPoint D.rationalInvolution a.val := by
    rw [realScalar, show Units.mk0 (a.val : ℝ) ha.ne' = a.val from Units.ext rfl]
    rfl
  rw [← hscalar]
  exact D.apply_mul_realScalar_eq_of_isLeftInvariantUnder hD (R.automorphic w).2 _ ha p

set_option maxHeartbeats 1400000 in
/-- The positive split scalar and its Lie generator act trivially on the archimedean
tensor factor of a canonical-quotient realization. -/
theorem AutomorphicTensorFactors.positiveRealScalar_trivial (hD : D.IsDivision) :
    (∀ a : positiveRealScalars, S.compactAction (z a) = 1) ∧ S.lieAction Z = 0 := by
  have : Nontrivial S.finite := by
    have := S.finiteIrreducible
    by_contra hn
    have : Subsingleton S.finite := not_nontrivial_iff_subsingleton.mp hn
    have : Subsingleton (Submodule ℂ S.finite) := (Submodule.subsingleton_iff ℂ).mpr inferInstance
    exact (bot_ne_top : (⊥ : Subrepresentation S.finiteAction) ≠ ⊤)
      (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  obtain ⟨y, hy⟩ := exists_ne (0 : S.finite)
  let e := TensorProduct.comm ℂ S.finite S.archimedean
  let B := R.toForms ∘ₗ S.realization.toLinearMap ∘ₗ e.toLinearMap
  have hB : Function.Injective B := R.injective.comp (S.realization.injective.comp e.injective)
  let b := tensorSlice B y
  have hb : Function.Injective b := tensorSlice_injective hB hy
  have hval (v : S.archimedean) : b v = R.toForms (S.realization (v ⊗ₜ[ℂ] y)) := rfl
  constructor
  · intro a
    apply LinearMap.ext
    intro v
    change S.compactAction (z a) v = v
    apply hb
    simp only [hval]
    rw [← LinearMap.rTensor_tmul, S.intertwinesCompact]
    apply Subtype.ext
    funext p
    rw [automorphicKAction_apply_coe]
    exact toForms_mul_scalarPoint hD _ a p
  · apply LinearMap.ext
    intro v
    change S.lieAction Z v = 0
    apply hb
    let w := S.realization (v ⊗ₜ[ℂ] y)
    have hinter : b (S.lieAction Z v) = D.automorphicLie C Z (R.toForms w) := by
      have h := S.intertwinesLie Z (v ⊗ₜ[ℂ] y)
      simp only [LinearMap.rTensor_tmul] at h
      exact (hval (S.lieAction Z v)).trans h
    refine hinter.trans (Eq.trans ?_ b.map_zero.symm)
    apply Subtype.ext
    funext p
    have hd := D.hasDerivAt_automorphicPointsExp C (R.toForms w) p
      D.positiveRealScalarLieGenerator
    simp_rw [D.pointsExp_positiveRealScalarLieGenerator C, toForms_mul_scalarPoint hD w] at hd
    exact hd.unique (hasDerivAt_const (0 : ℝ) ((R.toForms w : D.AdelicPoints → ℂ) p))

omit [IsScalarTower ℚ F A] in
set_option maxHeartbeats 900000 in
private theorem exists_unitary_mul_positiveScalar (hn : 0 < n) (k : D.archimedeanCentralizer C) :
    ∃ (u : harrisUnitaryK n I d₀) (a : positiveRealScalars), k = ιK u * z a := by
  let u₀ := (harrisUnitaryPairProjection n I d₀ hn).groupHom (κ k)
  let u := harrisUnitaryCompactComparison n I d₀ u₀
  let a₀ := harrisAbsMultiplierRoot n I d₀ (κ k).val
  let a : positiveRealScalars :=
    ⟨a₀, Real.sqrt_pos.2 (abs_pos.2 (Units.ne_zero _))⟩
  refine ⟨u, a, (κ).injective ?_⟩
  have hu : κ (ιK u) = harrisUnitaryCompactInclusion n I d₀ u₀ := by
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
    change harrisUnitaryCompactInclusion n I d₀
      ((harrisUnitaryCompactComparison n I d₀).symm u) = _
    rw [ContinuousMulEquiv.symm_apply_apply]
  have ha : κ (z a) = ⟨harrisSplitCentralScalar n I d₀ a₀,
      harrisSplitCentralScalar_mem n I d₀ a₀⟩ := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · apply Units.ext
      exact (D.realMatrixEquiv C).commutes (a₀ : ℝ)
    · rfl
  rw [_root_.map_mul, hu, ha]
  exact (harrisKInfinity_compact_mul_scalar n I d₀ hn (κ k)).symm

set_option maxHeartbeats 1000000 in
/-- The archimedean factor stays irreducible on restriction to the unitary pair. -/
theorem AutomorphicTensorFactors.unitaryRestriction_irreducible (hn : 0 < n) (hD : D.IsDivision) :
    IsIrreducibleGKModule (S.compactAction.comp ιK) (S.lieAction.comp ιL) := by
  obtain ⟨hscalarK, hscalarL⟩ := S.positiveRealScalar_trivial hD
  refine ⟨S.archimedeanIrreducible.1, fun W hK hL => S.archimedeanIrreducible.2 W ?_ ?_⟩
  · intro k v hv
    obtain ⟨u, a, ha⟩ := exists_unitary_mul_positiveScalar hn k
    rw [ha, _root_.map_mul, hscalarK, mul_one]
    exact hK u v hv
  · intro X v hv
    let X₀ := (D.actualUnitaryPairProjection C hn).lieHom X
    let c := ((φ X).factor / 2)
    have hx : X - ιL X₀ = c • Z := D.sub_actualUnitaryLieProjection_eq_smul C hn X
    let π : D.complexLieAlgebra →ₗ[ℂ] Module.End ℂ S.archimedean := S.lieAction.toLinearMap
    have hz : π Z = 0 := hscalarL
    have he : π X - π (ιL X₀) = 0 := calc
      π X - π (ιL X₀) = π (X - ιL X₀) := (map_sub π X (ιL X₀)).symm
      _ = π (c • Z) := congrArg π hx
      _ = 0 := by rw [map_smul, hz, smul_zero]
    have hmem : π (ιL X₀) v ∈ W := hL X₀ v hv
    exact (congrArg (fun T : Module.End ℂ S.archimedean => T v) (sub_eq_zero.mp he)).symm ▸ hmem

end Langlands.Shimura.CentralSimpleUnitaryData
