import Langlands.Shimura.PEL.HarrisKottwitzLevelColumnRealization

/-! # Extending a real tensor column by a split-centre character -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3300000

namespace Langlands.Shimura

open KottwitzReal Langlands.Archimedean Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.TraceFormula.IsotypicTrace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "s" => D.rationalInvolution
local notation "Z" => Subgroup.center ((s).Points ℝ)
local notation "K" => D.archimedeanCentralizer C
local notation "G₁" => normOne s
local notation "G" => D.rationalGroupScheme
local notation "L₂" => Lp ℂ 2 (canonicalMeasure ℚ G)
local notation "incl₁" => harrisNormOnePairInclusion D C

namespace KottwitzReal.NormOneRealRepresentation

variable {D C} {hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished}
  (R : NormOneRealRepresentation.{0, 0, 0, 0} D C hr)
  (χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ) (c : ℂ) (hχ : Continuous χ)
  (hc : HasDerivAt (fun t => (χ
    (scalarCentral D.rationalInvolution (positiveRealScalarExp t).val) : ℂ)) c 0)

local notation "T₁" => (FiniteVectors.subrepresentation (harrisNormOneCompactAction D C R.action))
local notation "P" => R.extend χ c hχ hc

/-- Extending by a positive scalar character leaves the compact-finite space
unchanged. This equivalence is the identity on the underlying vectors. -/
def extendFiniteEquiv : (T₁).toSubmodule ≃ₗ[ℂ] (P).finitePart.toSubmodule :=
  LinearEquiv.ofEq _ _ (finitePart_extendNormOneAction D C χ R.action
    (Nat.zero_lt_of_lt D.rank_gt_one)).symm

omit [IsScalarTower ℚ F A] in
@[simp] theorem extendFiniteEquiv_coe (x : (T₁).toSubmodule) :
    (R.extendFiniteEquiv χ c hχ hc x).val = x.val := rfl

omit [IsScalarTower ℚ F A] in
/-- The extension on the finite part has the scalar character and the projected
norm-one stabilizer action. -/
theorem extendFiniteEquiv_compact (k : K) (x : (T₁).toSubmodule) :
    R.extendFiniteEquiv χ c hχ hc
      ((χ (scalarCentral s (harrisCompactScalar D C k).val) : ℂ) •
        FiniteVectors.representation (harrisNormOneCompactAction D C R.action)
          (harrisCompactProjection D C (Nat.zero_lt_of_lt D.rank_gt_one) k) x) =
      (P).compactAction k (R.extendFiniteEquiv χ c hχ hc x) := by
  apply Subtype.ext
  exact (extendNormOneAction_stabilizer_apply D C χ R.action
    (Nat.zero_lt_of_lt D.rank_gt_one) k x.val).symm

omit [IsScalarTower ℚ F A] in
/-- On the finite part, the extended Lie action is the norm-one Lie action plus
the differential of the positive scalar character. -/
theorem extendFiniteEquiv_lie (X : D.complexLieAlgebra) (x : (T₁).toSubmodule) :
    R.extendFiniteEquiv χ c hχ hc (extendNormOneLieAction D C c R.lie X x) =
      (P).lie X (R.extendFiniteEquiv χ c hχ hc x) := by
  let e := R.extendFiniteEquiv χ c hχ hc
  change e (extendNormOneLieAction D C c R.lie X x) =
    e (extendNormOneLieAction D C c R.lie X (e.symm (e x)))
  rw [LinearEquiv.symm_apply_apply]

end KottwitzReal.NormOneRealRepresentation

namespace CentralSimpleUnitaryData

variable [Module.Finite ℚ A]
  {d N : ℕ} {hG : IsConnectedReductive D.rationalGroupScheme}
  {K₀ : Subgroup (AdelicGroupPoints ℚ D.rationalGroupScheme)}
  {rho : MatrixRepresentation D.rationalGroupScheme (Fin N)}
  {hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom}
  {V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme))}
  {J : D.JointAutomorphicFormsRealization C hG K₀ rho hsmooth V}
  (T : D.AutomorphicTensorFactors C J.toForms)

omit [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
/-- The scale differential is multiplication by the infinitesimal multiplier
in the real matrix chart, with the factor of two from the positive scalar. -/
theorem adelicScaleLieCharacter_eq_matrixFactor (c : ℂ) (X : D.complexLieAlgebra) :
    D.adelicScaleLieCharacter C c X = (D.complexLieChartEquiv C X).factor / 2 * c := by
  let L : D.complexLieAlgebra →ₗ[ℂ] ℂ :=
    { toFun := fun Y => (D.complexLieChartEquiv C Y).factor
      map_add' := fun X Y => by rw [map_add]; rfl
      map_smul' := fun a X => by rw [map_smul]; rfl }
  have hL : (D.adelicScaleLieCharacter C c).restrictScalars ℝ =
      (((c / 2) • L) : D.complexLieAlgebra →ₗ[ℂ] ℂ).restrictScalars ℝ := by
    apply TensorProduct.ext'
    intro a Y
    change D.adelicScaleLieCharacter C c (a ⊗ₜ[ℝ] Y) = (c / 2) * L (a ⊗ₜ[ℝ] Y)
    rw [D.adelicScaleLieCharacter_tmul C]
    change _ = (c / 2) * (D.complexLieChartEquiv C (a ⊗ₜ[ℝ] Y)).factor
    rw [D.complexLieChartEquiv_tmul C]
    let b : ℂ := ((s).baseChange ℝ).lieMultiplier D.injective_algebraMap_real Y
    change a * (c * (b / 2)) = (c / 2) * (a * b)
    ring
  calc
    D.adelicScaleLieCharacter C c X = (c / 2) * L X := LinearMap.congr_fun hL X
    _ = _ := by
      change (c / 2) * (D.complexLieChartEquiv C X).factor = _
      ring

set_option maxHeartbeats 9500000 in
/-- Extend the closed real column by a prescribed continuous positive scalar
character. The resulting finite part identifies the archimedean tensor factor
with its compact and Lie actions twisted by that character. -/
theorem AutomorphicTensorFactors.exists_columnRealRepresentation
    [CompactSpace (CanonicalQuotient ℚ G)] (hD : D.IsDivision)
    (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished)
    (hKinf : K₀.comap (ofInfinite ℚ G).toMonoidHom = D.infiniteArchimedeanCompact C)
    (q : T.finite) (hq : q ≠ 0)
    (hW : ∀ g : G₁, ∀ x ∈ T.hilbertColumn D C q,
      D.harrisNormOneRightAction hG g x ∈ T.hilbertColumn D C q)
    (hWs : T.hilbertColumn D C q ≤ Langlands.smoothVectors
      ((canonicalL2RightAction ℚ G centralSplitTorusCharacter hG).comp
        (ofFinite ℚ G).toMonoidHom))
    (hWf : T.hilbertColumn D C q ⊓ canonicalL2FiniteSubmodule hG K₀ =
      LinearMap.range (T.archimedeanHilbertSlice q))
    (χ : Z →* ℂˣ) (c : ℂ) (hχ : Continuous χ)
    (hc : ∀ t : ℝ, (χ (scalarCentral s (positiveRealScalarExp t).val) : ℂ) =
      Complex.exp (c * (t : ℂ))) :
    let W := T.hilbertColumn D C q
    let π := T.columnNormOneAction D C q hW
    ∃ (P : RealRepresentation.{0, 0, 0, 0} D C) (a : P.Space ≃ₗᵢ[ℂ] W),
      (∀ g : G₁, ∀ x, a (P.action g.val x) = π g (a x)) ∧ P.IsUnitaryOnNormOne ∧
      ((∀ z : Z, ∀ hz : z.val ∈ normOne s, ∀ x : W, π ⟨z.val, hz⟩ x = (χ z : ℂ) • x) →
        HasCentralCharacter s P.linearAction χ) ∧
      ∃ e : T.archimedean ≃ₗ[ℂ] P.finitePart.toSubmodule,
        (∀ u, (a (e u).val : L₂) = T.archimedeanHilbertSlice q u) ∧
        (∀ k u, e ((χ (scalarCentral s (harrisCompactScalar D C k).val) : ℂ) •
          T.compactAction k u) = P.compactAction k (e u)) ∧
        ∀ X u, e (T.lieAction X u + D.adelicScaleLieCharacter C c X • u) = P.lie X (e u) := by
  let W := T.hilbertColumn D C q
  let π := T.columnNormOneAction D C q hW
  obtain ⟨R, a, ha, e, he, heK, heL⟩ :=
    T.exists_columnNormOneRepresentation D C hD hr hKinf q hq hW hWs hWf
  have hd : HasDerivAt (fun t => (χ (scalarCentral s (positiveRealScalarExp t).val) : ℂ)) c 0 := by
    simp_rw [hc]
    simpa using ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul c).cexp
  let P := R.extend χ c hχ hd
  let f := R.extendFiniteEquiv χ c hχ hd
  have haP (g : G₁) (x : P.Space) : a (P.action g.val x) = π g (a x) := by
    change a (extendNormOneAction s χ R.action g.val x) = _
    rw [extendNormOneAction_apply_normOne]
    exact ha g x
  have hP : P.IsUnitaryOnNormOne := by
    intro g x y
    calc
      _ = inner ℂ (a (P.action g.val x)) (a (P.action g.val y)) := (a.inner_map_map _ _).symm
      _ = inner ℂ (π g (a x)) (π g (a y)) := by rw [haP, haP]
      _ = inner ℂ (a x) (a y) := inner_canonicalL2RightAction hG _ (a x).val (a y).val
      _ = _ := a.inner_map_map _ _
  have hZ (hz : ∀ z : Z, ∀ hn : z.val ∈ normOne s, ∀ x : W,
      π ⟨z.val, hn⟩ x = (χ z : ℂ) • x) :
      HasCentralCharacter s P.linearAction χ := by
    apply (hasCentralCharacter_extendNormOneAction_iff s χ R.action).mpr
    intro z hn x
    apply a.injective
    rw [ha, map_smul]
    exact hz z hn (a x)
  refine ⟨P, a, haP, hP, hZ, e.trans f, he, ?_, ?_⟩
  · intro k u
    let r := harrisCompactScalar D C k
    have hn := Nat.zero_lt_of_lt D.rank_gt_one
    let k₁ := harrisCompactProjection D C hn k
    have hk : D.positiveRealScalarStabilizer C r * (incl₁).groupHom k₁ = k := by
      apply Subtype.ext
      change scalarPoint s r.val * ((incl₁).groupHom k₁).val = k.val
      rw [show r.val = scale s k.val from harrisCompactScalar_val D C k,
        show ((incl₁).groupHom k₁).val = (normalized s k.val).val from
          harrisCompactProjection_inclusion D C hn k]
      exact scalarPoint_mul_normalized s k.val
    have hK : T.compactAction k = T.compactAction ((incl₁).groupHom k₁) := by
      conv_lhs => rw [← hk, map_mul, (T.positiveRealScalar_trivial hD).1, one_mul]
    change f (e ((χ (scalarCentral s r.val) : ℂ) • T.compactAction k u)) =
      P.compactAction k (f (e u))
    rw [map_smul, hK, heK]
    exact R.extendFiniteEquiv_compact χ c hχ hd k (e u)
  · intro X u
    have hn := Nat.zero_lt_of_lt D.rank_gt_one
    let Y := harrisUnitaryLieProjection n (E →+* ℝ) (D.complexLieChartEquiv C X)
    have hY : X - (incl₁).lieHom Y =
        ((D.complexLieChartEquiv C X).factor / 2) •
          ((1 : ℂ) ⊗ₜ[ℝ] D.positiveRealScalarLieGenerator) :=
      D.sub_actualUnitaryLieProjection_eq_smul C hn X
    have hL : T.lieAction X = T.lieAction ((incl₁).lieHom Y) := by
      apply sub_eq_zero.mp
      rw [← map_sub, hY, map_smul, (T.positiveRealScalar_trivial hD).2, smul_zero]
    change f (e (T.lieAction X u + D.adelicScaleLieCharacter C c X • u)) = P.lie X (f (e u))
    rw [hL, map_add, map_smul, heL, D.adelicScaleLieCharacter_eq_matrixFactor C]
    exact R.extendFiniteEquiv_lie χ c hχ hd X (e u)

end CentralSimpleUnitaryData

end Langlands.Shimura
