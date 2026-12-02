import Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof
import Langlands.Automorphic.GroupSchemePlotSmoothRightCovariance
import Langlands.Automorphic.GroupSchemeCentralCurveAction
import Langlands.Global.AdelicFiniteLeviCenterParameter
import Langlands.Global.AdelicEisensteinTwistGrowth
import Langlands.Global.AdelicEisensteinCentralCovariance
import Langlands.Global.AdelicInducedInnerProductIntegrable
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-! # A monic central equation for a parabolic inducing section -/

noncomputable section


open AlgebraicGeometry CategoryTheory NumberField
open scoped Classical CategoryTheory.MonObj Manifold ContDiff TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.InfiniteAdelicGroupPoints

open GroupScheme Automorphic.GroupSchemeFunctions Langlands.Geometry.Manifold
  Langlands.Algebra.SignedCartanCasimir

variable {F : Type} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine M.X.left] {d e : ℕ}
  (hG : SmoothOfRelativeDimension d G.X.hom) (hM : SmoothOfRelativeDimension e M.X.hom)
  (hcG : AdelicDifferentialCommutator F G hG) (hcM : AdelicDifferentialCommutator F M hM)
  {p : P ⟶ G} (iU : U ⟶ P) (l : M ⟶ P)

local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "M∞" => InfiniteAdelicGroupPoints F M
local notation "U∞" => InfiniteAdelicGroupPoints F U
local notation "R∞" => CommAlgCat.of F (InfiniteAdeleRing F)
local notation "Zg" => AdelicEnvelopingCenter F G hG
local notation "Zm" => AdelicEnvelopingCenter F M hM
local notation "Rg" => plotSmoothCenterAction F G hG hcG
local notation "Rm" => plotSmoothCenterAction F M hM hcM
local notation "jM" => M.affinePointsTarget (l ≫ p) R∞
local notation "jU" => U.affinePointsTarget (iU ≫ p) R∞
local notation "IM" => 𝓘(ℝ, smoothModel F e)

private theorem leviCurve_eigen (c : ℝ → M∞) (κ : ℂ)
    (f : InfinitePlotSmoothFunctions F M) :
    letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F M hM
    letI := smoothLieGroup F M hM
    letI : LieGroup IM (minSmoothness ℝ 3) M∞ := LieGroup.of_le (n := ∞) (by simp)
    ContMDiff 𝓘(ℝ, ℝ) IM ∞ c → c 0 = 1 → (∀ s t, c (s + t) = c s * c t) →
      (∀ m t, f.val (m * c t) = Complex.exp (κ * (t : ℂ)) * f.val m) →
      plotSmoothEnvelopingAction F M hM hcM
        (realGenerator (L := GroupLieAlgebra IM M∞) (mfderiv 𝓘(ℝ, ℝ) IM c 0 1)) f = κ • f := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F M hM
  let := smoothLieGroup F M hM
  let : LieGroup IM (minSmoothness ℝ 3) M∞ := LieGroup.of_le (n := ∞) (by simp)
  intro hSmooth hZero hAdd hChar
  let X : GroupLieAlgebra IM M∞ := mfderiv 𝓘(ℝ, ℝ) IM c 0 1
  change plotSmoothEnvelopingAction F M hM hcM
    (UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X)) f = κ • f
  rw [plotSmoothEnvelopingAction_real_generator]
  apply Subtype.ext
  funext m
  change groupDirectionalValue IM X f.val m = κ * f.val m
  have hF := (isPlotSmooth_iff_contMDiff F M hM f.val).mp f.property
  have hD := hasDerivAt_mul_smoothOneParameter c hSmooth hZero hAdd f.val hF m 0
  rw [hZero, mul_one] at hD
  have hE : HasDerivAt (fun t : ℝ => Complex.exp (κ * (t : ℂ)) * f.val m) (κ * f.val m) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul κ).cexp).mul_const (f.val m))
  exact hD.unique (hE.congr_of_eventuallyEq (Filter.Eventually.of_forall (hChar m)))

/-- A fixed finite parabolic centre map gives a monic differential equation for
all unipotent-invariant smooth sections transforming by an exponential along a
fixed smooth one-parameter subgroup of the Levi centre. -/
def ParabolicCenterMonicEquationStatement : Prop :=
  IsConnectedReductive G → IsConnectedReductive M → IsParabolicSubgroup p →
  LeviSubgroup.IsGeometricUnipotentRadical iU → IsRationalLeviSubgroup l → IsIso (subgroupMultiplication l iU) →
  letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := smoothChartedSpace F M hM
  ∀ c : ℝ → M∞, ContMDiff 𝓘(ℝ, ℝ) IM ∞ c → c 0 = 1 → (∀ s t, c (s + t) = c s * c t) →
    (∀ s m, Commute (c s) m) →
    ∃ (n : ℕ) (z : Fin n → Zg), ∀ (κ : ℂ) (f : InfinitePlotSmoothFunctions F G),
      (∀ u : U∞, ∀ a : G∞, f.val (jU u * a) = f.val a) →
      (∀ t : ℝ, ∀ a : G∞, f.val (jM (c t) * a) = Complex.exp (κ * (t : ℂ)) * f.val a) →
      ∀ a : G∞, κ ^ n * f.val a + (∑ i : Fin n, κ ^ i.val * (Rg (z i) f).val a) = 0

include hcM in
set_option maxHeartbeats 1600000 in
theorem parabolicCenterMonicEquation : ParabolicCenterMonicEquationStatement hG hM hcG (p := p) iU l := by
  classical
  intro hGred hMred hp hU hL hMul
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F M hM
  let := smoothLieGroup F M hM
  let : LieGroup IM (minSmoothness ℝ 3) M∞ := LieGroup.of_le (n := ∞) (by simp)
  intro c hc hc0 hcAdd hcCent
  let X : GroupLieAlgebra IM M∞ := mfderiv 𝓘(ℝ, ℝ) IM c 0 1
  let a : Zm := ⟨realGenerator X, centralCurveEnveloping F M hM hMred c hc hc0 hcCent⟩
  obtain ⟨Pcenter, hFinite, hTransfer⟩ := parabolicLeviCenterRestriction F G P M U p iU l
    hGred hp hU hL hMul hG hM hcG hcM (1 : G∞)
  obtain ⟨n, z, hRelation⟩ := exists_monicRelation_of_finiteCenterMap Pcenter hFinite a
  refine ⟨n, z, fun κ f hfU hfA g => ?_⟩
  let R := G.plotSmoothRightAction R∞ (B := mixedEmbedding.mixedSpace F)
    (RingEquiv.toRingHom (InfiniteAdeleRing.ringEquiv_mixedSpace F))
  let f₀ := R g f
  have hf₀ (u : U∞) (x : G∞) : f₀.val (jU u * x) = f₀.val x := by
    change f.val (jU u * x * g) = f.val (x * g)
    rw [mul_assoc, hfU]
  let restr := infiniteLeviRestriction (q := p) l (1 : G∞)
  let v := restr f₀
  have hv (m : M∞) : v.val m = f.val (jM m * g) := by
    change f.val (jM m * 1 * g) = _
    rw [mul_one]
  have hEigen : Rm a v = κ • v := by
    apply leviCurve_eigen hM hcM c κ v hc hc0 hcAdd
    intro m t
    simp only [hv, (hcCent t m).eq.symm]
    change f.val (jM (c t * m) * g) = _
    rw [show jM (c t * m) = jM (c t) * jM m from map_mul (M.affinePointsTarget (l ≫ p) R∞) _ _,
      mul_assoc, hfA]
  have hPower (i : ℕ) : Rm (a ^ i) v = κ ^ i • v := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, map_mul, Module.End.mul_apply, hEigen, map_smul, ih, smul_smul, pow_succ']
  have hEval (s : Zg) : (Rm (Pcenter s) v).val 1 = (Rg s f).val g := by
    have h := hTransfer f₀ hf₀ s
    change restr (Rg s (R g f)) = Rm (Pcenter s) v at h
    rw [← plotSmoothCenterAction_rightTranslation F G hG hcG hGred g s f] at h
    have he := congrArg (fun w : InfinitePlotSmoothFunctions F M => w.val 1) h.symm
    change (Rm (Pcenter s) v).val 1 = (Rg s f).val (jM 1 * 1 * g) at he
    simpa only [show jM 1 = 1 from map_one (M.affinePointsTarget (l ≫ p) R∞), one_mul] using he
  have h := congrArg (fun b : Zm => (Rm b v).val 1) hRelation
  simp only [map_add, map_sum, map_mul, LinearMap.add_apply, LinearMap.sum_apply,
    Module.End.mul_apply, hPower, map_smul, map_zero, LinearMap.zero_apply,
    Submodule.coe_add, Pi.add_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
    Submodule.coe_zero, Pi.zero_apply] at h
  simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
    hv, show jM 1 = 1 from map_one (M.affinePointsTarget (l ≫ p) R∞),
    one_mul, hEval] using h

section ParameterTwist

open AdelicGroupPoints InducedInnerProductIntegrable

variable [IsAffine P.X.left] [LocallyOfFiniteType M.X.hom] {K : Subgroup (AdelicGroupPoints F G)}
  [IsClosedImmersion p.hom.hom.left] [LocallyOfFiniteType P.X.hom]
  (hK : IsIwasawaCompact p K)

local notation "H" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "cToP" => fun m : M∞ => map F M P l (ofInfinite F M m)

/-- The monic centre relation on every infinite slice of the actual height
twist. Its scalar parameter is the logarithmic value of `λ + ρ_P` on the
chosen split-central ray in the Levi. -/
def ParameterTwistCenterMonicEquationStatement : Prop :=
  have := ‹IsClosedImmersion p.hom.hom.left›;
  IsConnectedReductive G → IsConnectedReductive M → IsParabolicSubgroup p →
  LeviSubgroup.IsGeometricUnipotentRadical iU → IsRationalLeviSubgroup l → IsIso (subgroupMultiplication l iU) →
  letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := smoothChartedSpace F M hM
  ∀ (c : ℝ → M∞) (C : RealCharacterDual F P),
    ContMDiff 𝓘(ℝ, ℝ) IM ∞ c → c 0 = 1 → (∀ s t, c (s + t) = c s * c t) →
    (∀ s m, Commute (c s) m) →
    (∀ t, ofInfinite F M (c t) ∈ RestrictionSplitCentre.canonicalSubgroup F M) →
    (∀ t, characterLog F P (cToP (c t)) = t • C) →
    ∃ (n : ℕ) (z : Fin n → Zg),
      ∀ (φ : H → ℂ) (hSmooth : ∀ b, functionInfiniteSlice F G φ b ∈ InfinitePlotSmoothFunctions F G),
        IsLeftInvariantUnder F G (parabolicUnipotentImage F p iU) φ →
        IsSplitComponentEquivariant p l φ → ∀ (hHeight : hK.HasSmoothHeightPairings hG)
          (lam : ComplexCharacterParameter F P) (b : Hf),
        let f := hK.parameterTwistSlice hG hHeight φ hSmooth lam b
        let κ := complexParameterPairing F P (halfModulusParameter F P + lam) C
        ∀ g : G∞, κ ^ n * f.val g + (∑ i : Fin n, κ ^ i.val * (Rg (z i) f).val g) = 0

include hcM in
set_option maxHeartbeats 1800000 in
theorem parameterTwistCenterMonicEquation :
    ParameterTwistCenterMonicEquationStatement hG hM hcG iU l hK := by
  intro hGred hMred hp hU hL hMul c C hc hc0 hcAdd hcCent hcSplit hLog
  let : IsClosedImmersion iU.hom.hom.left := hU.1.isClosedSubgroup
  let : IsAffine U.X.left := isAffine_of_isAffineHom iU.hom.hom.left
  obtain ⟨n, z, h⟩ := parabolicCenterMonicEquation hG hM hcG hcM (p := p) iU l
    hGred hMred hp hU hL hMul c hc hc0 hcAdd hcCent
  refine ⟨n, z, ?_⟩
  intro φ hSmooth hφU hφA hHeight lam b f κ
  have hf (x : G∞) : f.val x = hK.parameterTwist φ lam (pair F G x b) := rfl
  have hPairU (u : U∞) (x : G∞) : pair F G (jU u * x) b =
      map F U G (iU ≫ p) (ofInfinite F U u) * pair F G x b := by
    rw [map_ofInfinite, ofInfinite_eq_pair, pair_mul, one_mul]
  have hPairM (m : M∞) (x : G∞) : pair F G (jM m * x) b =
      map F P G p (cToP m) * pair F G x b := by
    change _ = map F P G p (map F M P l (ofInfinite F M m)) * pair F G x b
    rw [← map_comp_apply l p, map_ofInfinite, ofInfinite_eq_pair, pair_mul, one_mul]
  refine h κ f (fun u x => ?_) (fun t x => ?_)
  · have hu : map F U G (iU ≫ p) (ofInfinite F U u) ∈ parabolicUnipotentImage F p iU := ⟨_, rfl⟩
    rw [hf, hf, hPairU, IsIwasawaCompact.parameterTwist, IsIwasawaCompact.parameterTwist,
      hφU _ hu, hK.heightPower_unipotent_mul hU.1.isUnipotent]
  · have hP : parameterPower F P (halfModulusParameter F P + lam) (cToP (c t)) =
        Complex.exp (κ * (t : ℂ)) := by
      rw [parameterPower, hLog, map_smul, Complex.real_smul, mul_comm]
    rw [hf, hf, hPairM, IsIwasawaCompact.parameterTwist, IsIwasawaCompact.parameterTwist,
      hφA _ (hcSplit t), hK.heightPower_map_mul, ← hP, parameterPower_add]
    ring

end ParameterTwist

end Langlands.Global.InfiniteAdelicGroupPoints
