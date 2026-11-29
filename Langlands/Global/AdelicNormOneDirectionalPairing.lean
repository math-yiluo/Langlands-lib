import Langlands.Global.AdelicNormOnePairingIntegrationByParts
import Langlands.Global.AdelicNormOneTangentFlow
import Langlands.Automorphic.GroupSchemeCentralCurveAction

/-! # Adjointness of actual archimedean derivatives on the norm-one quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj Manifold ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme Langlands.Geometry.Manifold InfiniteAdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "Q" => NormOneRationalQuotient F G
local notation "Γ" => rationalNormOneSubgroup F G
local notation "nu" => normOneRationalQuotientHaarMeasure F G
local notation "S" => FinitePlotSmoothRationalFunctions F G

/-- A smooth rational-invariant adelic function evaluated on the norm-one quotient followed
by a fixed right translation in the full rational quotient. -/
def normOnePairingSlice (a : A) : S →ₗ[ℂ] (Q → ℂ) where
  toFun f := fun q => (rationalQuotientFunctionEquiv F G ℂ).symm
    ⟨evaluate F G f.val, f.val.val.property⟩
    (LeftCosetSpace.rightTranslate (rationalSubgroup F G) a (normOneQuotientInclusion F G q))
  map_add' f g := by
    funext q
    induction q using Quotient.inductionOn
    rfl
  map_smul' z f := by
    funext q
    induction q using Quotient.inductionOn
    rfl

omit [LocallyOfFiniteType G.X.hom] in
@[simp] theorem normOnePairingSlice_mk (a : A) (f : S) (y : H) :
    normOnePairingSlice a f (LeftCosetSpace.mk Γ y) = evaluate F G f.val ((y : A) * a) := rfl

/-- An actual archimedean differential in a norm-one direction is skew-adjoint in the
norm-one pairing at every fixed central shift, given integrability of the three products. -/
def NormOneDirectionalPairingStatement : Prop :=
  IsConnectedReductive G → ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom), IsClosedSubgroup rho →
    ∀ (X : smoothModel F d), (∀ χ, infiniteCharacterLogDifferential F G hsmooth χ X = 0) →
    ∀ (a : Subgroup.center A) (f g : S),
    let p := normOnePairingSlice a.val
    let D := finitePlotSmoothDifferentialAction F G hsmooth X
    Integrable (fun q => p f q * star (p g q)) nu →
    Integrable (fun q => p (D f) q * star (p g q)) nu →
    Integrable (fun q => p f q * star (p (D g) q)) nu →
    (∫ q, p (D f) q * star (p g q) ∂nu) = -(∫ q, p f q * star (p (D g) q) ∂nu)

theorem normOneDirectionalPairing : NormOneDirectionalPairingStatement (F := F) (G := G) := by
  intro hG N d rho hsmooth hρ X hX a f g p D hf hDf hDg
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let I := 𝓘(ℝ, smoothModel F d)
  obtain ⟨c, hc, hc0, hcAdd, hcX, hcN⟩ := normOneTangentFlow F G rho hsmooth hρ X hX
  let cOne (t : ℝ) : H := ⟨ofInfinite F G (c t), hcN t⟩
  have hcOne : Continuous cOne :=
    ((ofInfinite F G).continuous.comp hc.continuous).subtype_mk _
  let R (t : ℝ) := LeftCosetSpace.rightTranslate Γ (cOne t)
  have hDeriv (v : S) (q : Q) (t : ℝ) :
      HasDerivAt (fun s => p v (R s q)) (p (D v) (R t q)) t := by
    obtain ⟨y, rfl⟩ := LeftCosetSpace.mk_surjective Γ q
    let w : A := (y : A) * a.val
    let b := finite F G w
    let z := infinite F G w
    have hpoint (s : ℝ) : ((y : A) * ofInfinite F G (c s)) * a.val = pair F G (z * c s) b := by
      have ha : Commute a.val (ofInfinite F G (c s)) :=
        (Subgroup.mem_center_iff.mp a.property _).symm
      calc
        _ = w * ofInfinite F G (c s) := by rw [mul_assoc, ← ha.eq, ← mul_assoc]
        _ = pair F G z b * pair F G (c s) 1 := by rw [pair_projections, ← ofInfinite_eq_pair]
        _ = _ := by rw [pair_mul, mul_one]
    have hEval (v' : S) (s : ℝ) : p v' (R s (LeftCosetSpace.mk Γ y)) =
        evaluate F G v'.val (pair F G (z * c s) b) := by
      change p v' (LeftCosetSpace.mk Γ (y * cOne s)) = _
      rw [show p = normOnePairingSlice a.val from rfl, normOnePairingSlice_mk]
      exact congrArg (evaluate F G v'.val) (hpoint s)
    let vSlice := finitePlotSmoothSlice F G b v
    have hv : ContMDiff I 𝓘(ℝ, ℂ) ∞ vSlice.val :=
      (isPlotSmooth_iff_contMDiff F G hsmooth _).mp vSlice.property
    have h0 := hasDerivAt_mul_smoothOneParameter c hc hc0 hcAdd vSlice.val hv z t
    have hX' : (mfderiv 𝓘(ℝ, ℝ) I c 0 (1 : ℝ) : GroupLieAlgebra I (InfiniteAdelicGroupPoints F G)) = X := hcX
    rw [hX'] at h0
    simp_rw [hEval]
    rw [show D = finitePlotSmoothDifferentialAction F G hsmooth X from rfl,
      evaluate_finitePlotSmoothDifferentialAction]
    exact h0
  exact normOnePairingIntegrationByParts hG cOne hcOne (p f) (p g) (p (D f)) (p (D g))
    hf hDf hDg (hDeriv f) (hDeriv g)

end Langlands.Global.AdelicGroupPoints
