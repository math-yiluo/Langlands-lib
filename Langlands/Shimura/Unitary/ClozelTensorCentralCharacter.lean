import Langlands.Global.AdelicCanonicalL2CentralCharacter
import Langlands.Global.AdelicL2CommonLevel
import Langlands.Shimura.Unitary.ClozelCMScalarPoints
import Langlands.Shimura.Unitary.ClozelSimilitudeTensorRealization
import Langlands.Shimura.Unitary.ClozelTwistedTensorFactors

/-! # The CM scalar character of the twisted similitude tensor factor -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj TensorProduct NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints RestrictionSplitCentre
open AlgebraInvolution SchemeModel Langlands.Automorphic.PlaceComponent

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A] {r : ℕ} {D : CentralSimpleUnitaryData E F A (r + 1)}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ}

local notation "G" => D.rationalGroupScheme
local notation "Gₐ" => AdelicGroupPoints ℚ G
local notation "Zₐ" => Subgroup.center Gₐ
local notation "S₀" => (Gm (Spec (CommRingCat.of ℚ))).toGrp
local notation "scalar" => AdelicGroupPoints.map ℚ S₀ G (scalarTorus D.rationalBasis D.rationalInvolution)

variable {hG : IsConnectedReductive D.rationalGroupScheme}
  {hU : IsConnectedReductive D.rationalUnitaryGroupScheme}
  {T₀ : Subrepresentation (RestrictionSplitCentre.canonicalL2RightAction ℚ
    D.rationalUnitaryGroupScheme (centralSplitTorusCharacter.{0}) hU)}

variable (Q : D.ClozelSimilitudeTensorRealization C hG hU T₀)
  (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] [Algebra.IsQuadraticExtension ℚ L]
  [Algebra L F]

/-- The central character on the selected closed similitude summand. -/
def ClozelSimilitudeTensorRealization.hilbertCentralCharacter :
    CanonicalL2CentralCharacter (F := ℚ) («G» := G) hG Q.subspace :=
  Classical.choice (nonempty_canonicalL2CentralCharacter (F := ℚ) («G» := G)
    hG Q.subspace Q.irreducible)

/-- The central character after twisting the summand by the multiplier norm. -/
def ClozelSimilitudeTensorRealization.twistedCentralCharacter : Zₐ →ₜ* ℂˣ :=
  Q.hilbertCentralCharacter.character * (D.clozelMultiplierNormTwist Q.exponent).comp
    ⟨(Subgroup.center Gₐ).subtype, continuous_subtype_val⟩

private theorem ClozelSimilitudeTensorRealization.twistedCentralCharacter_principal
    (z : Zₐ) (hz : (z : Gₐ) ∈ AdelicGroupPoints.rationalSubgroup ℚ G) :
    Q.twistedCentralCharacter z = 1 := by
  have hχ := Q.hilbertCentralCharacter.trivial_on_quotient_subgroup z
    (Subgroup.mem_sup_right hz)
  obtain ⟨a, ha⟩ := hz
  change Q.hilbertCentralCharacter.character z * D.clozelMultiplierNormTwist Q.exponent
    (z : Gₐ) = 1
  rw [hχ, ← ha, D.clozelMultiplierNormTwist_rational, mul_one]

/-- Restriction of the twisted central character to the imaginary quadratic scalars. -/
def ClozelSimilitudeTensorRealization.cmCentralCharacter : HeckeCharacter L :=
  D.clozelCMScalarHeckeCharacter L Q.twistedCentralCharacter Q.twistedCentralCharacter_principal

theorem ClozelSimilitudeTensorRealization.cmCentralCharacter_onIdeles (a : Ideles L) :
    (Q.cmCentralCharacter L).onIdeles a = Q.twistedCentralCharacter (D.clozelCMScalarCentreMap L a) :=
  rfl

set_option maxHeartbeats 1500000 in
/-- The restriction on rational scalar adeles is the original parity-normalized
character with its absolute value restored. -/
theorem ClozelSimilitudeTensorRealization.twistedCentralCharacter_rationalScalar
    (z : Zₐ) (s : AdelicGroupPoints ℚ S₀) (hz : (z : Gₐ) = scalar s) :
    Q.twistedCentralCharacter z = clozelScalarHeckeCharacterOnPoints Q.character s := by
  obtain ⟨w, hwV, hw⟩ := (Submodule.ne_bot_iff Q.subspace).mp Q.irreducible.2.1
  have ha := Q.hilbertCentralCharacter.acts z w hwV
  have hb := (D.mem_clozelScalarL2 hG _ w).mp (Q.scalarCharacter hwV) s
  have h : Q.hilbertCentralCharacter.character z =
      clozelUnitaryScalarCharacterOnPoints Q.character s := by
    exact Units.ext (smul_left_injective ℂ hw (ha.symm.trans
      ((congrArg (fun g : Gₐ => canonicalL2RightAction ℚ G centralSplitTorusCharacter hG g w) hz).trans hb)))
  change Q.hilbertCentralCharacter.character z * D.clozelMultiplierNormTwist Q.exponent
    (z : Gₐ) = _
  rw [h, hz]
  exact D.clozelUnitaryScalarCharacterOnPoints_mul_normTwist Q.exponent Q.character Q.norm_character s

set_option maxHeartbeats 1700000 in
/-- A CM scalar idele with trivial infinite component acts on the twisted
finite factor by the restriction of the twisted central character. -/
theorem ClozelSimilitudeTensorRealization.multiplierTwist_finiteAction_cmScalar
    (a : Ideles L) (ha : a.val.1 = 1) (v : Q.factors.finite) :
    (Q.factors.multiplierTwist Q.exponent).finiteAction
      (D.adelicPointsContinuousEquiv (D.clozelCMScalarIdeles L a)).2 v =
        ((Q.cmCentralCharacter L).onIdeles a : ℂ) • v := by
  let g := D.clozelCMScalarIdeles L a
  let z := D.clozelCMScalarCentreMap L a
  let b := (D.adelicPointsContinuousEquiv g).2
  have hg : ofFinite ℚ G (AdelicGroupPoints.finite ℚ G g) = g :=
    ofFinite_finite_of_atPlace_inl (fun w => D.clozelCMScalarIdeles_atInfinite_eq_one L a ha w)
  have hfinite : D.finiteAdelicPointsContinuousEquiv.symm b = AdelicGroupPoints.finite ℚ G g :=
    D.finiteAdelicPointsContinuousEquiv.symm_apply_apply _
  have hgb : ofFinite ℚ G (D.finiteAdelicPointsContinuousEquiv.symm b) = g :=
    (congrArg (ofFinite ℚ G) hfinite).trans hg
  have htwist : D.clozelFiniteMultiplierCharacter Q.exponent b =
      D.clozelMultiplierNormTwist Q.exponent g := by
    change D.clozelMultiplierNormTwist Q.exponent (D.adelicPointsContinuousEquiv.symm (1, b)) = _
    congr 1
    apply D.adelicPointsContinuousEquiv.injective
    rw [ContinuousMulEquiv.apply_symm_apply, ← hg, D.adelicPointsContinuousEquiv_ofFinite]
    rfl
  let F₀ := Q.factors
  let : Nontrivial F₀.archimedean := F₀.archimedeanIrreducible.1
  obtain ⟨x, hx⟩ := exists_ne (0 : F₀.archimedean)
  let W := Q.subspace ⊓ canonicalL2FiniteSubmodule hG Q.adelicCompact
  let Ξ := W.subtype ∘ₗ F₀.realization.toLinearMap
  let j := tensorSlice Ξ x
  have hj : Function.Injective j :=
    tensorSlice_injective (W.subtype_injective.comp F₀.realization.injective) hx
  let w := F₀.realization (x ⊗ₜ[ℂ] v)
  have hact : F₀.finiteAction b v = (Q.hilbertCentralCharacter.character z : ℂ) • v := by
    apply hj
    rw [map_smul]
    change (F₀.realization (x ⊗ₜ[ℂ] F₀.finiteAction b v)).val =
      (Q.hilbertCentralCharacter.character z : ℂ) • w.val
    have ht : (F₀.finiteAction b).lTensor F₀.archimedean (x ⊗ₜ[ℂ] v) =
        x ⊗ₜ[ℂ] F₀.finiteAction b v := rfl
    exact (congrArg (fun t => (F₀.realization t).val) ht).symm.trans
      ((F₀.realization_finite_apply b (x ⊗ₜ[ℂ] v)).trans
        ((congrArg (fun a : Gₐ => canonicalL2BoundedRightAction hG a w.val) hgb).trans
          (Q.hilbertCentralCharacter.acts z w.val w.property.1)))
  change (D.clozelFiniteMultiplierCharacter Q.exponent b : ℂ) • F₀.finiteAction b v =
    ((Q.cmCentralCharacter L).onIdeles a : ℂ) • v
  have hχ : ((Q.cmCentralCharacter L).onIdeles a : ℂ) =
      (D.clozelMultiplierNormTwist Q.exponent g : ℂ) *
        (Q.hilbertCentralCharacter.character z : ℂ) := by
    change ((Q.hilbertCentralCharacter.character z * D.clozelMultiplierNormTwist Q.exponent g :
      ℂˣ) : ℂ) = _
    rw [Units.val_mul, mul_comm]
  calc
    _ = (D.clozelFiniteMultiplierCharacter Q.exponent b : ℂ) •
        ((Q.hilbertCentralCharacter.character z : ℂ) • v) :=
      congrArg ((D.clozelFiniteMultiplierCharacter Q.exponent b : ℂ) • ·) hact
    _ = _ := by rw [smul_smul, htwist, hχ]

/-- A single finite local scalar acts by the corresponding local component. -/
theorem ClozelSimilitudeTensorRealization.multiplierTwist_finiteAction_cmScalar_local
    (u : Langlands.Global.FinitePlace L) (y : (FiniteCompletion L u)ˣ) (v : Q.factors.finite) :
    (Q.factors.multiplierTwist Q.exponent).finiteAction
      (D.adelicPointsContinuousEquiv (D.clozelCMScalarIdeles L (finiteIdeleInclusion L u y))).2 v =
        ((Q.cmCentralCharacter L).finiteComponent u y : ℂ) • v :=
  Q.multiplierTwist_finiteAction_cmScalar L (finiteIdeleInclusion L u y) rfl v

end Langlands.Shimura.CentralSimpleUnitaryData
