import Langlands.Shimura.Unitary.HarrisNormalizedAutomorphicEvaluation
import Langlands.Shimura.Unitary.HarrisAutomorphicChartPointCohomology
import Langlands.Shimura.PEL.HarrisTaylorCMCochainForms

/-! # Forms of relative cochains in the normalized sign frames -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra _root_.CategoryTheory KottwitzReal
  Langlands.Archimedean HarishChandraPair Langlands.Analysis Langlands.Cohomology
  Langlands.QuotientIntegration
open scoped Classical TensorProduct ContDiff Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower E F A]
  [Module.Finite ℚ A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "Gℚ" => (σ).similitudes
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "Gᵘ" => HarrisUnitaryGroup (r + 1) I d
local notation "Gℝ" => (σ).Points ℝ
local notation "Kc" => harrisUnitaryCompact (r + 1) I d
local notation "L" => HarrisUnitaryLieAlgebra (r + 1) I
local notation "Q" => harrisUnitaryStabilizerPair (r + 1) I d
local notation "M" => (I → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
local notation "S" => HarrisUnitaryLieModel (r + 1) I d
local notation "ιL" => harrisUnitaryLieModelInclusion (r + 1) I d
local notation "B" => harrisNegativeBallSet r
local notation "o" => harrisBallOrigin r
local notation "H" => (Fin r → ℂ)
local notation "hB" => isOpen_harrisNegativeBallSet r
local notation "j" => (harrisArchimedeanInvolution (r + 1) I d).unitaryInclusion

private local instance : Fintype I := Fintype.ofFinite I

variable {W : Type} [AddCommGroup W] [Module ℂ W]

/-- Restriction of the real coefficient action along the actual unitary inclusion. -/
abbrev normalizedUnitaryCoefficientRep (τ : Representation ℂ Gℝ W) :
    Representation ℂ Gᵘ W :=
  τ.comp (C.realSimilitudesHomeomorph.symm.toMonoidHom.comp j)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]

/-- Normed coordinates of the coefficients after applying the real sign representative. -/
def normalizedFrameCoordinates (τ : Representation ℂ Gℝ W) (e : W ≃ₗ[ℂ] V)
    (s : D.NormalizedRealSign) : W ≃ₗ[ℂ] V := by
  let t := s.out.val
  let a : W ≃ₗ[ℂ] W :=
    { __ := τ t
      invFun := τ t⁻¹
      left_inv := fun w => by
        change (τ t⁻¹ * τ t) w = w
        rw [← _root_.map_mul, inv_mul_cancel, _root_.map_one]
        rfl
      right_inv := fun w => by
        change (τ t * τ t⁻¹) w = w
        rw [← _root_.map_mul, mul_inv_cancel, _root_.map_one]
        rfl }
  exact a.trans e

variable (χ : positiveRealScalars →* ℂˣ) (U : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints)
  (τ : Representation ℂ (D.rationalInvolution.Points ℝ) W)
  (ξ : HarrisUnitaryLieAlgebra (r + 1) (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ W)

local notation "Aχ" => D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ
local notation "Forms" => fixedVectors (R := ℂ) (V := Aχ)
  (D.automorphicCharacterFiniteAction C (D.positiveRealScalarStabilizer C) χ) U.subgroup
local notation "ρu" => D.normalizedUnitaryCoefficientRep C τ
local notation "ρw" => (ρu).comp (Kc).subtype
local notation "ρT" => (D.harrisLevelUnitaryKAction C U χ).tprod ρw
local notation "πT" => lieTensorRepresentation (D.harrisLevelUnitaryLieAction C U χ) ξ
local notation "Δ(" s "," g ")" => D.normalizedChartLatticeAt C U ((s).out, g)

private local instance : AddCommGroup Aχ := Submodule.addCommGroup _
private local instance : AddCommGroup Forms := Submodule.addCommGroup _
private local instance (Δ : Subgroup Gᵘ) :
    AddCommGroup (harrisUnitarySmoothQuotient (r + 1) I d Δ) :=
  Submodule.addCommGroup _

/-- Restriction of the automorphic factor to the lattice quotient in a sign frame,
tensored with the identity on the coefficients. -/
def normalizedCochainSliceTensor (s : D.NormalizedRealSign) (g : Gf) :
    coefficientIntertwiners ρT πT
      ((harrisUnitarySmoothCompactAction (r + 1) I d (Δ(s,g))).tprod ρw)
      (lieTensorRepresentation (harrisUnitarySmoothLieAction (Δ(s,g))) ξ) :=
  tensorMapCoefficientIntertwiners (D.harrisAutomorphicChartRestrictionAtIntertwiner C U χ (s.out, g))
    (coefficientIntertwinersId ρw ξ)

variable [Module.Finite ℂ W]
variable (e : W ≃ₗ[ℂ] V) (hξ : IsHarrisUnitaryDifferential (D.normalizedUnitaryCoefficientRep C τ) ξ)

local notation "Alt(" q ")" => H [⋀^Fin q]→L[ℝ] V
local notation "Raw(" q ")" => L [⋀^Fin q]→ₗ[ℂ] (Forms ⊗[ℂ] W)
local notation "eFrame(" s ")" => D.normalizedFrameCoordinates τ e s

include C χ U τ ξ hξ in
/-- The form of an alternating map on the ball in one real sign frame and finite slice. -/
def normalizedCochainBallForm (s : D.NormalizedRealSign) (g : Gf) {q : ℕ}
    (a : Raw(q)) : H → Alt(q) :=
  harrisCochainForm (eFrame(s)) hξ
    ((D.normalizedCochainSliceTensor C χ U τ ξ s g).1.compAlternatingMap a)

omit [IsScalarTower ℚ F A] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] in
private theorem normalizedCochainSliceEval (s : D.NormalizedRealSign) (g : Gf) (u : Gᵘ)
    (v : Forms ⊗[ℂ] W) :
    (eFrame(s)) ((harrisUnitaryTensorToInduced hξ
        ((D.normalizedCochainSliceTensor C χ U τ ξ s g).1 v)).val u) =
      e (D.normalizedAutomorphicEval C χ U τ (D.normalizedRealFrame C s u, g) v) := by
  induction v using TensorProduct.inductionOn with
  | tmul f w =>
    change (eFrame(s)) ((harrisUnitaryTensorToInduced hξ
      (D.harrisAutomorphicChartRestrictionAt C χ U (s.out, g) f ⊗ₜ w)).val u) = _
    rw [harrisUnitaryTensorToInduced_tmul, D.harrisAutomorphicChartRestrictionAt_apply,
      D.normalizedAutomorphicEval_tmul]
    have hp : (C.realSimilitudesEquiv D.totallyRealBasis).symm
        (C.realSimilitudesEquiv D.totallyRealBasis s.out.val * j u) =
        D.normalizedRealFrame C s u := by
      rw [_root_.map_mul, MulEquiv.symm_apply_apply]
      rfl
    rw [hp]
    let p : D.AdelicPoints := (D.normalizedRealFrame C s u, g)
    change e (τ s.out.val (f.val.val.val p • τ (C.realSimilitudesHomeomorph.symm (j u)) w)) =
      e (f.val.val.val p • τ p.1 w)
    congr 1
    simp only [p, normalizedRealFrame, _root_.map_mul, Module.End.mul_apply, _root_.map_smul]
  | add v w hv hw =>
    simp only [map_add, Submodule.coe_add, Pi.add_apply] at hv hw ⊢
    rw [hv, hw]

omit [IsScalarTower ℚ F A] [FiniteDimensional ℂ V] in
/-- On the ball, values of the form are evaluations of the alternating map on tangent lifts. -/
theorem normalizedCochainBallForm_apply (s : D.NormalizedRealSign) (g : Gf) {q : ℕ}
    (a : Raw(q)) {x : H} (hx : x ∈ B) (w : Fin q → H) :
    D.normalizedCochainBallForm C χ U τ ξ e hξ s g a x w =
      e (D.normalizedAutomorphicEval C χ U τ
        (D.normalizedRealFrame C s (harrisBallSectionAt I d x), g)
        (a fun i => ιL (harrisBallLift I d (harrisBallInverseFrame I d x (w i))))) := by
  rw [normalizedCochainBallForm, harrisCochainForm_apply _ _ _ hx]
  exact D.normalizedCochainSliceEval C χ U τ ξ e hξ s g _ _

omit [IsScalarTower ℚ F A] [FiniteDimensional ℂ V] in
private theorem normalizedCochainBallForm_of_not_mem (s : D.NormalizedRealSign) (g : Gf) {q : ℕ}
    (a : Raw(q)) {x : H} (hx : x ∉ B) :
    D.normalizedCochainBallForm C χ U τ ξ e hξ s g a x = 0 :=
  harrisCochainForm_of_not_mem _ _ _ hx

omit [IsScalarTower ℚ F A] [FiniteDimensional ℂ V] in
/-- The value of the form of a relative cochain in any unitary tangent frame. -/
theorem normalizedCochainBallForm_frame (s : D.NormalizedRealSign) (g : Gf) {q : ℕ}
    {a : Raw(q)} (ha : a ∈ (Q).cochains ρT πT q) (u : Gᵘ) (Y : Fin q → S) :
    D.normalizedCochainBallForm C χ U τ ξ e hξ s g a (u • o).val
        (fun i => harrisBallFrame u (Y i : M)) =
      e (D.normalizedAutomorphicEval C χ U τ (D.normalizedRealFrame C s u, g)
        (a fun i => ιL (Y i))) := by
  let t := D.normalizedCochainSliceTensor C χ U τ ξ s g
  have ht := mem_coefficientIntertwiners.mp t.2
  rw [normalizedCochainBallForm, harrisCochainForm_frame
    (fun x i hi => by rw [LinearMap.compAlternatingMap_apply, ha.1.1 x i hi, map_zero])
    (fun k hk x => by
      rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply]
      exact (congrArg t.1 (ha.2 ⟨k, hk⟩ x)).trans (ht.1 ⟨k, hk⟩ (a x)))]
  exact D.normalizedCochainSliceEval C χ U τ ξ e hξ s g _ _

omit [IsScalarTower ℚ F A] [FiniteDimensional ℂ V] in
/-- The form in a sign frame only depends on the finite right level class. -/
theorem normalizedCochainBallForm_finite_mul (s : D.NormalizedRealSign) (g : Gf) (k : U.subgroup)
    {q : ℕ} (a : Raw(q)) :
    D.normalizedCochainBallForm C χ U τ ξ e hξ s (g * k.val) a =
      D.normalizedCochainBallForm C χ U τ ξ e hξ s g a := by
  funext x
  by_cases hx : x ∈ B
  · apply ContinuousAlternatingMap.ext
    intro w
    rw [D.normalizedCochainBallForm_apply C χ U τ ξ e hξ _ _ _ hx,
      D.normalizedCochainBallForm_apply C χ U τ ξ e hξ _ _ _ hx,
      D.normalizedAutomorphicEval_finite_mul C χ U τ
        (D.normalizedRealFrame C s (harrisBallSectionAt I d x), g) k]
  · rw [D.normalizedCochainBallForm_of_not_mem C χ U τ ξ e hξ _ _ _ hx,
      D.normalizedCochainBallForm_of_not_mem C χ U τ ξ e hξ _ _ _ hx]

/-- The rational coefficient action in normed coordinates. -/
def normalizedRationalCoefficientRep (τ : Representation ℂ Gℝ W) (e : W ≃ₗ[ℂ] V) :
    Representation ℂ Gℚ V :=
  e.conjRingEquiv.toMonoidHom.comp (τ.comp ((σ).diagonalPoints ℝ))

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] [Module.Finite ℚ A]
  [Module.Finite ℂ W]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] in
/-- The rational action is evaluation on the real diagonal conjugated by the coordinate map. -/
theorem normalizedRationalCoefficientRep_apply (γ : Gℚ) (v : V) :
    D.normalizedRationalCoefficientRep τ e γ v =
      e (τ ((σ).diagonalPoints ℝ γ) (e.symm v)) := rfl

local notation "τn" => D.normalizedRationalCoefficientRep τ e
local notation "τprod" => (τn).comp (MonoidHom.snd Gᵘ Gℚ)

variable (hτ : ∀ (a : positiveRealScalars) (w : W),
  τ (scalarPoint D.rationalInvolution a.val) w = (χ a : ℂ)⁻¹ • w)

omit [IsScalarTower ℚ F A] in
include hτ in
/-- A relative cochain gives a form equivariant under rational transport of sign frames. -/
theorem normalizedCochainBallForm_transport (γ : Gℚ) (s : D.NormalizedRealSign) (g : Gf)
    {q : ℕ} {a : Raw(q)} (ha : a ∈ (Q).cochains ρT πT q) :
    formAction (τprod) B (fun b => harrisBallMap b.1)
        (D.normalizedRealTransition C (D.normalizedRationalDiagonal γ).1 s, γ)
        (D.normalizedCochainBallForm C χ U τ ξ e hξ s g a) =
      D.normalizedCochainBallForm C χ U τ ξ e hξ ((D.normalizedRationalDiagonal γ).1 • s)
        ((σ).finiteAdelicDiagonal γ * g) a := by
  let t := D.normalizedRealTransition C (D.normalizedRationalDiagonal γ).1 s
  let σ₀ : Representation ℂ (Gᵘ × Gℚ) V := τprod
  funext x
  by_cases hx : x ∈ B
  · apply ContinuousAlternatingMap.ext
    intro w
    obtain ⟨u₀, Y, hu₀, hY⟩ := @exists_harrisBallFrame_eq r I _ _ d q x hx w
    let u := t⁻¹ * u₀
    have hu : t * u = u₀ := mul_inv_cancel_left _ _
    rw [← hu₀, ← hY, ← hu]
    rw [formAction_apply_of_mem σ₀ _ _ ((t * u) • o).property]
    change (τn) γ (D.normalizedCochainBallForm C χ U τ ξ e hξ s g a
        (harrisBallMap t⁻¹ ((t * u) • o).val)
        (fun i => fderiv ℝ (harrisBallMap t⁻¹) ((t * u) • o).val
          (harrisBallFrame (t * u) (Y i : M)))) = _
    have hx' : harrisBallMap t⁻¹ ((t * u) • o).val = (u • o).val := by
      rw [harrisBallMap_val, ← mul_smul, inv_mul_cancel_left]
    have hw : (fun i => fderiv ℝ (harrisBallMap t⁻¹) ((t * u) • o).val
        (harrisBallFrame (t * u) (Y i : M))) = fun i => harrisBallFrame u (Y i : M) := by
      funext i
      rw [← harrisBallFrame_mul, inv_mul_cancel_left]
    rw [hx', hw, D.normalizedCochainBallForm_frame C χ U τ ξ e hξ _ _ ha,
      D.normalizedCochainBallForm_frame C χ U τ ξ e hξ _ _ ha]
    rw [D.normalizedRationalCoefficientRep_apply, LinearEquiv.symm_apply_apply]
    exact congrArg e (LinearMap.congr_fun
      (D.normalizedAutomorphicEval_transition C χ U τ hτ γ s u g).symm _)
  · rw [formAction_of_not_mem σ₀ _ _ hx,
      D.normalizedCochainBallForm_of_not_mem C χ U τ ξ e hξ _ _ _ hx]

private def normalizedCochainSliceForms (s : D.NormalizedRealSign) (g : Gf) (q : ℕ) :
    Raw(q) →ₗ[ℂ] smoothSections B (Alt(q)) where
  toFun a := ⟨D.normalizedCochainBallForm C χ U τ ξ e hξ s g a,
    harrisCochainForm_mem_smoothSections _⟩
  map_add' a b := by
    apply Subtype.ext
    funext x
    change D.normalizedCochainBallForm C χ U τ ξ e hξ s g (a + b) x =
      D.normalizedCochainBallForm C χ U τ ξ e hξ s g a x +
        D.normalizedCochainBallForm C χ U τ ξ e hξ s g b x
    by_cases hx : x ∈ B
    · apply ContinuousAlternatingMap.ext
      intro w
      simp only [ContinuousAlternatingMap.add_apply,
        D.normalizedCochainBallForm_apply C χ U τ ξ e hξ s g _ hx,
        add_apply, map_add]
    · simp only [D.normalizedCochainBallForm_of_not_mem C χ U τ ξ e hξ s g _ hx, add_zero]
  map_smul' c a := by
    apply Subtype.ext
    funext x
    change D.normalizedCochainBallForm C χ U τ ξ e hξ s g (c • a) x =
      c • D.normalizedCochainBallForm C χ U τ ξ e hξ s g a x
    by_cases hx : x ∈ B
    · apply ContinuousAlternatingMap.ext
      intro w
      simp only [ContinuousAlternatingMap.smul_apply,
        D.normalizedCochainBallForm_apply C χ U τ ξ e hξ s g _ hx,
        smul_apply, map_smul]
    · simp only [D.normalizedCochainBallForm_of_not_mem C χ U τ ξ e hξ s g _ hx, smul_zero]

/-- Slice forms descend along the finite right quotient to a family of ball forms. -/
def normalizedCochainBallSections (q : ℕ) :
    Raw(q) →ₗ[ℂ] (D.NormalizedLevelSet U → smoothSections B (Alt(q))) :=
  LinearMap.pi fun p => Quotient.liftOn' p.2
    (fun g => D.normalizedCochainSliceForms C χ U τ ξ e hξ p.1 g q)
    (fun g g' hg => by
      let k : U.subgroup := ⟨g⁻¹ * g', QuotientGroup.leftRel_apply.mp hg⟩
      have hk : g * k.val = g' := mul_inv_cancel_left _ _
      rw [← hk]
      apply LinearMap.ext
      intro a
      apply Subtype.ext
      exact (D.normalizedCochainBallForm_finite_mul C χ U τ ξ e hξ p.1 g k a).symm)

omit [IsScalarTower ℚ F A] in
/-- At a finite representative the descended section is the original slice form. -/
theorem normalizedCochainBallSections_apply_mk (s : D.NormalizedRealSign) (g : Gf) {q : ℕ}
    (a : Raw(q)) :
    (D.normalizedCochainBallSections C χ U τ ξ e hξ q a (s, g)).val =
      D.normalizedCochainBallForm C χ U τ ξ e hξ s g a := rfl

omit [IsScalarTower ℚ F A] in
include hτ in
private theorem normalizedCochainBallSections_transport (γ : Gℚ) (p : D.NormalizedLevelSet U)
    {q : ℕ} {a : Raw(q)} (ha : a ∈ (Q).cochains ρT πT q) :
    (D.normalizedFormTransport C U τn q).map γ p
        (D.normalizedCochainBallSections C χ U τ ξ e hξ q a p) =
      D.normalizedCochainBallSections C χ U τ ξ e hξ q a (γ • p) := by
  obtain ⟨s, x⟩ := p
  induction x using QuotientGroup.induction_on
  rename_i g
  apply Subtype.ext
  change formAction (τprod) B (fun b => harrisBallMap b.1)
      (D.normalizedRealTransition C (D.normalizedRationalDiagonal γ).1 s, γ)
      (D.normalizedCochainBallForm C χ U τ ξ e hξ s g a) =
    D.normalizedCochainBallForm C χ U τ ξ e hξ ((D.normalizedRationalDiagonal γ).1 • s)
      ((σ).finiteAdelicDiagonal γ * g) a
  exact D.normalizedCochainBallForm_transport C χ U τ ξ e hξ hτ γ s g ha

include hτ in
/-- The normalized sections attached to a relative cochain are rationally invariant. -/
def normalizedInvariantCochainForms (q : ℕ) :
    (Q).cochains ρT πT q →ₗ[ℂ] (D.normalizedFormTransport C U τn q).sections.ρ.invariants :=
  ((D.normalizedCochainBallSections C χ U τ ξ e hξ q).comp ((Q).cochains ρT πT q).subtype).codRestrict _
    (fun a γ => by
      funext p
      let t := D.normalizedFormTransport C U τn q
      let b := D.normalizedCochainBallSections C χ U τ ξ e hξ q a.val
      change (t.sections.ρ γ b : D.NormalizedLevelSet U → smoothSections B (Alt(q))) p = b p
      rw [t.sections_apply]
      simpa only [smul_inv_smul] using
        D.normalizedCochainBallSections_transport C χ U τ ξ e hξ hτ γ (γ⁻¹ • p) a.property)

omit [IsScalarTower ℚ F A] in
/-- On a finite slice, the exterior derivative corresponds to the relative Lie differential. -/
theorem normalizedCochainBallForm_derivative (s : D.NormalizedRealSign) (g : Gf) {q : ℕ}
    {a : Raw(q)} {b : Raw(q + 1)}
    (ha : a ∈ (Q).cochains ρT πT q) (hb : b ∈ (Q).cochains ρT πT (q + 1))
    (hd : chevalleyEilenbergDifferential πT q a = ⇑b) :
    formDerivative (U := B) (D.normalizedCochainBallForm C χ U τ ξ e hξ s g a) =
      D.normalizedCochainBallForm C χ U τ ξ e hξ s g b := by
  let t := D.normalizedCochainSliceTensor C χ U τ ξ s g
  let ρs : Representation ℂ Kc (↥(harrisUnitarySmoothQuotient (r + 1) I d (Δ(s,g))) ⊗[ℂ] W) :=
    (harrisUnitarySmoothCompactAction (r + 1) I d (Δ(s,g))).tprod ρw
  let πs : L →ₗ⁅ℂ⁆ Module.End ℂ (↥(harrisUnitarySmoothQuotient (r + 1) I d (Δ(s,g))) ⊗[ℂ] W) :=
    lieTensorRepresentation (harrisUnitarySmoothLieAction (Δ(s,g))) ξ
  have haSlice : t.1.compAlternatingMap a ∈ (Q).cochains ρs πs q :=
    (Q).compAlternatingMap_mem_cochains t q ha
  have hbSlice : t.1.compAlternatingMap b ∈ (Q).cochains ρs πs (q + 1) :=
    (Q).compAlternatingMap_mem_cochains t (q + 1) hb
  have hdiff : chevalleyEilenbergDifferential πs q
      (t.1.compAlternatingMap a) = ⇑(t.1.compAlternatingMap b) := by
    funext y
    exact (HarishChandraPair.chevalleyEilenbergDifferential_compAlternatingMap t q a y).trans
      (congrArg t.1 (congrFun hd y))
  funext x
  by_cases hx : x ∈ B
  · rw [formDerivative, Set.indicator_of_mem hx]
    change extDeriv (harrisCochainForm (Δ := Δ(s,g)) (eFrame(s)) hξ
        (t.1.compAlternatingMap a)) x =
      harrisCochainForm (Δ := Δ(s,g)) (eFrame(s)) hξ (t.1.compAlternatingMap b) x
    exact extDeriv_harrisCochainForm (Δ(s,g)) ρu (eFrame(s)) (ξ := ξ) hξ
      (c := t.1.compAlternatingMap a) (c' := t.1.compAlternatingMap b) haSlice hbSlice hdiff hx
  · rw [formDerivative, Set.indicator_of_notMem hx,
      D.normalizedCochainBallForm_of_not_mem C χ U τ ξ e hξ _ _ _ hx]

omit [IsScalarTower ℚ F A] in
/-- The exterior derivative on normalized sections is computed pointwise by the relative
Lie differential. -/
theorem normalizedCochainBallSections_derivative (p : D.NormalizedLevelSet U) {q : ℕ}
    {a : Raw(q)} {b : Raw(q + 1)}
    (ha : a ∈ (Q).cochains ρT πT q) (hb : b ∈ (Q).cochains ρT πT (q + 1))
    (hd : chevalleyEilenbergDifferential πT q a = ⇑b) :
    formDerivative (U := B) ((D.normalizedCochainBallSections C χ U τ ξ e hξ q a p).val) =
      (D.normalizedCochainBallSections C χ U τ ξ e hξ (q + 1) b p).val := by
  obtain ⟨s, x⟩ := p
  induction x using QuotientGroup.induction_on
  rename_i g
  exact D.normalizedCochainBallForm_derivative C χ U τ ξ e hξ s g ha hb hd

end Langlands.Shimura.CentralSimpleUnitaryData
