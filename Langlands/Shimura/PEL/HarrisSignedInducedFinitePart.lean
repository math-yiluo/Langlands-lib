import Langlands.Shimura.PEL.HarrisSignedInducedAction
import Langlands.Shimura.PEL.HarrisInducedFiniteVectors
import Langlands.Shimura.PEL.HarrisKottwitzNormOneHilbert

/-! # The finite part of the rank-two induced action

See the paired Markdown.
-/

noncomputable section

open Algebra NumberField Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open scoped Classical Matrix

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem isGKModule_of_placeReindex {n : ℕ} {I J V : Type*} {d : I} (e : I ≃ J)
    [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (harrisUnitaryCompact n J (e d)) V}
    {ξ : HarrisUnitaryLieAlgebra n J →ₗ⁅ℂ⁆ Module.End ℂ V}
    (h : (harrisUnitaryStabilizerPair n J (e d)).IsGKModule ρ ξ) :
    (harrisUnitaryStabilizerPair n I d).IsGKModule
      (ρ.comp (harrisUnitaryCompactPlaceReindex e).toMonoidHom)
      (ξ.comp (harrisUnitaryLiePlaceReindex e).toLieHom) := by
  let eK := harrisUnitaryCompactPlaceReindex (n := n) (d := d) e
  let eL := harrisUnitaryLiePlaceReindex (n := n) e
  refine ⟨fun x => ?_, fun x ℓ => (h.2.1 x ℓ).comp eK.continuous, ?_, ?_⟩
  · have hspan : FiniteVectors.orbitSpan (ρ.comp eK.toMonoidHom) x =
        FiniteVectors.orbitSpan ρ x := by
      unfold FiniteVectors.orbitSpan
      congr 1
      exact eK.surjective.range_comp (fun k => ρ k x)
    change Module.Finite ℂ (FiniteVectors.orbitSpan (ρ.comp eK.toMonoidHom) x)
    rw [hspan]
    exact h.1 x
  · intro γ X hγ x ℓ
    apply h.2.2.1 (fun t => eK (γ t)) (eL X) ?_ x ℓ
    change IsHarrisUnitaryTangent (fun t => (γ t).val) X at hγ
    change IsHarrisUnitaryTangent (fun t => (eK (γ t)).val) (eL X)
    have h₀ : γ 0 = 1 := Subtype.ext hγ.1
    refine ⟨?_, fun j a b => hγ.2 (e.symm j) a b⟩
    change (eK (γ 0)).val = 1
    rw [h₀, _root_.map_one]
    rfl
  · intro k X x
    have ha := harrisUnitaryLiePlaceReindex_adjoint e k.val X
    change eL ((harrisUnitaryStabilizerPair n I d).ad k X) =
      (harrisUnitaryStabilizerPair n J (e d)).ad (eK k) (eL X) at ha
    change ρ (eK k) (ξ (eL X) x) =
      ξ (eL ((harrisUnitaryStabilizerPair n I d).ad k X)) (ρ (eK k) x)
    rw [ha]
    exact h.2.2.2 _ _ _

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A 2)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution 2 Φ)
  (hplace : ∀ i : E →+* ℝ, i = C.distinguished)
  {J : Type} [Fintype J] (eI : (E →+* ℝ) ≃ J)
  (wt : Fin 2 → ℤ) (hwt : Antitone wt)
  (ew : {i : J // i ≠ eI C.distinguished} → Fin 2 → ℕ)
  (cw : {i : J // i ≠ eI C.distinguished} → ℤ)

local notation "I" => E →+* ℝ
local notation "σ" => D.rationalInvolution
local notation "Kc" => harrisUnitaryCompact 2 I C.distinguished
local notation "Ku" => harrisUnitaryCompact 2 J (eI C.distinguished)
local notation "U" => HarrisUnitaryGroup 2 J (eI C.distinguished)
local notation "L₁" => HarrisUnitaryLieAlgebra 2 I
local notation "L₂" => HarrisUnitaryLieAlgebra 2 J
local notation "Pc" => harrisUnitaryStabilizerPair 2 I C.distinguished
local notation "𝔲₀" => (((σ).baseChange ℝ).lieMultiplierHom D.injective_algebraMap_real).ker
local notation "eK" => harrisUnitaryCompactPlaceReindex (n := 2) (d := C.distinguished) eI
local notation "eL" => harrisUnitaryLiePlaceReindex (n := 2) eI
local notation "δ" => harrisSinglePlace_reindex D C hplace eI
local notation "s" => harrisExchangeSimilitude δ
local notation "hs" => harrisExchangeSimilitude_mul_star δ
local notation "η" => harrisNormOneUnitaryChart D C eI
local notation "θ" => harrisUnitaryConj s
local notation "V" => HarrisCompactTensorSpace wt hwt ew
local notation "Ψ" => PiLp 2 (fun _ : Fin 2 => V)
local notation "T" => harrisCompactTensorDiscreteSeries (m := 0) wt hwt (d := eI C.distinguished) ew cw
local notation "δT" => harrisCompactTensorLie (m := 0) wt hwt (d := eI C.distinguished) ew cw
local notation "R" => harrisSignedInducedAction D C hplace eI wt hwt ew cw
local notation "ρ" => harrisNormOneCompactAction D C R
local notation "κ" => (linearRepresentation T).comp (Ku).subtype
local notation "S" => (FiniteVectors.subrepresentation (κ)).toSubmodule
local notation "P" => (FiniteVectors.subrepresentation (ρ)).toSubmodule

omit [Fintype J] in
private def harrisSignedCompactExchange : Ku ≃ₜ* Ku where
  toFun := harrisUnitaryCompactConj s hs
  invFun := harrisUnitaryCompactConj s hs
  left_inv k := Subtype.ext (harrisUnitaryConj_harrisExchangeSimilitude_involutive δ k.val)
  right_inv k := Subtype.ext (harrisUnitaryConj_harrisExchangeSimilitude_involutive δ k.val)
  map_mul' := map_mul (harrisUnitaryCompactConj s hs)
  continuous_toFun := continuous_harrisUnitaryCompactConj s hs
  continuous_invFun := continuous_harrisUnitaryCompactConj s hs

omit [Fintype J] in
private def harrisSignedCompactChart (i : Fin 2) : Kc ≃ₜ* Ku :=
  ![eK, (eK).trans (harrisSignedCompactExchange D C hplace eI)] i

omit [Fintype J] in
private def harrisSignedLieChart (i : Fin 2) : L₁ →ₗ⁅ℂ⁆ L₂ :=
  ![(eL).toLieHom, (harrisUnitaryLieConj s).comp (eL).toLieHom] i

local notation "α" => harrisSignedCompactChart D C hplace eI
local notation "β" => harrisSignedLieChart D C hplace eI

private def harrisSignedCoordinateAction (i : Fin 2) : Representation ℂ Kc V :=
  (κ).comp (α i).toMonoidHom

local notation "τ" => harrisSignedCoordinateAction D C hplace eI wt hwt ew cw
local notation "Sᵢ" i:max => (FiniteVectors.subrepresentation (τ i)).toSubmodule

private theorem harrisSignedCompact_action (k : Kc) (x : Ψ) (i : Fin 2) :
    ρ k x i = τ i k (x i) := by
  have h := harrisSignedInducedAction_of_unitary D C hplace eI wt hwt ew cw
    (harrisNormOneUnitaryCompactHom D C k) x
  rw [harrisNormOneUnitaryChart_compact D C eI k] at h
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · exact congrArg (fun y : Ψ => y 0) h
  · exact congrArg (fun y : Ψ => y 1) h

local notation "hcoord" => harrisSignedCompact_action D C hplace eI wt hwt ew cw

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
private theorem harrisSignedFinite_eq (i : Fin 2) : Sᵢ i = S := by
  ext x
  change FiniteVectors.IsFiniteVector (τ i) x ↔ FiniteVectors.IsFiniteVector (κ) x
  have he : FiniteVectors.orbitSpan (τ i) x = FiniteVectors.orbitSpan (κ) x := by
    unfold FiniteVectors.orbitSpan
    congr 1
    exact (α i).surjective.range_comp (fun k => κ k x)
  unfold FiniteVectors.IsFiniteVector
  rw [he]

private def harrisSignedCoordinateFiniteEquiv (i : Fin 2) : Sᵢ i ≃ₗ[ℂ] S :=
  LinearEquiv.ofEq _ _ (harrisSignedFinite_eq D C hplace eI wt hwt ew cw i)

local notation "eS" => harrisSignedCoordinateFiniteEquiv D C hplace eI wt hwt ew cw
local notation "ep" => finiteVectorsPiLpEquiv hcoord

private def harrisSignedCoordinateLie (i : Fin 2) : L₁ →ₗ⁅ℂ⁆ Module.End ℂ (Sᵢ i) :=
  (eS i).symm.lieConj.toLieHom.comp ((δT).comp (β i))

local notation "ξ₀" => harrisSignedCoordinateLie D C hplace eI wt hwt ew cw

/-- The Lie action on the compact-finite part of the signed induced representation. -/
def harrisSignedInducedLie : L₁ →ₗ⁅ℂ⁆ Module.End ℂ P :=
  finiteVectorsPiLpLie hcoord ξ₀

local notation "ξ" => harrisSignedInducedLie D C hplace eI wt hwt ew cw

set_option maxHeartbeats 1600000 in
omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
private theorem isGKModule_harrisSignedCoordinateLie (i : Fin 2) :
    (Pc).IsGKModule (FiniteVectors.representation (τ i)) (ξ₀ i) := by
  have hg (j : Fin 2) : (Pc).IsGKModule
      ((FiniteVectors.representation (κ)).comp (α j).toMonoidHom) ((δT).comp (β j)) := by
    have h := isGKModule_harrisCompactTensorDiscreteSeries wt hwt (d := eI C.distinguished) ew cw
    revert j
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · exact isGKModule_of_placeReindex (d := C.distinguished) eI h
    · let cK := harrisUnitaryCompactConj s hs
      let cL := harrisUnitaryLieConj s
      have hc : (harrisUnitaryStabilizerPair 2 J (eI C.distinguished)).IsGKModule
          ((FiniteVectors.representation (κ)).comp cK) ((δT).comp cL) :=
        isGKModule_comp_harrisUnitaryConj s hs h
      have hr := isGKModule_of_placeReindex (d := C.distinguished) eI hc
      have hK : (((FiniteVectors.representation (κ)).comp cK).comp (eK).toMonoidHom) =
          (FiniteVectors.representation (κ)).comp (α 1).toMonoidHom := by
        ext k x
        rfl
      have hL : ((δT).comp cL).comp (eL).toLieHom = (δT).comp (β 1) := by
        ext X x
        rfl
      exact (congrArg₂
        (fun (k : Representation ℂ Kc S) (l : L₁ →ₗ⁅ℂ⁆ Module.End ℂ S) =>
          (Pc).IsGKModule k l) hK hL).mp hr
  exact isGKModule_of_equiv (eS i) (fun _ _ => Subtype.ext rfl) (hg i)

theorem isGKModule_harrisSignedInducedLie : (Pc).IsGKModule (FiniteVectors.representation (ρ)) ξ :=
  isGKModule_finiteVectorsPiLpLie hcoord ξ₀
    (isGKModule_harrisSignedCoordinateLie D C hplace eI wt hwt ew cw)

theorem isAdmissibleGKModule_harrisSignedInducedAction : IsAdmissibleGKModule (ρ) := by
  apply isAdmissibleGKModule_piLp hcoord
  intro i m π hπ
  let a := α i
  let π' := π.comp a.symm.toMonoidHom
  have hπ' : Continuous π' := hπ.comp a.symm.continuous
  have h := isAdmissible_harrisCompactTensorDiscreteSeries wt hwt (d := eI C.distinguished) ew cw
    m π' hπ'
  have he : gkIntertwiners (τ i) m π = intertwiners T Ku m π' := by
    ext B
    constructor
    · intro hB k y
      have hh := hB (a.symm k) y
      change B (π (a.symm k) *ᵥ y) = T (a (a.symm k)).val (B y) at hh
      rw [a.apply_symm_apply] at hh
      exact hh
    · intro hB k y
      have hh := hB (a k) y
      change B (π (a.symm (a k)) *ᵥ y) = T (a k).val (B y) at hh
      rw [a.symm_apply_apply] at hh
      exact hh
  rw [he]
  exact h

set_option maxHeartbeats 1600000 in
/-- Along norm-one exponential curves the Lie action is the strong derivative of the
signed induced action on compact-finite vectors. -/
theorem hasDerivAt_harrisSignedInducedAction (X : 𝔲₀) (x : P) :
    HasDerivAt (fun t : ℝ => R (normOnePointsExp D C (t • X)) (x : Ψ))
      (ξ (harrisNormOneLieDirection D C X) x : Ψ) 0 := by
  let Y := harrisNormOneLieDirection D C X
  let γ := harrisUnitaryExpCurve (eL Y) (reindexedNormOneLieDirection_mem_realForm D C eI X)
  have hγ : IsHarrisUnitaryTangent γ (eL Y) := isHarrisUnitaryTangent_expCurve _ _
  let vi (i : Fin 2) : S := eS i (ep x i)
  have hξ (i : Fin 2) : (ξ Y x).val i = (δT (β i Y) (vi i) : V) :=
    finiteVectorsPiLpLie_apply hcoord ξ₀ Y x i
  have hact (t : ℝ) : R (normOnePointsExp D C (t • X)) (x : Ψ) =
      WithLp.toLp 2 ![T (γ t) (x.val 0), T (θ (γ t)) (x.val 1)] := by
    have he := harrisSignedInducedAction_of_unitary D C hplace eI wt hwt ew cw
      (normOneUnitaryPointsExp D C (t • X)) (x : Ψ)
    exact he.trans (congrArg
      (fun g : U => WithLp.toLp 2 ![T g (x.val 0), T (θ g) (x.val 1)])
      (harrisNormOneUnitaryChart_pointsExp D C eI X t))
  have hcoordDeriv : ∀ i : Fin 2,
      HasDerivAt (fun t : ℝ => R (normOnePointsExp D C (t • X)) (x : Ψ) i)
        ((ξ Y x).val i) 0 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have hfun : (fun t : ℝ => R (normOnePointsExp D C (t • X)) (x : Ψ) 0) =
          fun t => T (γ t) (vi 0 : V) := funext fun t => congrArg (fun y : Ψ => y 0) (hact t)
      rw [hfun]
      exact (hasDerivAt_harrisCompactTensorDiscreteSeries wt hwt ew cw hγ (vi 0)).congr_deriv
        (hξ 0).symm
    · have hfun : (fun t : ℝ => R (normOnePointsExp D C (t • X)) (x : Ψ) 1) =
          fun t => T (θ (γ t)) (vi 1 : V) := funext fun t => congrArg (fun y : Ψ => y 1) (hact t)
      have hθγ := isHarrisUnitaryTangent_harrisUnitaryConj s hγ
      rw [hfun]
      exact (hasDerivAt_harrisCompactTensorDiscreteSeries wt hwt ew cw hθγ (vi 1)).congr_deriv
        (hξ 1).symm
  exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_pi.mpr hcoordDeriv)

/-- The first coordinate of the induced finite part is a finite vector for the tensor action. -/
def harrisSignedInducedFirstProjection : P →ₗ[ℂ] S :=
  (eS 0).toLinearMap.comp ((LinearMap.proj 0).comp (ep).toLinearMap)

local notation "p₀" => harrisSignedInducedFirstProjection D C hplace eI wt hwt ew cw

theorem surjective_harrisSignedInducedFirstProjection : Function.Surjective p₀ := by
  intro y
  let v (i : Fin 2) : Sᵢ i := (eS i).symm y
  refine ⟨(ep).symm v, ?_⟩
  change eS 0 (ep ((ep).symm v) 0) = y
  rw [(ep).apply_symm_apply, (eS 0).apply_symm_apply]

set_option maxHeartbeats 1600000 in
/-- The first finite coordinate intertwines enveloping actions with the reindexed
tensor Lie action. -/
theorem harrisSignedInducedLift_first (z : UniversalEnvelopingAlgebra ℂ L₁) (x : P) :
    p₀ (UniversalEnvelopingAlgebra.lift ℂ ξ z x) =
      UniversalEnvelopingAlgebra.lift ℂ ((δT).comp (eL).toLieHom) z (p₀ x) := by
  let a : Module.End ℂ S ≃ₐ[ℂ] Module.End ℂ (Sᵢ 0) := (eS 0).symm.conjAlgEquiv ℂ
  let φ : L₁ →ₗ⁅ℂ⁆ Module.End ℂ S := (δT).comp (eL).toLieHom
  have he : UniversalEnvelopingAlgebra.lift ℂ (ξ₀ 0) =
      a.toAlgHom.comp (UniversalEnvelopingAlgebra.lift ℂ φ) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change UniversalEnvelopingAlgebra.lift ℂ (ξ₀ 0) (UniversalEnvelopingAlgebra.ι ℂ X) =
      a (UniversalEnvelopingAlgebra.lift ℂ φ (UniversalEnvelopingAlgebra.ι ℂ X))
    exact (UniversalEnvelopingAlgebra.lift_ι_apply ℂ (ξ₀ 0) X).trans
      (congrArg a (UniversalEnvelopingAlgebra.lift_ι_apply ℂ φ X)).symm
  calc
    _ = eS 0 (UniversalEnvelopingAlgebra.lift ℂ (ξ₀ 0) z (ep x 0)) :=
      congrArg (eS 0) (finiteVectorsPiLpLift_apply hcoord ξ₀ z x 0)
    _ = eS 0 ((eS 0).symm (UniversalEnvelopingAlgebra.lift ℂ φ z (p₀ x))) :=
      congrArg (fun f : UniversalEnvelopingAlgebra ℂ L₁ →ₐ[ℂ] Module.End ℂ (Sᵢ 0) =>
        eS 0 (f z (ep x 0))) he
    _ = _ := (eS 0).apply_symm_apply _

end Langlands.Shimura.KottwitzReal
