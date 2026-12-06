import Langlands.Representation.Archimedean.HarishChandraTensorDerivative
import Langlands.Representation.Archimedean.RelativeCohomologyTensorIntertwiners
import Langlands.Shimura.Coefficients.SimilitudeExponentialJet
import Langlands.Shimura.PEL.HarrisGKSubmoduleProof
import Langlands.Shimura.PEL.HarrisPacketSummandUnitaryCohomology
import Langlands.Shimura.Unitary.HarrisCentralPairCompatibility
import Langlands.Shimura.PEL.HarrisKottwitzNormOneGK

/-! # Compact intertwiners for the cochains of a Harris summand -/

noncomputable section

open NumberField Algebra
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair Langlands.Automorphic
open scoped Classical TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "Places" => E →+* ℝ
local notation "place₀" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "Q" => harrisUnitaryStabilizerPair n Places place₀
local notation "ι" => harrisPacketUnitaryPairInclusion D C
local notation "ιₘ" => harrisUnitaryPairInclusion n Places place₀
local notation "φ" => D.complexLieChartEquiv C
local notation "Kc" => harrisUnitaryCompact n Places place₀
local notation "𝔤c" => HarrisUnitaryLieAlgebra n Places

private theorem unitaryTangent_chart
    {γ : ℝ → Kc} {Y : 𝔤c} (hγ : (Q).IsTangent γ Y) :
    ∃ X : D.realLieAlgebra,
      (ι).lieHom Y = (1 : ℂ) ⊗ₜ[ℝ] X ∧ AlgebraInvolution.lieScalar X.2 = 0 ∧
      ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (f : B →ₗ[ℝ] V),
        HasDerivAt (fun t => f (((ι).groupHom (γ t)).val : G).realElement) (f X) 0 := by
  let : Fintype Places := Fintype.ofFinite Places
  let γₘ (t : ℝ) := (ιₘ).groupHom (γ t)
  let Yₘ := (ιₘ).lieHom Y
  have hcomp := harrisUnitaryStabilizerPair_isCompatible
    (n := n) (I := Places) (d := place₀) (Nat.zero_lt_of_lt C.rank_gt_one)
  have h₀ : γ 0 = 1 := hcomp.tangent_zero γ Y hγ
  have ht : (harrisPair n Places place₀).IsTangent γₘ Yₘ := by
    change IsHarrisTangent n Places place₀ (fun t => (γₘ t).val) Yₘ
    refine ⟨?_, ?_, hγ.2⟩
    · change ((ιₘ).groupHom (γ 0)).val = 1
      rw [h₀, map_one]
      rfl
    · change HasDerivAt (fun _ : ℝ => (1 : ℂ)) 0 0
      exact hasDerivAt_const _ _
  have hx := (harrisPair_isCompatible (n := n) (I := Places) (d := place₀)).tangent_mem_realForm
    γₘ Yₘ ht
  change Yₘ ∈ harrisRealForm n Places place₀ at hx
  rw [← D.complexLieChartEquiv_image_realForm C] at hx
  obtain ⟨_, ⟨X, rfl⟩, hX⟩ := hx
  refine ⟨X, (φ).symm_apply_eq.mpr hX.symm, ?_, ?_⟩
  · have hf := congrArg HarrisLieAlgebra.factor hX
    rw [D.complexLieChartEquiv_tmul, one_smul] at hf
    exact Complex.ofReal_injective (show
      ((AlgebraInvolution.lieScalar X.2 : ℝ) : ℂ) = (0 : ℝ) from hf)
  · intro V _ _ f
    let m (t : ℝ) : Places → Matrix (Fin n) (Fin n) ℂ :=
      ((γₘ t).val.val.1 : Places → Matrix (Fin n) (Fin n) ℂ)
    have hd : HasDerivAt m (D.realMatrixEquiv C X) 0 := by
      have hm : HasDerivAt m Yₘ.matrices 0 := by
        apply hasDerivAt_pi.mpr
        intro i
        let e := (Matrix.ofLinearEquiv ℝ (m := Fin n) (n := Fin n) (α := ℂ)).toContinuousLinearEquiv
        have hi : HasDerivAt (fun t a b => m t i a b) (fun a b => Yₘ.matrices i a b) 0 :=
          hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun b => ht.2.2 i a b
        exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hi
      rw [← hX, D.complexLieChartEquiv_tmul, one_smul] at hm
      exact hm
    let f' := (f.comp (D.realMatrixEquiv C).symm.toLinearEquiv.toLinearMap).toContinuousLinearMap
    have hf := f'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
    change HasDerivAt (fun t => f ((D.realMatrixEquiv C).symm (m t)))
      (f ((D.realMatrixEquiv C).symm (D.realMatrixEquiv C X))) 0 at hf
    rw [AlgEquiv.symm_apply_apply] at hf
    exact hf

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

private theorem hasDerivAt_unitaryCoefficient
    {γ : ℝ → Kc} {Y : 𝔤c} (hγ : (Q).IsTangent γ Y)
    (v : ℂ ⊗[L] W) (ℓ : Module.Dual ℂ (ℂ ⊗[L] W)) :
    HasDerivAt (fun t => ℓ (D.coefficientKRepresentation C ρ ((ι).groupHom (γ t)) v))
      (ℓ (D.coefficientLie ρ ((ι).lieHom Y) v)) 0 := by
  let : Fintype Places := Fintype.ofFinite Places
  let : Module.Finite ℚ A := D.finite_rat
  let g (t : ℝ) : G := ((ι).groupHom (γ t)).val
  have hν (t : ℝ) : AlgebraInvolution.Points.multiplier σ ℝ (g t) = 1 := rfl
  have hc := harrisUnitaryStabilizerPair_isCompatible
    (n := n) (I := Places) (d := place₀) (Nat.zero_lt_of_lt C.rank_gt_one)
  obtain ⟨X, hX, hXν, hd⟩ := unitaryTangent_chart D C hγ
  have h₀ : g 0 = 1 := by
    change ((ι).groupHom (γ 0)).val = 1
    rw [hc.tangent_zero γ Y hγ, map_one]
    rfl
  rw [hX]
  apply D.hasDerivAt_pair_coefficientRepresentation ρ (Module.finBasis L (L ⊗[ℚ] A))
  apply D.coefficientCoordinateJet_of_hasDerivAt _ X h₀ (hd ℂ)
  · intro f
    let τ := (σ).baseChange ℝ
    have hinv (t : ℝ) : ((g t)⁻¹).realElement = τ (g t).realElement := by
      have he := AlgebraInvolution.apply_of_mem_similitudes (g t)
      change τ (g t).realElement =
        (AlgebraInvolution.Points.multiplier σ ℝ (g t) : ℝ) • ((g t)⁻¹).realElement at he
      rw [hν, Units.val_one, one_smul] at he
      exact he.symm
    have hneg : τ (X : B) = -(X : B) := by
      have h := AlgebraInvolution.add_apply_eq_lieScalar X.2
      rw [hXν, map_zero, add_eq_zero_iff_eq_neg] at h
      simpa only [neg_neg] using (congrArg Neg.neg h).symm
    have h := hd ℂ (f.comp τ.linear)
    change HasDerivAt (fun t => f (τ (g t).realElement)) (f (τ X)) 0 at h
    simpa only [hinv, hneg, map_neg] using h
  · simp only [hν, hXν, Units.val_one, Complex.ofReal_one, Complex.ofReal_zero]
    exact hasDerivAt_const _ _

variable [FiniteDimensional L W]
  (P : RealRepresentation.{u,v,w,h} D C)
  (S : Submodule ℂ P.finitePart.toSubmodule)
  (hK : ∀ k : D.archimedeanCentralizer C, ∀ x ∈ S, P.compactAction k x ∈ S)
  (hL : ∀ X : D.complexLieAlgebra, ∀ x ∈ S, P.lie X x ∈ S)

local notation "κS" =>
  ((restrictCompactAction P.compactAction S hK).comp (ι).groupHom : Representation ℂ Kc S)
local notation "πS" => (restrictLieAction P.lie S hL).comp (ι).lieHom
local notation "κξ" =>
  ((D.coefficientKRepresentation C ρ).comp (ι).groupHom : Representation ℂ Kc (ℂ ⊗[L] W))
local notation "πξ" => (D.coefficientLie ρ).comp (ι).lieHom

/-- In each degree, the cochains on the unitary pair identify with compact intertwiners
into the summand with the dual coefficient on the source. -/
def harrisPacketSummandUnitaryCochainsEquiv (q : ℕ) :
    (Q).cochains (Representation.tprod κS κξ) (lieTensorRepresentation πS πξ) q ≃ₗ[ℂ]
      (((Q).tangentExteriorAction q).tprod (Representation.dual κξ)).IntertwiningMap κS := by
  letI : Fintype Places := Fintype.ofFinite Places
  letI : FiniteDimensional ℂ 𝔤c :=
    inferInstanceAs (FiniteDimensional ℂ (Places → Matrix (Fin n) (Fin n) ℂ))
  have hc := harrisUnitaryStabilizerPair_isCompatible
    (n := n) (I := Places) (d := place₀) (Nat.zero_lt_of_lt C.rank_gt_one)
  have hS := (D.archimedeanPair C).isGKModule_restrict P.isGKModule
    (show PlaceComponent.IsStable P.compactAction P.lie S from ⟨hK, hL⟩)
  apply (Q).tensorCochainsEquivTangentIntertwiners κS κξ _ hc
  intro γ Y hγ z ℓ
  exact hasDerivAt_tprod_of_hasDerivAt (hc.tangent_zero γ Y hγ)
    (hS.2.2.1 _ _ (isTangent_actualUnitaryPairInclusion D C hγ))
    (hasDerivAt_unitaryCoefficient D C ρ hγ) z ℓ

end Langlands.Shimura.KottwitzReal
