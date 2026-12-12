import Langlands.Analysis.HolomorphicContinuationEvaluation
import Langlands.Analysis.HolomorphicMonodromyAmplitude
import Langlands.Analysis.HolomorphicPeriodBlocks
import Langlands.Representation.RealReductive.ChamberFaceActivePeriods

/-! # Active monodromy on chamber and face continuations -/

noncomputable section

set_option autoImplicit false

open Set
open scoped Classical
open Langlands.Analysis

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {I E : Type u} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℂ E]

local notation "Δ" => P.simpleRestrictedRoots
variable (S : Set P.simpleRestrictedRoots)
variable [DecidableEq S]

local notation "Params" => I ⊕ (Sᶜ : Set Δ)

variable {a : I ⊕ P.simpleRestrictedRoots → ℝ} {δ : ℝ} (hδ : 0 < δ)
  (A : I ⊕ P.simpleRestrictedRoots → (P.simpleRestrictedRoots → ℂ) → E →L[ℂ] E)

local notation "FaceSolutions" => P.chamberFaceContinuedSolutionSpace S a δ A

local instance continuedSolutionAddCommGroup : AddCommGroup FaceSolutions :=
  Submodule.addCommGroup _

/-- The operator of the basic active period in the `i`-th simple root. -/
def chamberFaceBasicPeriod (i : S) : Module.End ℂ FaceSolutions :=
  P.chamberFaceActivePeriodAction S (a := a) hδ A (Multiplicative.ofAdd (Pi.single i 1))

theorem chamberFaceBasicPeriod_commute (i j : S) :
    Commute (P.chamberFaceBasicPeriod S (a := a) hδ A i)
      (P.chamberFaceBasicPeriod S (a := a) hδ A j) :=
  (Commute.all _ _).map (P.chamberFaceActivePeriodAction S hδ A)

theorem chamberFaceBasicPeriod_injective (i : S) :
    Function.Injective (P.chamberFaceBasicPeriod S (a := a) hδ A i) := by
  let ρ := P.chamberFaceActivePeriodAction S (a := a) hδ A
  let n : Multiplicative (S → ℤ) := Multiplicative.ofAdd (Pi.single i 1)
  have hleft : ρ n⁻¹ * ρ n = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  intro f g h
  have heq := congrArg (ρ n⁻¹) h
  change (ρ n⁻¹ * ρ n) f = (ρ n⁻¹ * ρ n) g at heq
  simpa only [hleft, Module.End.one_apply] using heq

local notation "T" => P.chamberFaceBasicPeriod S (a := a) hδ A
local notation "r" => (fun _ : S => -P.chamberFaceDepth)
local notation "U" => P.chamberFaceParameterDomain S a δ
local notation "faceSplit" => P.chamberFaceLogarithmicSplit S

set_option maxHeartbeats 800000 in
/-- On each nonzero active period block, cancelling the complex powers of the
periods gives a jointly holomorphic operator-valued amplitude on the product
of the face parameter domain with the punctured active polydisc. -/
theorem exists_chamberFaceMonodromyAmplitude [FiniteDimensional ℂ FaceSolutions]
    {χ : S → ℂ} (hχ : periodJointBlock T χ ≠ ⊥) (f : periodJointBlock T χ) :
    ∃ (n : ℕ) (d : S → ℕ) (N : S → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
      (hcomm : ∀ i j, Commute (N i) (N j)) (v : Fin n → ℂ) (φ : (Fin n → ℂ) →ₗ[ℂ] FaceSolutions)
      (Q : (Params → ℂ) × (S → ℂ) → (Fin n → ℂ) →L[ℂ] E),
      φ v = f.val ∧ (∀ i, N i ^ d i = 0) ∧ DifferentiableOn ℂ Q (U ×ˢ puncturedPolydisc r) ∧
      ∀ p ∈ U, ∀ w ∈ logarithmicDomain r,
        Q (p, coordinateExp w) = logarithmicMonodromyAmplitude
          (fun t => holomorphicContinuationEvaluation φ ((faceSplit).symm (p, t))) χ N d hcomm w := by
  let B := periodJointBlock T χ
  let n := Module.finrank ℂ B
  let V := Fin n → ℂ
  let b : B ≃ₗ[ℂ] V := (Module.finBasis ℂ B).equivFun
  let e : Module.End ℂ B ≃ₐ[ℂ] (V →L[ℂ] V) :=
    (b.conjAlgEquiv ℂ).trans (Module.End.toContinuousLinearMap V)
  let φ : V →ₗ[ℂ] FaceSolutions := B.subtype.comp b.symm.toLinearMap
  let hc := P.chamberFaceBasicPeriod_commute S (a := a) hδ A
  let N (i : S) := e (periodBlockNilpotent T χ hc i)
  have hcomm (i j : S) : Commute (N i) (N j) :=
    (periodBlockNilpotent_commute T χ hc i j).map e
  have hnil (i : S) : IsNilpotent (N i) :=
    (isNilpotent_periodBlockNilpotent T χ hc i).map e
  choose d hd using hnil
  have hone (i : S) : monodromyBlockPower (χ i) (N i) (d i) 1 = e (periodBlockOperator T χ hc i) := by
    have hinj : Function.Injective (T i) := P.chamberFaceBasicPeriod_injective S (a := a) hδ A i
    have hi := periodJointBlock_eigenvalue_ne_zero (W := FaceSolutions) T χ (i := i) hinj hχ
    rw [monodromyBlockPower_one hi (hd i), ← smul_one_add_periodBlockNilpotent T χ hc i hi]
    simp only [map_smul, map_add, map_one, N]
  have hmap : MapsTo (faceSplit).symm (U ×ˢ logarithmicDomain r) (P.chamberFaceGermTube S a δ) := by
    intro q hq
    rw [P.mem_chamberFaceGermTube_iff_logarithmicSplit S hδ, (faceSplit).apply_symm_apply]
    exact hq
  let ev (q : (Params → ℂ) × (S → ℂ)) := holomorphicContinuationEvaluation φ ((faceSplit).symm q)
  have hev : DifferentiableOn ℂ ev (U ×ˢ logarithmicDomain r) :=
    (differentiableOn_holomorphicContinuationEvaluation φ).comp
      (faceSplit).symm.toContinuousLinearMap.differentiable.differentiableOn hmap
  have hshift (p : Params → ℂ) (hp : p ∈ U) (w : S → ℂ) (hw : w ∈ logarithmicDomain r) (i : S) :
      ev (p, w + logarithmicPeriod (Pi.single i 1)) =
        (ev (p, w)).comp (monodromyBlockPower (χ i) (N i) (d i) 1) := by
    let m : S → ℤ := Pi.single i 1
    have hsplit : (faceSplit).symm (p, w + logarithmicPeriod m) =
        (faceSplit).symm (p, w) + P.chamberFaceActivePeriod S m := by
      apply (faceSplit).injective
      rw [(faceSplit).apply_symm_apply, P.chamberFaceLogarithmicSplit_add_activePeriod,
        (faceSplit).apply_symm_apply]
    have hz := hmap (show (p, w) ∈ U ×ˢ logarithmicDomain r from ⟨hp, hw⟩)
    have hzm := hmap (show (p, w + logarithmicPeriod m) ∈ U ×ˢ logarithmicDomain r from
      ⟨hp, mapsTo_logarithmicPeriod r m hw⟩)
    apply ContinuousLinearMap.ext
    intro x
    change (holomorphicContinuationEvaluation φ ((faceSplit).symm (p, w + logarithmicPeriod m))) x =
      holomorphicContinuationEvaluation φ ((faceSplit).symm (p, w)) (monodromyBlockPower (χ i) (N i) (d i) 1 x)
    rw [hone, holomorphicContinuationEvaluation_apply φ hzm, holomorphicContinuationEvaluation_apply φ hz]
    change (φ x).val.2 ⟨(faceSplit).symm (p, w + logarithmicPeriod m), hzm⟩ =
      (φ (b (periodBlockOperator T χ hc i (b.symm x)))).val.2 ⟨(faceSplit).symm (p, w), hz⟩
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    change (φ x).val.2 ⟨(faceSplit).symm (p, w + logarithmicPeriod m), hzm⟩ =
      (T i (φ x)).val.2 ⟨(faceSplit).symm (p, w), hz⟩
    change (φ x).val.2 ⟨(faceSplit).symm (p, w + logarithmicPeriod m), hzm⟩ =
      (φ x).val.2 ⟨(faceSplit).symm (p, w) + P.chamberFaceActivePeriod S m, _⟩
    exact congrArg (φ x).val.2 (Subtype.ext hsplit)
  obtain ⟨Q, hQ, hQeq⟩ := exists_logarithmicParameterMonodromyAmplitude hcomm
    (P.isOpen_chamberFaceParameterDomain S a δ) hd hev hshift
  exact ⟨n, d, N, hcomm, b f, φ, Q, by simp [φ], hd, hQ, hQeq⟩

end Langlands.RealReductive.ParabolicPair
