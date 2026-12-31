import Langlands.Endoscopy.TwistedAubert.LongCoefficient
import Langlands.Endoscopy.TwistedGL.PinnedJacquetProof
import Langlands.Representation.NormalizedIntertwining.BlockDiagonalStages
import Langlands.Representation.RankinSelberg.WhittakerTypeEquivalence
import Langlands.Representation.RankinSelberg.NormalizedProductWhittakerTypeProof
import Langlands.Representation.Whittaker.SupercuspidalKirillovProof
import Langlands.Representation.RankinSelberg.SupercuspidalProductGamma

/-! # Whittaker normalization on a product of supercuspidal representations -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear GenericIntertwining GenericIntertwining.BlockModels
open NormalizedIntertwining HarmonicAnalysis Whittaker RankinSelberg
universe u v w

private theorem transport_fix {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {τ : Representation ℂ G W}
    (e : ρ.Equiv τ) (θ : G → G) (U : Subgroup G) (χ : U →* ℂˣ) (f : W →ₗ[ℂ] ℂ)
    (S : V →ₗ[ℂ] V) (hS : ∀ g x, S (ρ g x) = ρ (θ g) (S x))
    (hf : ∀ x, f (e (S x)) = f (e x))
    (ht : ∀ T : W →ₗ[ℂ] W, (∀ g x, T (τ g x) = τ (θ g) (T x)) →
      (∀ y, f (T y) = f y) → ∀ L : functionals U χ τ, ∀ y, L.val (T y) = L.val y)
    (L : functionals U χ ρ) (x : V) : L.val (S x) = L.val x := by
  let T := e.toLinearEquiv.toLinearMap.comp (S.comp e.toLinearEquiv.symm.toLinearMap)
  have he (x : V) : T (e x) = e (S x) := by
    change e (S (e.toLinearEquiv.symm (e.toLinearEquiv x))) = _
    rw [LinearEquiv.symm_apply_apply]
  have hi (g : G) (x : V) : e (ρ g x) = τ g (e x) :=
    e.toIntertwiningMap.isIntertwining _ _ g x
  have hT (g : G) (y : W) : T (τ g y) = τ (θ g) (T y) := by
    obtain ⟨z,rfl⟩ := e.toLinearEquiv.surjective y
    change T (τ g (e z)) = τ (θ g) (T (e z))
    rw [← hi, he, he, hS, hi]
  have h := ht T hT (fun y => (hf (e.symm y)).trans
    (congrArg f (e.toLinearEquiv.apply_symm_apply y))) (functionalsCongr e L) (e x)
  rw [he, functionalsCongr_apply, functionalsCongr_apply] at h
  change L.val (e.toLinearEquiv.symm (e.toLinearEquiv (S x))) =
    L.val (e.toLinearEquiv.symm (e.toLinearEquiv x)) at h
  simpa only [LinearEquiv.symm_apply_apply] using h

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

namespace ProductWhittaker
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {n : ℕ} (B : BlockShape n)
  (π : Blocks.{u,v} F.canonicalTopologicalData B)

local notation "D" => F.canonicalTopologicalData
/-- The normalized product induction of a family of smooth blocks. -/
abbrev productRep : SmoothRep.{0,u,max u v} ℂ (GeneralLinear n F.Carrier) :=
  (F.canonicalTopologicalData.normalizedProductInductionFunctor B).obj π
local notation "I" => productRep F B π
local notation "σ" => B.blockTensor (fun i => SmoothRep.representation (π i))
local notation "J" => Parabolic.ind (standard F B) (leviAction F B π 0)

/-- Evaluation of a section in the product induction model. -/
abbrev value (x : I) (g : GeneralLinear n F.Carrier) : BlockTensor D B π :=
  Induction.eval (B.parabolic F.Carrier) (twist (F.canonicalTopologicalData.parabolicHalfModulus B)
    ((σ).comp (B.leviProjection F.Carrier))) x g

set_option maxHeartbeats 800000 in
private def chart : (I).representation.Equiv J :=
  (F.canonicalTopologicalData.normalizedProductInducedEquiv B (fun i => (zeroTwistEquiv D π i).symm)).trans
    (source F B π 0)

set_option maxHeartbeats 800000 in
private theorem chart_eval (x : I) (g : GeneralLinear n F.Carrier) :
    (standard F B).eval (leviAction F B π 0) (chart F B π x) g = value F B π x g := by
  change PiTensorProduct.map (fun i => (LinearEquiv.refl ℂ (π i : Type v)).toLinearMap)
    (value F B π x g) = _
  rw [show (fun i => (LinearEquiv.refl ℂ (π i : Type v)).toLinearMap) =
    fun i => LinearMap.id from rfl, PiTensorProduct.map_id]
  rfl

variable (ψ : UnitaryAdditiveCharacter F.Carrier)

set_option maxHeartbeats 1200000 in
theorem fixes {K : Type w} [Field K] [Algebra K F.Carrier]
    (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1) (hB : B.reverse = B)
    (hψ : ∀ x, ψ (c x) = ψ x)
    (ω : Module.Dual ℂ (BlockTensor D B π))
    (hω : ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex) σ)
    (hne : ω ≠ 0)
    (line : Nonempty (functionals (upperUnipotent n F.Carrier)
      (entrywiseCharacter ψ.complex n) (I).representation ≃ₗ[ℂ] ℂ))
    (S : I →ₗ[ℂ] I)
    (hS : ∀ g x, S ((I).representation g x) = (I).representation (glTwist c n hc g) (S x))
    (he : ∀ x, ω (value F B π (S x) 1) = ω (value F B π x 1))
    (L : functionals (upperUnipotent n F.Carrier) (entrywiseCharacter ψ.complex n) (I).representation)
    (x : I) : L.val (S x) = L.val x := by
  have hσ : (leviTensor D B π 0).representation = σ :=
    congrArg (fun ρ : ∀ i, Representation ℂ (GeneralLinear (B.size i) F.Carrier) (π i) =>
      B.blockTensor ρ) (funext (twistedBlocks_zero_representation' D π))
  have hω' : ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor D B π 0).representation := by rw [hσ]; exact hω
  have hl : Nonempty (functionals (upperUnipotent n F.Carrier)
      (entrywiseCharacter ψ.complex n) J ≃ₗ[ℂ] ℂ) :=
    ⟨(functionalsCongr (chart F B π)).symm.trans line.some⟩
  refine transport_fix (chart F B π) (glTwist c n hc) _ _ (longCoefficient F B π ω)
    S hS ?_ (fixes_of_longCoefficient F B π ω ψ c hc hψ hω' hne hl) L x
  intro y
  have hw : glTwist c n hc (long F B)⁻¹ = (long F B)⁻¹ := by
    have h := TwistedGL.JacquetTransport.twist_long F c hc B
    rw [hB] at h
    rw [map_inv, h]
  have hv (z : I) (g : GeneralLinear n F.Carrier) :
      value F B π ((I).representation g z) 1 = value F B π z g := by
    change value F B π z (1 * g) = _
    rw [one_mul]
  have h := he ((I).representation (long F B)⁻¹ y)
  rw [hS, hw, hv, hv] at h
  change ω ((standard F B).eval (leviAction F B π 0) (chart F B π (S y)) (long F B)⁻¹) =
    ω ((standard F B).eval (leviAction F B π 0) (chart F B π y) (long F B)⁻¹)
  rwa [chart_eval, chart_eval]

private theorem supercuspidal_type {t : ℕ} (C : BlockShape (t+1)) :
    ∀ A : ∀ i, SupercuspidalRep.{u,v} (F := F.Carrier) (n := C.size i),
    IsOfWhittakerType t (standardCharacter ψ t)
      (F.canonicalTopologicalData.normalizedProductInduced C
        (fun i => (A i).obj.representation)) := by
  rcases C with ⟨k,size,pos,total⟩
  obtain ⟨m,rfl⟩ : ∃ m : Fin k → ℕ, size = fun i => m i + 1 :=
    ⟨fun i => size i - 1,funext fun i => (Nat.sub_add_cancel (pos i)).symm⟩
  intro A
  refine normalizedProductWhittakerType p F ψ t k m total
    (fun i => (A i).obj.representation) ?_
  intro i
  exact isOfWhittakerType_of_supercuspidalKirillov supercuspidalKirillov
    (A i).property.2 (A i).property.1

private theorem entry_line {t : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear (t+1) F.Carrier) V)
    (h : IsOfWhittakerType t (standardCharacter ψ t) ρ) :
    Nonempty (functionals (upperUnipotent (t+1) F.Carrier)
      (entrywiseCharacter ψ.complex (t+1)) ρ ≃ₗ[ℂ] ℂ) := by
  rw [entrywiseCharacter_eq_standardCharacter ψ t]
  exact h.2.2

set_option maxHeartbeats 800000 in
/-- Multiplicity one and existence on arbitrary products of supercuspidal blocks. -/
theorem supercuspidal_line (hn : 0 < n)
    (A : ∀ i, SupercuspidalRep.{u,v} (F := F.Carrier) (n := B.size i)) :
    Nonempty (functionals (upperUnipotent n F.Carrier) (entrywiseCharacter ψ.complex n)
      (F.canonicalTopologicalData.normalizedProductInduced B
        (fun i => (A i).obj.representation)) ≃ₗ[ℂ] ℂ) := by
  revert A
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  intro A
  exact entry_line F ψ _ (supercuspidal_type F ψ B A)

end ProductWhittaker
end Langlands.Endoscopy.TwistedAubert
