import Langlands.Endoscopy.Weighted.FacetOriginParameterJets
import Langlands.Endoscopy.Weighted.FacetOriginRegularExtension

/-! # Testing derivatives of tame functions on an integral model -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Endoscopy.Weighted.Facet.OriginFibre

open Langlands.GroupScheme LocalGalois.Separable

universe r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 50000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {k : Type r} [Field k] [Finite k]
    {A : FieldFrame k F} (B : TameFrame A)
    {G : GroupScheme (Spec (CommRingCat.of (SeparableClosure F)))}
    (M : IntegralModel (sepClosureIntegers F) (SeparableClosure F) G)
    {X : Type u} [MulAction Gal(SeparableClosure F/F) X] (q : rationalPoints G → X)
    (s : M.integralSections) (W : M.LieModule)

local notation "K" => SeparableClosure F
local notation "O" => sepClosureIntegers F
local notation "D" => Lie.coordinateAlgebra M.group
local notation "sec" => AffineWeil.sectionsCoeffEquiv O M.group

/-- Vanishing modulo the maximal ideal on every function with a tame
realization, for the right translate of `W` by `s`. -/
def SmallOnTame : Prop :=
  ∀ b, HasTameRealization B (fun y => q (M.integralPointMap ((sectionCoordinates M).symm y))) b →
    (Lie.pointCoordinates M.group (W.toMul.val * Lie.constant M.group (sec s)) b).snd ∈
      maximalIdeal O

theorem reduces_zero (a : O) (ha : a ∈ maximalIdeal O) : B.ReducesTo (a : K) 0 := by
  refine ⟨a.property, ?_⟩
  change B.extensionIntegersResidue (residue O a) = 0
  rw [← residue_eq_zero_iff] at ha
  rw [ha, map_zero]

/-- For each conjugate one may use a different generic regular function.
Only the original function needs a prescribed derivative. -/
theorem test_jet [Algebra.Smooth O D]
    (hdiv : CommutativeAlgebra.SeparableSectionDivisibilityStatement.{u})
    (hsmall : SmallOnTame B M q s W)
    (g : X → K) (H : Subgroup Gal(K/F)) (ho : IsOpen (H : Set Gal(K/F)))
    (ht : B.tameField.fixingSubgroup ≤ H)
    (hdef : ∀ σ ∈ H, ∀ x : X, g (σ • x) = σ (g x))
    (hint : ∀ (σ : Gal(K/F)) (y : M.integralSections), g (σ • q (M.integralPointMap y)) ∈ O)
    (hreg : ∀ σ : Gal(K/F), ∃ v, HasJet M s W (fun p => σ⁻¹ (g (σ • q p))) v)
    {v : K} (hv : HasJet M s W (fun p => g (q p)) v) : B.ReducesTo v 0 := by
  have hr (σ : Gal(K/F)) : ∃ z : K ⊗[O] D,
      (∀ p, evalSection M p z = σ⁻¹ (g (σ • q (M.integralPointMap p)))) ∧
        (σ = 1 → (evalTangent M s W z).snd = v) := by
    by_cases h : σ = 1
    · subst σ
      obtain ⟨z, he, hd⟩ := hv
      exact ⟨z, fun p => by rw [inv_one, one_smul, AlgEquiv.one_apply]; exact he p, fun _ => hd⟩
    obtain ⟨_, z, he, _⟩ := hreg σ
    exact ⟨z, he, fun h' => (h h').elim⟩
  choose z he hd using hr
  obtain ⟨b, hb, hz⟩ := tame_realization_of_integral_translates B
    (fun y => q (M.integralPointMap ((sectionCoordinates M).symm y))) hdiv g H ho ht hdef z
    (fun σ y => by
      have h := congrArg σ (he σ ((sectionCoordinates M).symm y))
      rw [evalSection, Equiv.apply_symm_apply, ← AlgEquiv.mul_apply, mul_inv_cancel,
        AlgEquiv.one_apply] at h
      exact h.symm) (fun σ y => hint σ _)
  rw [← hd 1 rfl, ← hz, evalTangent, AlgHom.liftEquiv_tmul, one_smul]
  exact reduces_zero B _ (hsmall b hb)

theorem jet_smul {f : rationalPoints G → K} {v : K} (c : K) (h : HasJet M s W f v) :
    HasJet M s W (fun p => c * f p) (c * v) := by
  obtain ⟨z, he, hd⟩ := h
  refine ⟨c • z, fun y => ?_, ?_⟩
  · rw [map_smul, he, smul_eq_mul]
  · rw [map_smul, TrivSqZeroExt.snd_smul, hd, smul_eq_mul]

end Langlands.Endoscopy.Weighted.Facet.OriginFibre
