import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalWeightLowering
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTensorProjection

/-! # Support of a cohomologically induced tensor product -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open Langlands.GeneralLinear Langlands.Geometric Langlands.Archimedean.Kostant
open Langlands.Algebra Langlands.Automorphic.ComplexPlaceParameter UniversalEnvelopingAlgebra
open VoganThetaParabolic JacquetTranslation
open Langlands.Algebra.HarishChandra ModuleCochainComplex
open private untwistLine untwistLine_lie from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTensorProjection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

private theorem coinduced_zero (Q : VoganThetaParabolic (glReal n))
    (W : ModuleRep.{0,0,0} Q.parabolicPair) (j : ℕ)
    (H : ModuleRep.{0,0,0} (glReal n).harishChandraPair)
    (h : IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j W H)
    (z : (glReal n).envelopingCenter)
    (hz : ∀ (C : ModuleRep.{0,0,0} Q.intermediatePair) (f : C.Space →ₗ[ℂ] W.Space),
      (∀ X x, f (C.lieAction (Q.coinductionMap.lieHom X) x) = W.lieAction X (f x)) →
      ∀ x, f (lift ℂ C.lieAction z.val x) = 0) : lift ℂ H.lieAction z.val = 0 := by
  obtain ⟨C, ε, hc, hh⟩ := h
  have hR := connectedRealPointsInnerType _ _ (glReal n) (glRealConnectedRealPoints n)
  have hzero : lift ℂ C.lieAction z.val = 0 := by
    have hi : C.Intertwines C (0 : C.Space →ₗ[ℂ] C.Space) :=
      ⟨fun _ _ => by simp, fun _ _ => by simp⟩
    apply hc.intertwiner_ext (center_intertwines_of_restricted_adjoint C hR
      Q.levi.compactInclusion (fun _ _ => rfl) z) hi
    ext x
    rw [LinearMap.comp_apply, hz C ε hc.2.2.1, LinearMap.comp_apply, LinearMap.zero_apply, map_zero]
  obtain ⟨D⟩ := DerivedPresentation.nonempty hh
  have h₁ := zuckerman_lifts_center Q hR D z
  have h₀ := zuckerman_lifts_center Q hR D 0
  rw [hzero] at h₁
  simp only [ZeroMemClass.coe_zero, map_zero] at h₀
  exact h₁.unique h₀

variable (e : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
  (Q : VoganThetaParabolic (glReal n))
  (hQ : ∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ X).BlockTriangular (OrderDual.toDual ∘ e))
  (B : BlockShape n)
  (C : ModuleRep.{0,0,0} (glReal n).harishChandraPair) (m : ℕ) (c : ℕ × ℕ)
  (α : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ ℂ) (a : Fin B.length → ℂ)
  (χ : (glReal n).envelopingCenter →ₐ[ℂ] ℂ)

local notation "d" => realSegmentTranslationParabolicDiagonal e σ hσ Q hQ
local notation "π" => translationScalarTwist (ModuleRep.lieAction (Q.restrictCoefficient C)) (α.comp Q.projection)
variable (D : ModuleRep.{0,0,0} Q.parabolicPair) (j : ℕ)
  (X : ModuleRep.{0,0,0} (glReal n).harishChandraPair)

/-- Any character vanishing on the central annihilator of a tensor of a
cohomologically induced line with a bounded weight module comes from an
increasing weight in each Levi block. -/
def RealDiagonalWeightSupportStatement : Prop :=
  (∀ Y : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection Y)) =
    blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ Y.val)) →
  (∀ i k, e i = e k ↔ blockIndex B i = blockIndex B k) →
  RealDiagonalWeightBasis σ hσ C m c →
  (∀ i k, blockIndex B i < blockIndex B k → e k < e i) →
  (∀ i, α (Q.projection (d (Pi.single i 1))) = a (blockIndex B i)) →
  Nonempty (D.Space ≃ₗ[ℂ] ℂ) → (∀ Y x, D.lieAction Y x = α (Q.projection Y) • x) →
  IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j D X →
  (∀ z : (glReal n).envelopingCenter,
    (∀ y, lift ℂ (lieTensorRepresentation X.lieAction C.lieAction) z.val y = 0) → χ z = 0) →
  ∃ w : Fin n → ℝ, RealDiagonalWeightBounds m c w ∧ (∀ k, Monotone fun i => w (B.index k i)) ∧
    χ = realPairedNormalizedCharacter σ hσ (realDiagonalWeightParameter B a w)

theorem realDiagonalWeightSupport :
    RealDiagonalWeightSupportStatement e σ hσ Q hQ B C m c α a χ D j X := by
  rintro hP hg hb ho ha ⟨l⟩ hD hX hχ
  by_contra! hsep
  obtain ⟨z,hz,hl⟩ := realDiagonalWeightLowering e σ hσ Q hQ B C m c α a χ hP hg hb ho ha hsep
  have : FiniteDimensional ℂ C.Space := by
    obtain ⟨I,hI,b,_⟩ := hb
    let _ := Fintype.ofFinite I
    exact FiniteDimensional.of_injective b.equivFun.toLinearMap b.equivFun.injective
  let W := Q.restrictCoefficient C
  let T := D.tensorProduct W (fun _ _ h => Q.intermediateTangent_one h)
  let H := X.tensorProduct C (fun _ _ h => (show (glReal n).IsPairTangent _ _ from h).1)
  have hH := thetaParabolicTensor _ _ (glReal n) Q j D X C hX
  have hzero : lift ℂ H.lieAction z.val = 0 := by
    apply coinduced_zero Q T j H hH
    intro A f hf x
    let g := untwistLine D W l
    apply g.injective
    rw [map_zero]
    have he (Y : Q.lie) (u : A.Space) :
        (g.toLinearMap.comp f) (A.lieAction (Q.coinductionMap.lieHom Y) u) =
          π Y ((g.toLinearMap.comp f) u) := by
      rw [LinearMap.comp_apply, hf]
      exact untwistLine_lie D W l (α.comp Q.projection) hD Y (f u)
    exact hl A (g.toLinearMap.comp f) he (fun _ => Submodule.mem_top) x
  apply one_ne_zero (hz.symm.trans (hχ z ?_))
  intro y
  let R := lieTensorRepresentation X.lieAction C.lieAction
  have hEq : R = H.lieAction := by
    apply LieHom.ext
    intro Y
    apply TensorProduct.ext'
    intro x v
    change lieTensorRepresentation X.lieAction C.lieAction Y _ = tensorLieAction X.lieAction C.lieAction Y _
    rw [tensorLieAction_tmul, lieTensorRepresentation_tmul]
  change lift ℂ R z.val y = 0
  rw [hEq,hzero,LinearMap.zero_apply]

#check RealDiagonalWeightSupportStatement
end Langlands.NormalizedIntertwining.Archimedean
