import Langlands.AbelianScheme.Tate.WeilPrimeLocalizedIso
import Langlands.AbelianScheme.Tate.PrimeAdicEvaluationKernel
import Langlands.AbelianScheme.Tate.WeilFiniteGeometricNondegeneracyProof
import Langlands.AbelianScheme.AlgClosedPointDivisibility

/-! # Integral perfectness of the prime-adic Weil pairing in every characteristic -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace Langlands.TateTwist

/-- The integral prime roots-of-unity twist embeds in its rationalization. -/
theorem toRational_injective (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] :
    Function.Injective (toRational R p) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  exact PrimeAdicSeparation.eq_zero_of_one_tmul_eq_zero (eq_zero_of_prime_smul_eq_zero R p) hw

end Langlands.TateTwist

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.GroupScheme Langlands.AlgebraicGeometry.FiniteEtale

variable (preservation : pullbackTensorComparisonIsIsoStatement.{u})
  (composition : PullbackTensorCompositionStatement.{u})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{u})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{u})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{u})
  (symmetry : PullbackTensorSymmetryStatement.{u})
  (stability : PicardZeroPullbackStatement.{u})
  {S : Scheme.{u}} [QuasiSeparatedSpace S] {A : AbelianScheme S}
  (hA : HasDualScheme A)
  (MA : LineBundle ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (evaluationA : tensorObj (poincareFamily A hA).obj.carrier MA.obj ≅
    structureSheaf ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (compatibility : RelativeFiniteWeilTransitionStatement.{u})
  (p : ℕ) [Fact p.Prime]

local notation "GD" => Langlands.CommGroupScheme.toGrp
  (dualCommGroupSchemeFromEvaluation A hA preservation MA evaluationA stability
    composition unitCoherence associativity comparison symmetry)
local notation "primeDual" => primeWeilIntegralDual preservation composition unitCoherence
  associativity comparison symmetry stability hA MA evaluationA compatibility p
local notation "integralPrimePair" => primeWeilBilinearMap preservation composition
  unitCoherence associativity comparison symmetry stability hA MA evaluationA compatibility
local notation "levelPair" => finiteWeilLevelBilinearMap preservation composition unitCoherence
  associativity comparison symmetry stability hA MA evaluationA

variable (square : MumfordBundlePicardZeroStatement.{u})
  (universality : PicardZeroUniversalBaseChangeStatement.{u})
  (geometryA : DualSchemeGeometry A hA)

include square universality geometryA in
/-- At an algebraically closed point where `p` is nonzero, of any characteristic, the
rational dual prime vectors pairing integrally with the integral prime Tate module of `A` are
exactly the integral dual prime vectors. -/
theorem primeWeilIntegralDual_eq_integralImage_of_ne_zero
    {K : Type u} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S) (hp : (p : K) ≠ 0) :
    primeDual (Over.mk s) = GroupScheme.Tate.PrimeAdic.integralImage GD (Over.mk s) p := by
  let T := Over.mk s
  ext y
  constructor
  · intro hy
    rw [mem_primeWeilIntegralDual] at hy
    obtain ⟨c, hc, z, hz⟩ := PrimeAdicSeparation.exists_smul_eq_one_tmul y
    let N := c.valuation
    let v := PadicInt.unitCoeff hc
    have hcv : c = (v : ℤ_[p]) * (p : ℤ_[p]) ^ N := PadicInt.unitCoeff_spec hc
    let z' : GroupScheme.Tate.PrimeAdic.Integral GD T p := ((v⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • z
    have hpN : ((p ^ N : ℕ) : ℤ_[p]) = (p : ℤ_[p]) ^ N := by push_cast; rfl
    have hz' : ((p ^ N : ℕ) : ℤ_[p]) • y =
        GroupScheme.Tate.PrimeAdic.toRational GD T p z' := by
      rw [map_smul]
      change _ = ((v⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] z)
      rw [← hz, smul_smul, hcv, ← mul_assoc, Units.inv_mul, one_mul, hpN]
    -- every pairing with `z'` is divisible by `p ^ N`
    have hdiv : ∀ x : GroupScheme.Tate.PrimeAdic.Integral A.toGrp T p,
        TateTwist.evaluation Γ(T.left, ⊤) p N (integralPrimePair T p x z') = 0 := by
      intro x
      obtain ⟨t, ht⟩ := hy x
      have h1 : TateTwist.toRational Γ(T.left, ⊤) p (integralPrimePair T p x z') =
          TateTwist.toRational Γ(T.left, ⊤) p (((p ^ N : ℕ) : ℤ_[p]) • t) := by
        rw [← primeRationalWeilBilinearMap_toRational, ← hz', LinearMap.map_smul_of_tower,
          map_smul, ht]
      rw [TateTwist.toRational_injective _ p h1, TateTwist.evaluation_natCast_smul]
      exact TateTwist.level_nsmul_eq_zero _ _ _
    have hpK : ((p ^ N : ℕ) : K) ≠ 0 := by
      rw [Nat.cast_pow]
      exact pow_ne_zero N hp
    have hlevel := (geometricFiniteWeilNondegeneracy preservation square universality
      composition unitCoherence associativity comparison symmetry stability compatibility S A
      hA geometryA MA evaluationA K s (p ^ N) hpK).2
    have hsurj := GroupScheme.Tate.PrimeAdic.evaluation_surjective_of_pow A.toGrp T p
      (algClosedPointDivisibility S A K s p hp)
    have hev : GroupScheme.Tate.PrimeAdic.evaluation GD T p N z' = 0 := by
      apply hlevel
      intro x'
      obtain ⟨x, rfl⟩ := hsurj N x'
      exact hdiv x
    obtain ⟨w, hw⟩ := GroupScheme.Tate.PrimeAdic.exists_smul_eq_of_evaluation_eq_zero GD T p z'
      N hev
    refine ⟨w, ?_⟩
    have hne : ((p ^ N : ℕ) : ℤ_[p]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero N (Fact.out : p.Prime).ne_zero)
    apply sub_eq_zero.mp
    apply PrimeAdicSeparation.eq_zero_of_smul_eq_zero_rational hne
    rw [smul_sub, hz', ← hw, map_smul, sub_self]
  · rintro ⟨z, rfl⟩
    rw [mem_primeWeilIntegralDual]
    intro x
    exact ⟨integralPrimePair T p x z, (primeRationalWeilBilinearMap_toRational preservation
      composition unitCoherence associativity comparison symmetry stability hA MA evaluationA
      compatibility T p x z).symm⟩

local notation "DA" => dualAbelianSchemeFromEvaluation A hA geometryA preservation MA
  evaluationA stability composition unitCoherence associativity comparison symmetry
local notation "primeAlong0" => primeRationalWeilAlongHom0BilinearMap preservation composition
  unitCoherence associativity comparison symmetry stability hA geometryA MA evaluationA
  compatibility

include square universality in
/-- At an algebraically closed point where `p` is nonzero, the pairing along a rational
homomorphism to the dual is integral against the integral prime Tate module exactly when the
image under the homomorphism is integral. -/
theorem primeRationalWeilAlongHom0BilinearMap_integral_iff_of_ne_zero
    {K : Type u} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S) (hp : (p : K) ≠ 0)
    (lam : Hom0 A DA) (y : Tate.PrimeAdic.Rational A (Over.mk s) p) :
    (∀ x : Tate.PrimeAdic.Integral A (Over.mk s) p,
      primeAlong0 (Over.mk s) p lam (GroupScheme.Tate.PrimeAdic.toRational A.toGrp (Over.mk s) p x)
          y ∈ LinearMap.range (TateTwist.toRational Γ((Over.mk s).left, ⊤) p)) ↔
      Tate.PrimeAdic.rationalHomMap (Over.mk s) p lam y ∈
        GroupScheme.Tate.PrimeAdic.integralImage GD (Over.mk s) p := by
  rw [← primeWeilIntegralDual_eq_integralImage_of_ne_zero preservation composition unitCoherence
    associativity comparison symmetry stability hA MA evaluationA compatibility p
    square universality geometryA s hp, mem_primeWeilIntegralDual]
  rfl

include square universality in
/-- **Self-duality of the prime Tate lattice in every characteristic.** At an algebraically
closed point where `p` is nonzero, the prime Tate lattice is self-dual for the form of a
prime-to-`p` quasi-isogeny to the dual, in particular for a prime-to-`p` polarization. -/
theorem primeRationalWeilAlongHom0BilinearMap_selfDual_of_homP_of_ne_zero
    {K : Type u} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S) (hp : (p : K) ≠ 0)
    (lam : HomP p A DA) (hlam : IsPrimeToPQuasiIsogeny p lam)
    (y : Tate.PrimeAdic.Rational A (Over.mk s) p) :
    (∀ x : Tate.PrimeAdic.Integral A (Over.mk s) p,
      primeAlong0 (Over.mk s) p (homPToHom0 p A DA lam)
          (GroupScheme.Tate.PrimeAdic.toRational A.toGrp (Over.mk s) p x) y ∈
        LinearMap.range (TateTwist.toRational Γ((Over.mk s).left, ⊤) p)) ↔
      y ∈ GroupScheme.Tate.PrimeAdic.integralImage A.toGrp (Over.mk s) p := by
  rw [primeRationalWeilAlongHom0BilinearMap_integral_iff_of_ne_zero preservation composition
    unitCoherence associativity comparison symmetry stability hA MA evaluationA compatibility p
    square universality geometryA s hp]
  exact Tate.PrimeAdic.rationalHomMap_mem_integralImage_iff p (Over.mk s) hlam y

end Langlands.AbelianScheme
