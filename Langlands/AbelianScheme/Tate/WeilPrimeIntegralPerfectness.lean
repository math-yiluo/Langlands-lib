import Langlands.AbelianScheme.Tate.WeilIntegralPerfectness
import Langlands.AbelianScheme.Tate.WeilPrimeAwaySplit

/-! # Integral perfectness of the prime-adic Weil pairing -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace Langlands.TateTwist.Divisibility

variable (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime]

/-- Rationalization of the full integral twist rationalizes each split component. -/
theorem rationalPrimeAwayEquiv_toRational (x : Full R) :
    rationalPrimeAwayEquiv R p (toRational R (fun _ => True) x) =
      (TateTwist.toRational R p (fullToPrime R p x),
        toRational R (fun n => n.Coprime p) (restrictAway R p x)) := by
  apply Prod.ext
  · exact rationalToPrime_toRational R (fun _ => True) p (fun _ => trivial) x
  · exact rationalRestrictAway_toRational R p x

/-- The prime and away twist components are integral exactly when the full twist is. -/
theorem rationalPrimeAwayEquiv_mem_integralImage (x : RationalFull R) :
    x ∈ LinearMap.range (toRational R (fun _ => True)) ↔
      (rationalPrimeAwayEquiv R p x).1 ∈ LinearMap.range (TateTwist.toRational R p) ∧
      (rationalPrimeAwayEquiv R p x).2 ∈
        LinearMap.range (toRational R (fun n => n.Coprime p)) := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [rationalPrimeAwayEquiv_toRational]
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    let e := integralPrimeAwayEquiv R p
    let z := e.symm (a, b)
    have hza : fullToPrime R p z = a := congrArg Prod.fst (e.apply_symm_apply (a, b))
    have hzb : restrictAway R p z = b := congrArg Prod.snd (e.apply_symm_apply (a, b))
    refine ⟨z, (rationalPrimeAwayEquiv R p).injective ?_⟩
    rw [rationalPrimeAwayEquiv_toRational, hza, hzb]
    exact Prod.ext ha hb

end Langlands.TateTwist.Divisibility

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
local notation "primePair" => primeRationalWeilBilinearMap preservation composition
  unitCoherence associativity comparison symmetry stability hA MA evaluationA compatibility
local notation "rationalPair" => rationalWeilBilinearMap preservation composition
  unitCoherence associativity comparison symmetry stability hA MA evaluationA compatibility

/-- The rational dual prime vectors pairing integrally with the integral prime Tate module. -/
def primeWeilIntegralDual (T : Over S) :
    Submodule ℤ_[p] (GroupScheme.Tate.PrimeAdic.Rational GD T p) :=
  ⨅ x : GroupScheme.Tate.PrimeAdic.Integral A.toGrp T p,
    (LinearMap.range (TateTwist.toRational Γ(T.left, ⊤) p)).comap
      ((primePair T p (GroupScheme.Tate.PrimeAdic.toRational A.toGrp T p x)).restrictScalars ℤ_[p])

local notation "primeDual" => primeWeilIntegralDual preservation composition unitCoherence
  associativity comparison symmetry stability hA MA evaluationA compatibility p

theorem mem_primeWeilIntegralDual (T : Over S)
    (y : GroupScheme.Tate.PrimeAdic.Rational GD T p) :
    y ∈ primeDual T ↔
      ∀ x : GroupScheme.Tate.PrimeAdic.Integral A.toGrp T p,
        primePair T p (GroupScheme.Tate.PrimeAdic.toRational A.toGrp T p x) y ∈
          LinearMap.range (TateTwist.toRational Γ(T.left, ⊤) p) := by
  simp only [primeWeilIntegralDual, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.restrictScalars_apply]

variable (square : MumfordBundlePicardZeroStatement.{u})
  (universality : PicardZeroUniversalBaseChangeStatement.{u})
  (geometryA : DualSchemeGeometry A hA)
  (hu : ∀ k : GroupScheme.Tate.Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))
  {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] (s : Spec (.of K) ⟶ S)

include square universality geometryA hu in
/-- At an algebraically closed characteristic-zero point, the Weil dual lattice is
the integral Tate module of the dual abelian scheme. -/
theorem primeWeilIntegralDual_eq_integralImage :
    primeDual (Over.mk s) = GroupScheme.Tate.PrimeAdic.integralImage GD (Over.mk s) p := by
  let T := Over.mk s
  let e := GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv GD T p
  ext y
  rw [mem_primeWeilIntegralDual]
  constructor
  · intro hy
    let z := e.symm (y, 0)
    have hzp : GroupScheme.Tate.PrimeComparison.rationalFullToPrime GD T p z = y :=
      congrArg Prod.fst (e.apply_symm_apply (y, 0))
    have hza : GroupScheme.Tate.rationalRestrictAway GD T p z = 0 :=
      congrArg Prod.snd (e.apply_symm_apply (y, 0))
    have hz : z ∈ weilIntegralDual preservation composition unitCoherence
        associativity comparison symmetry stability hA MA evaluationA compatibility T := by
      intro x
      let xq := GroupScheme.Tate.toRational A.toGrp T (fun _ => True) x
      change rationalPair T (fun _ => True) xq z ∈
        LinearMap.range (TateTwist.Divisibility.toRational Γ(T.left, ⊤) (fun _ => True))
      rw [TateTwist.Divisibility.rationalPrimeAwayEquiv_mem_integralImage Γ(T.left, ⊤) p]
      constructor
      · rw [TateTwist.Divisibility.rationalPrimeAwayEquiv_fst,
          rationalFullToPrime_rationalWeilBilinearMap, hzp]
        exact (GroupScheme.Tate.PrimeComparison.rationalToPrime_toRational A.toGrp T
          (fun _ => True) p (fun _ => trivial) x).symm ▸
          hy (GroupScheme.Tate.PrimeComparison.fullToPrime A.toGrp T p x)
      · rw [TateTwist.Divisibility.rationalPrimeAwayEquiv_snd,
          rationalRestrictAway_rationalWeilBilinearMap, hza, map_zero]
        exact Submodule.zero_mem _
    rw [weilIntegralDual_eq_range preservation composition unitCoherence
      associativity comparison symmetry stability hA MA evaluationA compatibility
      square universality geometryA hu s] at hz
    have hz' := ((GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv_mem_integralImage
      GD T p z).mp hz).1
    rw [GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv_fst, hzp] at hz'
    exact hz'
  · rintro ⟨z, rfl⟩ x
    rw [primeRationalWeilBilinearMap_toRational]
    exact LinearMap.mem_range_self _ _

local notation "DA" => dualAbelianSchemeFromEvaluation A hA geometryA preservation MA
  evaluationA stability composition unitCoherence associativity comparison symmetry
local notation "primeAlong0" => primeRationalWeilAlongHom0BilinearMap preservation composition
  unitCoherence associativity comparison symmetry stability hA geometryA MA evaluationA
  compatibility (Over.mk s) p

include square universality hu in
/-- Testing the prime form along a rational homomorphism for integral values detects
integrality of its image in the dual Tate module. -/
theorem primeRationalWeilAlongHom0BilinearMap_integral_iff (lam : Hom0 A DA)
    (y : Tate.PrimeAdic.Rational A (Over.mk s) p) :
    (∀ x : Tate.PrimeAdic.Integral A (Over.mk s) p,
      primeAlong0 lam (GroupScheme.Tate.PrimeAdic.toRational A.toGrp (Over.mk s) p x) y ∈
        LinearMap.range (TateTwist.toRational Γ((Over.mk s).left, ⊤) p)) ↔
      Tate.PrimeAdic.rationalHomMap (Over.mk s) p lam y ∈
        GroupScheme.Tate.PrimeAdic.integralImage GD (Over.mk s) p := by
  rw [← primeWeilIntegralDual_eq_integralImage preservation composition unitCoherence
    associativity comparison symmetry stability hA MA evaluationA compatibility p
    square universality geometryA hu s, mem_primeWeilIntegralDual]
  rfl

end Langlands.AbelianScheme
