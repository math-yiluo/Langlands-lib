import Langlands.AbelianScheme.Tate.PrimeAwaySplit
import Langlands.AbelianScheme.Tate.RationalPrimeHom
import Langlands.AbelianScheme.Tate.TwistPrimeAwaySplit
import Langlands.AbelianScheme.Tate.WeilAlongHom0
import Langlands.AbelianScheme.Tate.WeilRationalPrimeAlongHom

/-! # The rational Weil pairing along a homomorphism at a prime and away from it -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace Langlands.AbelianScheme.Tate

open Langlands.GroupScheme

variable {S : Scheme.{u}} (T : Over S) (m : ℕ) {A B : AbelianScheme S}

/-- Away restriction commutes with the Tate map of a rational homomorphism. -/
theorem rationalRestrictAway_homMap (f : Hom0 A B) (y : RationalFull A T) :
    GroupScheme.Tate.rationalRestrictAway B.toGrp T m
        (rationalHomMap T (fun _ => True) f y) =
      rationalHomMap T (fun n => Nat.Coprime n m) f
        (GroupScheme.Tate.rationalRestrictAway A.toGrp T m y) := by
  have hom (g : A ⟶ B) :
      (GroupScheme.Tate.rationalRestrictAway B.toGrp T m).comp
          (rationalMap T (fun _ => True) g) =
        (rationalMap T (fun n => Nat.Coprime n m) g).comp
          (GroupScheme.Tate.rationalRestrictAway A.toGrp T m) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r z
    simp only [LinearMap.comp_apply, rationalMap, GroupScheme.Tate.rationalMap_tmul,
      GroupScheme.Tate.rationalRestrictAway_tmul]
    rfl
  induction f using TensorProduct.inductionOn with
  | tmul q g =>
    simp only [rationalHomMap_tmul, LinearMap.smul_apply, map_smul]
    exact congrArg (fun z => q • z) (LinearMap.congr_fun (hom g) y)
  | add g k hg hk =>
    simp only [_root_.map_add, LinearMap.add_apply, hg, hk]

end Langlands.AbelianScheme.Tate

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.GroupScheme

variable (preservation : pullbackTensorComparisonIsIsoStatement.{u})
  (composition : PullbackTensorCompositionStatement.{u})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{u})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{u})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{u})
  (symmetry : PullbackTensorSymmetryStatement.{u})
  (stability : PicardZeroPullbackStatement.{u})
  {S : Scheme.{u}} [QuasiSeparatedSpace S] {A : AbelianScheme S}
  (hA : HasDualScheme A) (geometryA : DualSchemeGeometry A hA)
  (MA : LineBundle ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (evaluationA : tensorObj (poincareFamily A hA).obj.carrier MA.obj ≅
    structureSheaf ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (compatibility : RelativeFiniteWeilTransitionStatement.{u})
  (T : Over S) (p : ℕ) [Fact p.Prime]

local notation "DA" => dualAbelianSchemeFromEvaluation A hA geometryA preservation MA
  evaluationA stability composition unitCoherence associativity comparison symmetry
local notation "primePair" => primeRationalWeilBilinearMap preservation composition
  unitCoherence associativity comparison symmetry stability hA MA evaluationA compatibility T p

/-- Pull back the rational prime-adic Weil pairing in its second variable. -/
def primeRationalWeilAlongHom0BilinearMap (lam : Hom0 A DA) :
    Tate.PrimeAdic.Rational A T p →ₗ[ℚ_[p]]
      Tate.PrimeAdic.Rational A T p →ₗ[ℚ_[p]] TateTwist.Rational Γ(T.left, ⊤) p :=
  (primePair).compl₂ (Tate.PrimeAdic.rationalHomMap T p lam)

local notation "primeAlong0" => primeRationalWeilAlongHom0BilinearMap preservation composition
  unitCoherence associativity comparison symmetry stability hA geometryA MA evaluationA
  compatibility T p
local notation "rationalAlong0" => rationalWeilAlongHom0BilinearMap preservation composition
  unitCoherence associativity comparison symmetry stability hA geometryA MA evaluationA
  compatibility T
local notation "adelicAlong0" => adelicWeilAlongHom0BilinearMap preservation composition
  unitCoherence associativity comparison symmetry stability hA geometryA MA evaluationA
  compatibility T
local notation "awayAlong0" => awayAdelicWeilAlongHom0BilinearMap preservation composition
  unitCoherence associativity comparison symmetry stability hA geometryA MA evaluationA
  compatibility T

@[simp]
theorem primeRationalWeilAlongHom0BilinearMap_apply (lam : Hom0 A DA)
    (x y : Tate.PrimeAdic.Rational A T p) :
    primeAlong0 lam x y = primePair x (Tate.PrimeAdic.rationalHomMap T p lam y) := rfl

/-- Including an actual dual-valued homomorphism recovers the existing pullback. -/
@[simp]
theorem primeRationalWeilAlongHom0BilinearMap_ofHom (lam : A ⟶ DA) :
    primeAlong0 (Rationalization.ofHom lam) =
      primeRationalWeilAlongHomBilinearMap preservation composition unitCoherence associativity
        comparison symmetry stability hA geometryA MA evaluationA compatibility T p lam := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rw [primeRationalWeilAlongHom0BilinearMap_apply, Tate.PrimeAdic.rationalHomMap_ofHom]
  rfl

/-- Rescaling the rational homomorphism rescales the prime-adic form. -/
theorem primeRationalWeilAlongHom0BilinearMap_smul (q : ℚ) (lam : Hom0 A DA)
    (x y : Tate.PrimeAdic.Rational A T p) :
    primeAlong0 (q • lam) x y = q • primeAlong0 lam x y := by
  simp only [primeRationalWeilAlongHom0BilinearMap_apply, map_smul, LinearMap.smul_apply]
  exact (primePair x).map_smul_of_tower q _

/-- The prime component of the rational pullback is computed on the prime coordinates. -/
theorem rationalFullToPrime_rationalWeilAlongHom0BilinearMap (lam : Hom0 A DA)
    (x y : Tate.RationalFull A T) :
    TateTwist.Divisibility.rationalFullToPrime Γ(T.left, ⊤) p
        (rationalAlong0 lam (fun _ => True) x y) =
      primeAlong0 lam (Tate.PrimeComparison.rationalFullToPrime A T p x)
        (Tate.PrimeComparison.rationalFullToPrime A T p y) := by
  rw [rationalWeilAlongHom0BilinearMap_apply, primeRationalWeilAlongHom0BilinearMap_apply,
    rationalFullToPrime_rationalWeilBilinearMap]
  exact congrArg (primePair _) (Tate.PrimeComparison.rationalFullToPrime_homMap T p lam y)

/-- The away component of the rational pullback is computed on the away coordinates. -/
theorem rationalRestrictAway_rationalWeilAlongHom0BilinearMap (lam : Hom0 A DA) (m : ℕ)
    (x y : Tate.RationalFull A T) :
    TateTwist.Divisibility.rationalRestrictAway Γ(T.left, ⊤) m
        (rationalAlong0 lam (fun _ => True) x y) =
      rationalAlong0 lam (fun n => Nat.Coprime n m)
        (GroupScheme.Tate.rationalRestrictAway A.toGrp T m x)
        (GroupScheme.Tate.rationalRestrictAway A.toGrp T m y) := by
  simp only [rationalWeilAlongHom0BilinearMap_apply]
  rw [rationalRestrictAway_rationalWeilBilinearMap]
  exact congrArg
    (rationalWeilBilinearMap preservation composition unitCoherence associativity comparison
      symmetry stability hA MA evaluationA compatibility T (fun n => Nat.Coprime n m) _)
    (Tate.rationalRestrictAway_homMap T m lam y)

/-- Under the Tate and twist splittings, the full adelic form is the pair of its local forms. -/
theorem rationalPrimeAwayEquiv_adelicWeilAlongHom0BilinearMap (lam : Hom0 A DA)
    (h : Global.RationalProfiniteIntegerAdeleComparison)
    (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (x y : Tate.RationalFull A T) :
    TateTwist.Divisibility.rationalPrimeAwayEquiv Γ(T.left, ⊤) p
        (adelicAlong0 lam (fun _ => True) h x y) =
      (primeAlong0 lam
        (GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv A.toGrp T p x).1
        (GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv A.toGrp T p y).1,
       awayAlong0 lam hAway
        (GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv A.toGrp T p x).2
        (GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv A.toGrp T p y).2) := by
  apply Prod.ext
  · exact rationalFullToPrime_rationalWeilAlongHom0BilinearMap preservation composition
      unitCoherence associativity comparison symmetry stability hA geometryA MA evaluationA
      compatibility T p lam x y
  · exact rationalRestrictAway_rationalWeilAlongHom0BilinearMap preservation composition
      unitCoherence associativity comparison symmetry stability hA geometryA MA evaluationA
      compatibility T lam p x y

end Langlands.AbelianScheme
