import Langlands.Shimura.PEL.HarrisKottwitzFrobeniusAlgebra
import Langlands.Shimura.PEL.HarrisKottwitzAwayOperatorFrame

/-! # The polynomial of virtual Frobenius from an away frame -/

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

private local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

namespace Langlands.Shimura.PEL.KottwitzPointCount
open Global Global.PrimeToFiniteAdeleCoordinates Langlands.AbelianScheme
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule

open NumberField Global.AdelicFunctoriality KottwitzUnramified PlaceTensor
namespace FrobeniusAlgebra
variable {p : ℕ} {preservation : pullbackTensorComparisonIsIsoStatement.{0}}
  {composition : PullbackTensorCompositionStatement.{0}}
  {unitCoherence : PullbackTensorUnitCoherenceStatement.{0}}
  {associativity : ExplicitPullbackTensorAssociativityStatement.{0}}
  {comparison : TensorMonoidalLeftUnitorComparisonStatement.{0}}
  {symmetry : PullbackTensorSymmetryStatement.{0}}
  {stability : PicardZeroPullbackStatement.{0}}
  {k : Type} [Field k] {A : AbelianScheme (Spec (CommRingCat.of k))}
  {hA : HasDualScheme A} {geometryA : DualSchemeGeometry A hA}
  {MA : LineBundle ((relativeSpace A.X.hom).obj (dualScheme A hA))}
  {evaluationA : tensorObj (poincareFamily A hA).obj.carrier MA.obj ≅
    structureSheaf ((relativeSpace A.X.hom).obj (dualScheme A hA))}
  {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
  {lam : Hom0 A (dualAbelianSchemeFromEvaluation A hA geometryA preservation MA
    evaluationA stability composition unitCoherence associativity comparison symmetry)}
  {h : RationalProfiniteIntegerAdeleComparison}
  {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
  {B : Type} [Ring B] [Algebra ℚ B] {i : B →ₐ[ℚ] Rationalization.End A}
  {ψ : LinearMap.BilinForm ℚ B} [Module.Finite ℚ B]
  (hp : p ≠ 0)
  (ξ : AwayWeilHom0Frame p hAway preservation composition unitCoherence
    associativity comparison symmetry stability hA geometryA MA evaluationA compatibility (Over.mk (𝟙 _)) lam
    B i B ψ)
  {K : Type} [Field K] [NumberField K] [Algebra K B] [IsScalarTower ℚ K B]
  {π : End0 A} (D : FrobeniusAlgebra K i π) (v : PrimeToFinitePlace p)

local notation "ℓ" => (placePrime p v : ℕ)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "ρ" => Tate.PrimeAdic.rationalEndAction pt ℓ A
local notation "Af" => PrimeToFiniteAdeles p

/-- The commuting algebra in the coordinates of the prime restriction of the away frame. -/
def localFrame : RegularFrame ((ρ).comp i) ((ρ).comp D.inclusion) where
  frame := awayOperatorEquiv hp ξ v
  left := awayOperatorEquiv_left hp ξ v
  commute y z := (D.commute y z).map (ρ)

/-- The completed algebra homomorphism in these coordinates. -/
def awayMap : CenterMap v.1 K D.carrier B :=
  (D.localFrame hp ξ v).centerMap (𝔭 := v.1) (placeEquiv p v)
    (fun z => congrArg (ρ) (D.center z))

theorem awayMap_injective [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0) :
    Function.Injective (D.awayMap hp ξ v).hom :=
  (D.localFrame hp ξ v).centerMap_injective (𝔭 := v.1) (placeEquiv p v)
    (fun z => congrArg (ρ) (D.center z)) (tate_lift_injective A ℓ D.inclusion hℓ D.injective)

variable (x : PrimeToFiniteAdeles p ⊗[ℚ] B)
  (hx : Tate.rationalHomMap (Over.mk (𝟙 (Spec (CommRingCat.of k))))
    (fun m => m.Coprime p) π.asHom (ξ.1 1) = ξ.1 x)
include hp hx

theorem awayMap_gen : (D.awayMap hp ξ v).hom (1 ⊗ₜ[ℚ] D.gen) =
    AlgebraInvolution.changeCoefficients (eval p v) x := by
  apply (D.localFrame hp ξ v).centerMap_eq (𝔭 := v.1) (placeEquiv p v)
    (fun z => congrArg (ρ) (D.center z))
  rw [AlgHom.comp_apply,D.image]
  exact awayOperatorEquiv_right_place hp ξ v π x hx

variable [IsAlgClosed k] {n : ℕ}

theorem polynomial_chart (hℓ : (ℓ : k) ≠ 0) (hd : D.polynomial.natDegree = n)
    (c : PlaceCharts K B v.1 n) (w : FinitePlacesAbove K v.1) :
    (chartEquiv c (AlgebraInvolution.changeCoefficients (eval p v) x) w).charpoly =
      D.polynomial.map (algebraMap K (w.1.adicCompletion K)) := by
  have h := (D.awayMap hp ξ v).charpoly_eq (D.awayMap_injective hp ξ v hℓ) w (c w) D.gen D.adjoin
    (D.degree_eq.symm.trans hd)
  rw [CenterMap.matrix,D.awayMap_gen hp ξ v x hx] at h
  exact h

theorem polynomial_regular [NeZero n] (hℓ : (ℓ : k) ≠ 0)
    (c : PlaceCharts K B v.1 n) (w : FinitePlacesAbove K v.1)
    (hr : (chartEquiv c (AlgebraInvolution.changeCoefficients (eval p v) x) w).charpoly.Separable) :
    D.polynomial.natDegree = n ∧ D.polynomial.Separable := by
  have hm : ((D.awayMap hp ξ v).matrix w (c w) D.gen).charpoly.Separable := by
    rw [CenterMap.matrix,D.awayMap_gen hp ξ v x hx]; exact hr
  have hd := D.degree_eq.trans ((D.awayMap hp ξ v).regular_degree
    (D.awayMap_injective hp ξ v hℓ) w (c w) D.gen D.adjoin hm)
  rw [D.polynomial_chart hp ξ v x hx hℓ hd c w,Polynomial.separable_map] at hr
  exact ⟨hd,hr⟩

end FrobeniusAlgebra
end Langlands.Shimura.PEL.KottwitzPointCount
