import Langlands.Geometry.Building.TameDescent.TameLiftedGroups
import Langlands.Geometry.Building.TorusFiltration.Points
import Langlands.GroupScheme.Torus.BaseChange

/-! # From a depth gap on a torus to failure in apartment lifts -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building.WildNormOne

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 100000

/-- Exact lower depth `1/4` and upper depth at least `1` on the same point,
measured in the two intrinsic minimal congruent filtrations. -/
def HasDepthGap (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (l : Type) [Field l] [ValuativeRel l] [TopologicalSpace l]
    [IsNonarchimedeanLocalField l] [Algebra F l]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (x : rationalPoints T.toGrp) : Prop :=
  let U := (CommGroupScheme.baseChange (baseMap F l)).obj T
  ∃ (_ : IsAffineHom T.toGrp.X.hom) (hT : IsTorus T.toGrp)
    (_ : IsAffine (torusUnramifiedBaseChange F T).X.left)
    (_ : IsAffine (torusUnramifiedBaseChange l U).X.left),
    (∀ r : ℝ≥0, x ∈ minimalCongruentBasePoints F T (IsTorus.baseChange hT) r ↔ r ≤ 1 / 4) ∧
    rationalExtend F l T.toGrp x ∈ minimalCongruentBasePoints l U
      (IsTorus.baseChange (show IsTorus U.toGrp from IsTorus.baseChange hT)) 1

/-- A single set of witnesses to the failure of the preimage equality in
`TameLiftedGroupsStatement` with index three and both translates equal to one. -/
def HasLiftFailure (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (l : Type) [Field l] [ValuativeRel l] [TopologicalSpace l]
    [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l] [IsGalois F l]
    (G : GroupScheme (Spec (CommRingCat.of F))) (x : rationalPoints G) : Prop :=
  IsValuationExtension F l ∧ IsRamificationIndex F l 3 ∧ ¬ ringChar 𝓀[F] ∣ 3 ∧
  ∃ 𝔅 : KPBuildingAssignment.{0}, 𝔅.IsValid ∧ 𝔅.SatisfiesUnramifiedDescent ∧
  let K : Type := inertiaFixedField F
  let L : Type := inertiaFixedField l
  ∃ (_ : Algebra F L) (_ : IsScalarTower F l L) (_ : Algebra K L),
  letI : Module K L := Algebra.toModule
  letI : SMul K L := Algebra.toSMul
  ∃ (_ : IsScalarTower F K L) (_ : FiniteDimensional K L) (_ : IsGalois K L)
    (_ : IsCyclic (L ≃ₐ[K] L)),
  Module.finrank K L = 3 ∧
  (∀ a : Kˣ, IntegerValuation.order (MaximalUnramified.valuation l)
      (Units.map (algebraMap K L).toMonoidHom a) =
    (3 : ℝ) * IntegerValuation.order (MaximalUnramified.valuation F) a) ∧
  ∃ (_ : IsAffineHom G.X.hom) (hG : IsConnectedReductive G)
    (ρ : (l ≃ₐ[F] l) →* Equiv.Perm (𝔅.baseChangeBuilding F l G hG))
    (emb : 𝔅.building F G hG → 𝔅.baseChangeBuilding F l G hG),
  𝔅.IsGaloisBuildingAction F l G hG ρ ∧ 𝔅.IsTameDescentEmbedding F l G hG 3 ρ emb ∧
  let P := (𝔅.datum F G hG).base
  let Q := (𝔅.datum l (baseChanged F l G) (isConnectedReductive_baseChanged F l G hG)).base
  ∃ (t : P.UnramifiedComparisonTorus) (A : t.ApartmentLift)
    (t' : Q.UnramifiedComparisonTorus) (B : t'.ApartmentLift)
    (p : P.Apartment) (z : Q.Apartment),
  emb ((1 : rationalPoints G) • P.apartmentMap p) =
    (1 : rationalPoints (baseChanged F l G)) • Q.apartmentMap z ∧
  ∀ r : ℝ≥0, 1 / 4 < r → r ≤ 1 / 3 →
    let M := (A.buildingData.minimalCongruentMoyPrasad A.centralizer_isTorus (A.e p) r).map
      (rationalPoints.map ((baseChanged F K G).innerIso (rationalExtend F K G 1)).hom)
    let N := (B.buildingData.minimalCongruentMoyPrasad B.centralizer_isTorus (B.e z) (3 * r)).map
      (rationalPoints.map (liftedTameIso F l K L G 1).hom)
    rationalExtend F K G x ∈ N.comap (rationalExtend K L (baseChanged F K G)) ∧
    rationalExtend F K G x ∉ M

/-- A depth gap on a torus under a tame extension of index three suffices
for a simultaneous family of counterexamples to the lifted comparison. -/
def LiftFailureStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (l : Type) [Field l] [ValuativeRel l] [TopologicalSpace l]
    [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l] [IsGalois F l]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (x : rationalPoints T.toGrp),
    IsValuationExtension F l → IsRamificationIndex F l 3 → ¬ ringChar 𝓀[F] ∣ 3 →
    HasDepthGap F l T x → HasLiftFailure F l T.toGrp x

end Langlands.Geometry.Building.WildNormOne
