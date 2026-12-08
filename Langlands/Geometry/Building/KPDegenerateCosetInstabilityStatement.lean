import Langlands.Geometry.Building.KPMoyPrasadGradedLieCoordinates
import Langlands.Geometry.Building.KPNilpotentCoset
import Langlands.BruhatTits.IntegralModels.SpecialFibre
import Langlands.GroupScheme.MatrixRepresentation.SchemeAction
import Langlands.GroupScheme.Rational.ValuedRepresentationBaseChange
import Langlands.GroupScheme.SchemeActionOrbit

/-! # Instability of Moy–Prasad Lie cosets

Kaletha–Prasad, Proposition 13.6.7, second assertion, and Proposition 13.7.4(2).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Matrix ValuativeRel
open Langlands.GroupScheme Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building

open ParahoricBuildingData.LieFiltrationData

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
  (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder)
  (x : P.Apartment) {D : RelativeComponentModelData ↥𝒪[F] F G}
  (Q : SpecialFibreQuotientData D)

set_option quotPrecheck false in
local notation "k" => 𝓀[F]
local notation "𝒢" => P.moyPrasadModel hG hP h x
local notation "c" => P.moyPrasadSpecialFibreLieCoordinates hG hP h x
local notation "q" => P.moyPrasadSpecialFibreGradedQuotient hG hP h x

/-- Multiply `X` by `π ^ indexShift r` and take its projected special-fibre coordinates
at the resulting nonnegative depth. The corresponding orbit under the scalar extension
of `ρ` to an algebraic closure of the residue field has `0` in its Zariski closure. -/
def isMoyPrasadLieGradeUnstable (r : ℝ)
    (ρ : MatrixRepresentation Q.quotient (Fin (q (shiftedIndex r)).dimension))
    (π : ↥𝒪[F]) (X : GenericLie 𝒪[F] G) : Prop :=
  let t := shiftedIndex r
  let ρ' := ρ.baseChange (Spec.algebraMap k (AlgebraicClosure k))
  ∃ Y : (𝒢 t).LieModule, (𝒢 t).lieMap Y = (π ^ indexShift r) • X ∧
    let v := (q t).projection *ᵥ (𝒢 t).lieCoordinateReduction (c t) Y
    let z := MatrixRepresentation.constantCoefficientPoint
      (R := CommRingCat.of (AlgebraicClosure k)) (0 : Fin (q t).dimension → AlgebraicClosure k)
    let v' := MatrixRepresentation.constantCoefficientPoint
      (R := CommRingCat.of (AlgebraicClosure k)) (fun i => algebraMap k (AlgebraicClosure k) (v i))
    z.left (IsLocalRing.closedPoint (AlgebraicClosure k)) ∈ closure (ρ'.schemeAction.orbit v')

end ParahoricBuildingData

/-- KP Proposition 13.6.7, second assertion. A degenerate Moy–Prasad Lie coset is
geometrically unstable under the reductive quotient. The identity after precomposition
with `Q.projection` specifies the descended special-fibre action as a scheme representation. -/
def DegenerateLieCosetIsUnstableStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
    (hZ : CentralizerModelStatement.{u}) (hU : AffineRootGroupModelStatement.{u})
    (hOrder : MinimalCongruentOrderStatement.{u}) (hP : P.SatisfiesApartmentAxioms)
    (h : P.MinimalCongruentCentralizerOrder) (x : P.Apartment)
    (D : RelativeComponentModelData ↥𝒪[F] F G) (hD : D.neutral = P.moyPrasadModel hG hP h x 0)
    (Q : SpecialFibreQuotientData D), Q.IsReductiveQuotient →
    let L := P.lieFiltrationData hZ hU hOrder hP
    ∀ r : ℝ,
      let q := P.moyPrasadSpecialFibreGradedQuotient hG hP h x (shiftedIndex r)
      ∀ ρ : MatrixRepresentation Q.quotient (Fin q.dimension),
        Q.projection ≫ ρ =
          eqToHom (congrArg (fun M => IntegralModel.specialFibre M) hD) ≫ q.representation →
        ∀ (π : ↥𝒪[F]), Irreducible π →
          ∀ X ∈ L.lieFiltrationReal x r,
            IsDegenerateLieCoset (L.lieFiltrationPlusReal x r) X →
              P.isMoyPrasadLieGradeUnstable hG hP h x Q r ρ π X

/-- KP Proposition 13.7.4(2). Geometric instability under the descended reductive
quotient action is equivalent to degeneracy of the Moy–Prasad Lie coset. -/
def LieCosetUnstableIffDegenerateStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
    (hZ : CentralizerModelStatement.{u}) (hU : AffineRootGroupModelStatement.{u})
    (hOrder : MinimalCongruentOrderStatement.{u}) (hP : P.SatisfiesApartmentAxioms)
    (h : P.MinimalCongruentCentralizerOrder) (x : P.Apartment)
    (D : RelativeComponentModelData ↥𝒪[F] F G) (hD : D.neutral = P.moyPrasadModel hG hP h x 0)
    (Q : SpecialFibreQuotientData D), Q.IsReductiveQuotient →
    let L := P.lieFiltrationData hZ hU hOrder hP
    ∀ r : ℝ,
      let q := P.moyPrasadSpecialFibreGradedQuotient hG hP h x (shiftedIndex r)
      ∀ ρ : MatrixRepresentation Q.quotient (Fin q.dimension),
        Q.projection ≫ ρ =
          eqToHom (congrArg (fun M => IntegralModel.specialFibre M) hD) ≫ q.representation →
        ∀ (π : ↥𝒪[F]), Irreducible π →
          ∀ X ∈ L.lieFiltrationReal x r,
            P.isMoyPrasadLieGradeUnstable hG hP h x Q r ρ π X ↔
              IsDegenerateLieCoset (L.lieFiltrationPlusReal x r) X

end Langlands.Geometry.Building
