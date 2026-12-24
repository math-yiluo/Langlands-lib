import Langlands.Endoscopy.Classification.LocalPrincipalNormFamily
import Langlands.Endoscopy.Classification.LocalPrincipalLeviRatio
import Langlands.Endoscopy.Classification.LocalPrincipalVolumes
import Langlands.Endoscopy.SimultaneousTransfer.LeviFiberTranslation

/-! # Central motion from a pair of rational Levi charts -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme SimultaneousTransfer
open scoped PointInstances
universe u g r m n

/-- Agreement of the group, twisted space and radical coordinates. -/
structure LeviModel {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine M.X.left] {α : G ≅ G} {β : M ≅ M}
    {A : LocalGroup.{g}} {I : LocalGroup.{m}} {θ : MulAut A.X} {τ : MulAut I.X}
    (L : LeviCoordinates α β) (D : Descent A θ I τ)
    (C : OrbitModel A θ α) (B : OrbitModel I τ β) : Prop where
  continuous : Continuous B.e
  group : ∀ x, C.e (D.chart.i x) = L.chart.i (B.e x)
  point : ∀ x, C.e (D.chart.j x) = L.chart.j (B.e x)
  radical : ∀ x, x ∈ D.chart.U ↔ C.e x ∈ L.chart.U

/-- Geometric representatives on the two Levi spaces, with the target
representative rational. The parameters are based at `t`. -/
def NormLine {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G H M K : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine M.X.left] [IsAffine K.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {β : M ≅ M} (N : NormData α (Iso.refl H))
    (E : Auxiliary (Iso.refl H) (Iso.refl H)) (L : LeviCoordinates α β)
    (Q : LeviCoordinates (Iso.refl H) (Iso.refl K))
    (X : Set (rationalPoints (geometricGroup M))) (Y : Set (rationalPoints (geometricGroup K)))
    (z : Fˣ → rationalPoints M) (w : Fˣ → rationalPoints K) (t : Fˣ) : Prop :=
  ∀ δ : N.rows E,
    (∃ y ∈ LeviCoordinates.rationalPart Y, geometricConjugate (Iso.refl H) δ.val.val (Q.chart.j y)) →
    ∃ (p : Regular (geometricTwist β)) (q : Q.regular),
      p.val ∈ X ∧ q.val.val ∈ LeviCoordinates.rationalPart Y ∧
      InvariantClass α (L.geometricInclusion p.val) ∧
      Nonempty (RegularModel (geometricTwist α) (L.geometricInclusion p.val)) ∧
      N.chart.Related (baseChangeBasePoint (toAlgebraicClosure F) H (E.project δ.val.val))
        (L.geometricInclusion p.val) ∧
      geometricConjugate (Iso.refl H) δ.val.val (Q.ambient q).val ∧
      ∃ P : Polynomial F, P.eval (t : F) ≠ 0 ∧ ∀ a : Fˣ, P.eval (a : F) ≠ 0 →
        let p' := baseChangeBasePoint (toAlgebraicClosure F) M (z (a / t)) * p.val
        let y := Q.chart.j (w (a / t) * q.val.val)
        Nonempty (RegularModel (geometricTwist α) (L.geometricInclusion p')) ∧
        Nonempty (RegularModel (Iso.refl H) y) ∧ N.Strong (E.project y) ∧
        N.chart.Related (baseChangeBasePoint (toAlgebraicClosure F) H (E.project y))
          (L.geometricInclusion p')

/-- Geometric central motion transports both measured lists, including
the empty list on the twisted side. -/
def MeasuredMotionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G H M K : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    [IsAffine K.X.left] [LocallyOfFiniteType K.X.hom] [IsAffineHom K.X.hom]
    {α : G ≅ G} {β : M ≅ M}
    {P : Source α} {E : Auxiliary (Iso.refl H) (Iso.refl H)} {S : Stable E}
    {N : NormData α (Iso.refl H)} (A : Rational.MatchingData N P S)
    (L : LeviCoordinates α β) (Q : LeviCoordinates (Iso.refl H) (Iso.refl K))
    {U : LocalGroup.{g}} {V : LocalGroup.{r}} {θ : MulAut U.X}
    {I : LocalGroup.{m}} {J : LocalGroup.{n}} {τ : MulAut I.X}
    [SecondCountableTopology U.X] [SecondCountableTopology V.X]
    [SecondCountableTopology I.X] [SecondCountableTopology J.X]
    (C : OrbitChart (Rational.group P.dg) U (rationalPoints.mapEquiv α) θ)
    (B : OrbitChart (Rational.group S.dg) V 1 1)
    (D : Descent U θ I τ) (D' : Descent V 1 J 1)
    (i : OrbitModel I τ β) (j : OrbitModel J 1 (Iso.refl K))
    (X : Set (rationalPoints (geometricGroup M))) (Y : Set (rationalPoints (geometricGroup K)))
    (z : Fˣ →ₜ* Subgroup.center I.X) (w : Fˣ →ₜ* Subgroup.center J.X) (t : Fˣ),
    FullMeasures P → S.TorusMeasures →
    LeviModel L D C.sourceModel i → LeviModel Q D' B.targetModel j →
    L.GeometricChamber X → Q.GeometricChamber Y →
    (∀ a, i.e (z a).val ∈ (center M).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F))))) →
    (∀ a, j.e (w a).val ∈ (center K).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F))))) →
    NormLine N E L Q X Y (fun a => i.e (z a).val) (fun a => j.e (w a).val) t →
    MeasuredMotion D D' (saturation (Row.push C B '' A.fixed))
      (i.e ⁻¹' LeviCoordinates.rationalPart X) (j.e ⁻¹' LeviCoordinates.rationalPart Y) z w t

end Langlands.Endoscopy.Classification.PrincipalCuts
