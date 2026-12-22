import Langlands.Endoscopy.Classification.LocalPrincipalNormIncidence
import Langlands.Endoscopy.Classification.AubertPacketRows

/-! # Rational norm classes in the saturated family of matching rows -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme SimultaneousTransfer
open scoped PointInstances
universe u g r

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {A : LocalGroup.{g}} {θ : MulAut A.X}
    {dg : MeasureTheory.Measure (rationalPoints G)} [dg.IsHaarMeasure]

/-- Inverse coordinates of the twisted orbit chart. -/
def OrbitChart.sourceModel {α : G ≅ G}
    (C : OrbitChart (Rational.group dg) A (rationalPoints.mapEquiv α) θ) : OrbitModel A θ α where
  e := C.e.symm.toMulEquiv
  action x y := by
    change C.e.symm (x⁻¹ * y * θ x) =
      (C.e.symm x)⁻¹ * C.e.symm y * rationalPoints.mapEquiv α (C.e.symm x)
    apply C.e.injective
    rw [C.e.apply_symm_apply, map_mul, map_mul, map_inv, C.twist,
      C.e.apply_symm_apply, C.e.apply_symm_apply]

/-- Inverse coordinates of the ordinary orbit chart. -/
def OrbitChart.targetModel
    (J : OrbitChart (Rational.group dg) A 1 1) : OrbitModel A 1 (Iso.refl G) where
  e := J.e.symm.toMulEquiv
  action x y := by
    change J.e.symm (x⁻¹ * y * x) =
      (J.e.symm x)⁻¹ * J.e.symm y * rationalPoints.map (𝟙 G) (J.e.symm x)
    rw [map_mul, map_mul, map_inv]
    exact congrArg ((J.e.symm x)⁻¹ * J.e.symm y * ·)
      (Category.comp_id (J.e.symm x : rationalPoints G)).symm
end

/-- After allowing changes of rational representatives, the source and
target lists are still transversals and the transfer factors are unchanged
on each rational source class. -/
def NormRowsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {P : Source α} {E : Auxiliary (Iso.refl H) (Iso.refl H)} {S : Stable E}
    {N : NormData α (Iso.refl H)} (M : Rational.MatchingData N P S)
    {A : LocalGroup.{g}} {B : LocalGroup.{r}} {θ : MulAut A.X}
    [SecondCountableTopology A.X] [SecondCountableTopology B.X]
    (C : OrbitChart (Rational.group P.dg) A (rationalPoints.mapEquiv α) θ)
    (J : OrbitChart (Rational.group S.dg) B 1 1),
    ∀ R ∈ saturation (Row.push C J '' M.fixed), ∃ δ : N.rows E,
      R.OverNorm N C.sourceModel J.targetModel δ.val.val ∧
      Weighted.MatchingRepresentatives (rationalTwist α) ⊤ (N.locus E δ.val)
        (fun x : R.source => C.e.symm x.val.point) ∧
      Weighted.MatchingRepresentatives (rationalTwist (Iso.refl H)) ⊤
        {y | geometricConjugate (Iso.refl H) δ.val.val y}
        (fun y : R.target => J.e.symm y.val.point) ∧
      ∀ x : R.source, (R.factor x.val : ℂ) =
        N.twistRoot * N.extend E M.factors.Δ δ.val (C.e.symm x.val.point)

end Langlands.Endoscopy.Classification.PrincipalCuts
