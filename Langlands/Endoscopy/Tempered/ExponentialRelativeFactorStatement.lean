import Langlands.Endoscopy.Tempered.ToralSpecializationStatement
import Langlands.Endoscopy.Tempered.RelativeInnerFactorStatement

/-! # The ordinary relative transfer factor on two exponential pairs -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open Weighted Weighted.RationalLie LieTrace LieTrace.OrdinaryContext LieKernel TransferFactor
open Filter _root_.Topology ChartRows
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

namespace ChartRows.GroupFactors

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field K] [Algebra F K] [IsSepClosure F K] {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    {C : OrdinaryContext K G S H} {W : Type} [Group W] [TopologicalSpace W] (B : GroupFactors C W)

/-- A torus coordinate for which the given embedding has auxiliary data
that specialize to the differential splitting choices. -/
def Small {T TH : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ S) (hi : IsMaximalTorus i) (iH : TH.toGrp ⟶ H) (f : TH ⟶ T)
    (Z : Space T.toGrp) : Prop :=
  ∃ p a χ χW sT R b RH bH j r rH,
    B.Specializes ⟨T, i, hi, TH, iH, f, p, a, χ, χW, sT, R, b, RH, bH, j, r, rH⟩ Z

/-- The Langlands–Shelstad relative factor, with the inner twist and
the residue-normalized absolute value of the ordinary context. -/
def Relative (h : rationalPoints H) (g : rationalPoints G) (h' : rationalPoints H)
    (g' : rationalPoints G) (r : ℂ) : Prop :=
  IsInnerFormRelativeFactorValue B.D B.q C.sc C.pinSC C.pinS C.pinH C.ell.toAddMonoidHom
    B.pair B.art B.j B.s₀ B.sH (LocalField.residueNormalizedAbsoluteValue F) C.twist C.u
    (rationalCoeffEquiv F H h) (rationalCoeffEquiv F G g)
    (rationalCoeffEquiv F H h') (rationalCoeffEquiv F G g') r

end ChartRows.GroupFactors

/-- The smallness condition holds near zero for each fixed torus with
admissible continuous choices. On two such coordinates, independence of
relative Lie values gives the full relative factor on the group. -/
def ExponentialRelativeFactorStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [NormedField K] [CharZero K] [IsUltrametricDist K] [Algebra F K]
    [IsAlgClosure F K] {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    {C : OrdinaryContext K G S H} {W : Type} [Group W] [TopologicalSpace W]
    (B : GroupFactors C W), IsConnectedReductive G → IsConnectedReductive S →
    IsConnectedReductive H →
    (Continuous (algebraMap F K) → ∀ (A : QuasiSplitChoice F K B.L.untwisted S H)
      (h : Lie.AffinePoints H F), B.Valid h A → ToralAuxiliary B.D B.q B.pair B.s₀ B.sH A →
      letI : IsAffineHom A.torus.toGrp.X.hom := A.isMaximal.2.1.isAffineHom
      ∀ᶠ Z in 𝓝 (0 : Space A.torus.toGrp),
        B.Small A.inclusion A.isMaximal A.inclusionH A.embedding Z) ∧
    (∀ {y y' : Space H} {x x' : Space G} (d : C.Diagram y x) (d' : C.Diagram y' x')
        (h h' : rationalPoints H) (g g' : rationalPoints G) (v : ℂ),
        IsLieExponential H y h → IsLieExponential G x g →
        IsLieExponential H y' h' → IsLieExponential G x' g' →
        B.Small d.target.Z.i d.target.Z.maximal d.target.Y.i d.target.a.hom
          (Additive.ofMul d.target.Z.t) →
        B.Small d'.target.Z.i d'.target.Z.maximal d'.target.Y.i d'.target.a.hom
          (Additive.ofMul d'.target.Z.t) →
        RelativeValue d d' v →
        (∀ (e : C.Diagram y x) (e' : C.Diagram y' x') (w : ℂ),
          RelativeValue e e' w → v = w) →
        B.Relative h g h' g'
          (v * (↑(lieDiscriminantFactor F x / lieDiscriminantFactor F y) : ℂ) /
            (↑(lieDiscriminantFactor F x' / lieDiscriminantFactor F y') : ℂ)))

end Langlands.Endoscopy.Tempered
