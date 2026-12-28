import Langlands.Endoscopy.Tempered.SmallQuasiSplitPartStatement
import Langlands.Endoscopy.LieTrace.OrdinaryGeometry

/-! # Admissible choices for small exponential pairs on a fixed torus -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open Weighted Weighted.RationalLie TransferFactor LieTrace Filter _root_.Topology Data Parameter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

namespace ChartRows

variable {F K : Type} [Field F] [Field K] [Algebra F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]

/-- Fixed data for computing the group factors with the same element of
the pinned dual torus as in the ordinary Lie context. -/
structure GroupFactors (C : OrdinaryContext K G S H) (W : Type) [Group W]
    [TopologicalSpace W] where
  L : Generic.MatrixLGroup W
  D : StandardEndoscopicDatum L
  q : W →* (K ≃ₐ[F] K)
  pair : TorusPairingFamily F K W
  art : Subgroup W → W → Kˣ
  j : PinnedDualTorus C.pinH →* ComplexGL L.n
  s₀ : W → ComplexGL L.n
  sH : W → ComplexGL L.n
  compatible : ∀ t, C.jH t = C.datum.s → j t = D.s

namespace GroupFactors

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    {C : OrdinaryContext K G S H} {W : Type} [Group W] [TopologicalSpace W]
    (B : GroupFactors C W)

/-- Admissibility at the toral image itself in the quasi-split group. -/
def Valid (h : Lie.AffinePoints H F) (A : QuasiSplitChoice F K B.L.untwisted S H) : Prop :=
  IsQuasiSplitChoice B.D B.q C.sc C.pinSC C.pinS C.pinH C.ell.toAddMonoidHom
    B.pair B.art B.j B.s₀ B.sH h A.imageInG A

/-- The product of the four factors evaluated on the quasi-split group. -/
def part (A : QuasiSplitChoice F K B.L.untwisted S H) : ℂ :=
  deltaQuasiSplitPart B.D B.q C.sc C.pinSC B.pair B.s₀ B.sH
    (LocalField.residueNormalizedAbsoluteValue F) A

/-- At this torus coordinate, the exponential and any compatible
differential splitting choice give an admissible choice with product `Δ_I Δ_IV`. -/
def Specializes (A : QuasiSplitChoice F K B.L.untwisted S H) (Z : Space A.torus.toGrp) : Prop :=
  letI : IsAffineHom A.torus.toGrp.X.hom := A.isMaximal.2.1.isAffineHom
  ∀ t, IsLieExponential A.torus.toGrp Z t → ∀ p : Lie.AffinePoints A.torusH.toGrp F,
    pointImage A.embedding p = rationalCoeffEquiv F A.torus.toGrp t →
    ∀ a sT I, IsDeltaIValue F K (choiceWithTorus C.sc A.inclusion A.isMaximal)
      C.pinSC a sT I →
    (∀ α ∈ rootFinset K A.inclusion, (a α : K) = torusDifferential K A.torus α Z) →
    (∃ h e, IsConjugatingIso C.pinH A.inclusionH h e ∧
      C.jH (sT.comp (cocharacterTransport C.pinH e A.embedding).toMultiplicative) = C.datum.s) →
    let A' := { withPointData A p a with sT := sT }
    B.Valid (affinePointsTarget _ A.inclusionH (CommAlgCat.of F F) p) A' ∧
    B.part A' = (I : ℂ) * (deltaIVOf K (LocalField.residueNormalizedAbsoluteValue F)
      A.inclusion A.inclusionH A.embedding p : ℂ)

end GroupFactors
end ChartRows

open ChartRows

/-- Sufficiently small exponential points on a fixed torus allow simultaneous
specialization of the group point, the `a`-data and the transported dual element. -/
def ToralSpecializationStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [NormedField K] [CharZero K] [IsUltrametricDist K] [Algebra F K]
    [IsSepClosure F K], Continuous (algebraMap F K) →
    ∀ {G S H : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
      [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
      {C : OrdinaryContext K G S H} {W : Type} [Group W] [TopologicalSpace W]
      (B : GroupFactors C W), IsConnectedReductive S →
      ∀ (A : QuasiSplitChoice F K B.L.untwisted S H) (h : Lie.AffinePoints H F), B.Valid h A →
      ToralAuxiliary B.D B.q B.pair B.s₀ B.sH A →
      letI : IsAffineHom A.torus.toGrp.X.hom := A.isMaximal.2.1.isAffineHom
      ∀ᶠ Z in 𝓝 (0 : Space A.torus.toGrp), B.Specializes A Z

end Langlands.Endoscopy.Tempered
