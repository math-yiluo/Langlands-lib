import Langlands.Endoscopy.Nonstandard.LaurentModel
import Langlands.Endoscopy.Weighted.LocalOrbitSection
import Langlands.Endoscopy.Weighted.LocalAmbientOrbits

/-! # Comparing a given unramified family with a pinned Laurent twist -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures

open Weighted Langlands.Ngo Langlands.Ngo.Nonstandard RootInduction
open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open Langlands.GroupScheme.GaloisPointComparison Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel _root_.CategoryTheory.MonObj
open ToralTwist

set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] LocalField.Laurent.valuativeRel laurentAlgebra RelativeVector.affine
attribute [local instance] cameral_isAffine cameral_locallyOfFiniteType

/-- The integral ambient model of a supplied unramified family admits a pinned
frame in the character coordinates of its full row. -/
def GivenLaurentFrameStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (k : Type) [Field k] [Algebra k ↥𝒪[F]] {D : BasedDatum.{0,0,0}}
    {Γ : Type} [Group Γ] [Finite Γ] (σ : Γ →* D.datum.Aut) (h : IsLevi D σ Set.univ),
    (∀ g, (σ g).indexEquiv '' D.simple = D.simple) →
    ∀ (π : UnramifiedQuotient F Γ) {V : Type} [NormedAddCommGroup V]
      [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (e : V ≃ₗ[ℝ] RealCocharacters D)
      (U : StableLieFamily h π e) (p : ℕ) [Fact p.Prime] [CharP F p],
      ¬ p ∣ Nat.card D.datum.weylGroup → U.Unramified →
      ∀ (P : EtaleRightTorsor (Spec (CommRingCat.of ↥𝒪[F])) Γ)
        (q : P.F.obj (op (Over.mk (algebraBaseMap F (SeparableClosure F) ≫ Spec.algebraMap ↥𝒪[F] F)))),
        (∀ τ, P.F.map (LocalModel.galoisOver τ).op q =
          P.act q (LocallyConstant.const _ (π.proj τ))) →
        let A := U.Ci (full h)
        Nonempty (PinnedFrame k σ q A.B A.P.torus (A.P.inclusion ≫ A.i)
          (fun x => A.L.weight ((U.A (full h)).restrict.e.symm x)))

/-- The unit sum over the Levi classes agrees with the stable Lie integral in
the ambient group for the transported measure of the ordinary chart torus. -/
def AmbientUnitSectionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {Γ : Type} [Group Γ] [Finite Γ] {D : BasedDatum.{0,0,0}}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)
    (I : RelativeVector C.B.group) (Z : RelativeVector C.G)
    (b : RegularParameter π ρ S) {X : ToralPoint D (SeparableClosure F)} (A : U.OrdinaryChart b X)
    {J : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine J.X.left]
    [LocallyOfFiniteType J.X.hom] (_ : IsTorus J.toGrp) (φ : A.T ≅ J),
    let y := U.ambientBaseVector b
    letI : TopologicalSpace (rationalPoints A.T.toGrp) := rationalPointTopology F A.T.X
    letI : MeasurableSpace (rationalPoints A.T.toGrp) := borel _
    letI : TopologicalSpace (rationalPoints J.toGrp) := rationalPointTopology F J.X
    letI : MeasurableSpace (rationalPoints J.toGrp) := borel _
    ∀ (dt : pointMeasure A.T), dt.IsHaarMeasure →
      (∃ f : (U.family.data b).TorusIdentifications A.T,
        LieSumData.InducedByTorus f dt (U.family.measures b)) →
    ∃ (j : (J.toGrp : GroupScheme (Spec (CommRingCat.of F))) ≅
        fibreGroup Z.adjointAction (lieSectionEquiv Z y)) (hf : LieSection.FiniteClasses Z y)
        (dt' : pointMeasure J) (_ : dt'.IsHaarMeasure),
      dt' = dt.map (rationalPoints.map (CommGroupScheme.groupHom φ.hom)) ∧
      (U.family.data b).unitOrbitalSum (U.family.measures b) =
        (LieSection.ofTangent C.redG C.B I Z y j hf).orbital dt'

local notation "BC" k => CommGroupScheme.baseChange
  (algebraBaseMap (LaurentSeries k) (SeparableClosure (LaurentSeries k)))

/-- For any supplied unramified family at the full Levi, realize its stable
value on an integral parameter using the cameral torus and the pinned orbit. -/
def GivenLaurentHalfStatement : Prop :=
  ∀ {D : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] [Finite Γ] (σ : Γ →* D.datum.Aut)
    {S : Set D.I} (h : IsLevi D σ S), S = Set.univ →
    ∀ (k : Type) [Field k] [Finite k], GoodCharacteristic k D.base →
    (∀ g, (σ g).indexEquiv '' D.simple = D.simple) →
    ∀ (π : UnramifiedQuotient (LaurentSeries k) Γ) {V : Type} [NormedAddCommGroup V]
      [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (e : V ≃ₗ[ℝ] RealCocharacters D)
      (U : StableLieFamily h π e) (p : ℕ) [Fact p.Prime] [CharP (LaurentSeries k) p],
      GroupGoodAt D σ p → U.Unramified →
      ∀ (P : EtaleRightTorsor (Spec (CommRingCat.of ↥𝒪[LaurentSeries k])) Γ)
        (q : P.F.obj (op (geometricTest (laurentPoint k) (SeparableClosure (LaurentSeries k))))),
        (∀ τ, P.F.map (LocalModel.galoisOver τ).op q =
          P.act q (LocallyConstant.const _ (π.proj τ))) →
      ∀ (M : ToralTwist (Spec.algebraMap k ↥𝒪[LaurentSeries k]) P σ) (W : M.Weyl),
        ∀ (b : IntegralRegularParameter π σ S)
          (X : ToralPoint D (SeparableClosure (LaurentSeries k)))
          (C : U.Chart b.val X),
          letI : TopologicalSpace (rationalPoints C.T.toGrp) :=
            rationalPointTopology (LaurentSeries k) C.T.X
          letI : MeasurableSpace (rationalPoints C.T.toGrp) := borel _
          ∀ (dt : pointMeasure C.T), dt.IsHaarMeasure → U.Uses C dt →
          ∃ (section₀ : Over.mk (𝟙 (Spec (CommRingCat.of ↥𝒪[LaurentSeries k]))) ⟶ M.base.bundle)
            (c : Over.mk (laurentPoint k) ⟶ M.base.bundle)
            (hc : M.space.chart q (toralPointMorphism X) ≫ M.cover =
              geometricProjection (laurentPoint k) (SeparableClosure (LaurentSeries k)) ≫ c)
            (J : CameralTorus W c) (s : ReductiveLieOrbit J.group) (_ : PinnedOrbit M s)
            (L : chartAt J ⟨q, M.space.chart q (toralPointMorphism X)⟩ hc)
            (φ : C.T ≅ J.group),
            letI : TopologicalSpace (rationalPoints J.group.toGrp) :=
              rationalPointTopology (LaurentSeries k) J.group.X
            letI : MeasurableSpace (rationalPoints J.group.toGrp) := borel _
            ∃ (dt' : pointMeasure J.group) (_ : dt'.IsHaarMeasure),
              c.left = laurentPoint k ≫ section₀.left ∧ c.left ⁻¹ᵁ M.regular = ⊤ ∧
              L.char = (U.coordinates C).trans
                (chartPullback ((BC k).mapIso φ.symm)) ∧
              dt' = dt.map (rationalPoints.map (CommGroupScheme.groupHom φ.hom)) ∧
              U.stable b.val = (toralDiscriminantFactor X : ℂ) * s.orbital dt'

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures
