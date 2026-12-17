import Langlands.Endoscopy.LocalDuality.PinnedCentre

/-! # Local duality with the centre of the pinned complex dual -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open GroupScheme.AlgebraicFundamentalGroup GroupScheme.TorusPointsTensorGalois Multiplicative
open scoped _root_.CategoryTheory.MonObj

/-- Geometric pinning in the specified maximal torus over a separable closure. -/
def maximalPinning (F K : Type) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) :
    haveI := hG.isAffineHom
    GaloisPinningData F K G := by
  haveI := hG.isAffineHom
  refine GaloisPinningData.ofSplittingField hG T i hi K ?_
  obtain ⟨E, _, _, _, _, hs⟩ := torusFiniteGaloisSplitting F T.toGrp hT
  have : IsSepClosed K := IsSepClosure.sep_closed F
  let f : E →ₐ[F] K := IsSepClosed.lift
  let : Algebra E K := f.toRingHom.toAlgebra
  let : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  exact hs.baseChange_fieldTower F E K T.toGrp

/-- The pinned duality and the map of components characterized by inclusion
on fixed points and by evaluation on first cohomology. -/
def PinnedDualityAt (F K : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (i : T.toGrp ⟶ G) (D : BasedDatum.{0,0,0})
    (s : (K ≃ₐ[F] K) →* basedAutomorphisms D.datum D.base)
    (L : D.Y ≃ₗ[ℤ] cocharacterLattice (baseChanged F K T)) : Prop :=
  TorusDualityAt F K T ∧ ReductiveDualityAt F K G hG ∧
  PinnedSectionCriterion D s ∧ Finite (PinnedComponents D s) ∧
  ∃! j : pinnedFixedCentre D s →* fixedDual (torusAction F K T),
    (∀ z ν, (j z).val (ofAdd (L ν)) = z.val (ofAdd ν)) ∧
    Function.Injective j ∧ Continuous j ∧
    ∃! p : PinnedComponents D s →* Components (torusAction F K T),
      (∀ z, p (pinnedComponent D s z) = component (torusAction F K T) (j z)) ∧
      ∀ b, IsReductiveClassMap F K G hG b →
        ∃! e : PinnedComponents D s ≃* ReductiveCharacters F K G hG b,
          (∀ z, ∃ κ : fixedDual (fundamentalGroupGalois F G K hG),
            fixedCentreRestriction F K T hT G hG i κ = j z ∧
            ∀ x, e (pinnedComponent D s z) x =
              torsionRestriction (fundamentalGroupGalois F G K hG) κ (b x)) ∧
          ∀ eT, IsTorusDuality F K T eT → ∀ c x,
            eT (p c) x = e c (schemeH1Map F K i x)

/-- The local duality of the pinned centre in the geometric coordinates of
every maximal torus inclusion in a quasi-split group. -/
def PinnedDualityStatement : Prop :=
  ∀ (F K : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsQuasiSplit G)
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i),
    haveI := hG.isConnectedReductive.isAffineHom
    haveI := hG.isConnectedReductive.smooth
    let d := maximalPinning F K T hT G hG.isConnectedReductive i hi
    PinnedDualityAt F K T hT G hG.isConnectedReductive i (pinningDatum d) (pinningStar d)
      (LinearEquiv.refl ℤ _)

/-- Reduction to the geometric comparison and the duality for the integral
fundamental group with its restriction rule. -/
def PinnedDualityReductionStatement : Prop :=
  TorusFundamentalStatement.{0} → MaximalTorusQuotientStatement.{0} → PinnedCentreStatement →
    TorusRestrictionStatement.{0} → PinnedDualityStatement

end Langlands.Endoscopy.LocalDuality
