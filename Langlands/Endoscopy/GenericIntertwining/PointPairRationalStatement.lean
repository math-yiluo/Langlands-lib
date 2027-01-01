import Langlands.Endoscopy.GenericIntertwining.RationalCompactInput
import Langlands.Representation.Plancherel.ParabolicIntertwiningStatement

/-! # Rational compact integrals on rational point groups -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General Plancherel Plancherel.StandardIntertwining

universe u uV

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-- Common-Levi rationality with respect to all rational norm characters,
under the geometric and measure hypotheses of the point-group intertwining theorem. -/
def PointPairRationalStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G),
    haveI := hG.isAffineHom
    haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    haveI := hG.smooth
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    letI : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
    ∀ [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
      [T2Space (rationalPoints G)]
      (A : CommGroupScheme (Spec (CommRingCat.of F)))
      (M P P' Q U U' V : GroupScheme (Spec (CommRingCat.of F)))
      [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
      (p : P ⟶ G) (l : M ⟶ P) (p' : P' ⟶ G) (l' : M ⟶ P')
      (a : A.toGrp ⟶ M) (n : U ⟶ P) (n' : U' ⟶ P') (q : Q ⟶ G) (v : V ⟶ Q)
      (r : ParabolicRootPresentation p l a) (r' : ParabolicRootPresentation p' l' a)
      (_hLevi : l ≫ p = l' ≫ p')
      (_hn : LeviSubgroup.IsGeometricUnipotentRadical n)
      (_hn' : LeviSubgroup.IsGeometricUnipotentRadical n')
      (_hQ : (Dynamic.parabolic
        (CommGroupScheme.groupHom (-r'.splitComponentCocharacter) ≫ a ≫ l' ≫ p')).IsRepresentedBy q)
      (_hv : LeviSubgroup.IsGeometricUnipotentRadical v),
      letI : Mono r.data.i.hom.hom.left :=
        r.isCompatible.maximalSplit.isSplitSubtorus.mono
      ∀ [Fintype (relativeWeylGroup r.data.i)],
        let Ppt := (SubgroupFunctor.range p).carrier
          (Over.mk (𝟙 (Spec (CommRingCat.of F))))
        let P'pt := (SubgroupFunctor.range p').carrier
          (Over.mk (𝟙 (Spec (CommRingCat.of F))))
        let Mpt := parabolicLeviPointSubgroup p l
        let Upt := (SubgroupFunctor.range (n ≫ p)).carrier
          (Over.mk (𝟙 (Spec (CommRingCat.of F))))
        let U'pt := (SubgroupFunctor.range (n' ≫ p')).carrier
          (Over.mk (𝟙 (Spec (CommRingCat.of F))))
        ∀ (h : IsSemidirectDecomposition Ppt Mpt Upt) (hU : IsClosed (Upt : Set (rationalPoints G)))
          (h' : IsSemidirectDecomposition P'pt Mpt U'pt)
          (hU' : IsClosed (U'pt : Set (rationalPoints G)))
          (_hP : IsClosed (Ppt : Set (rationalPoints G)))
          (_hP' : IsClosed (P'pt : Set (rationalPoints G)))
          (K : OpenSubgroup (rationalPoints G)) (_hK : IsCompact (K : Set (rationalPoints G)))
          (_hPK : ∀ g : rationalPoints G, ∃ p : Ppt, ∃ k : K,
            g = (p : rationalPoints G) * (k : rationalPoints G))
          (_hP'K : ∀ g : rationalPoints G, ∃ p : P'pt, ∃ k : K,
            g = (p : rationalPoints G) * (k : rationalPoints G))
          (_hr : Continuous h.projection) (_hr' : Continuous h'.projection),
          let ν := parabolicLeviRationalNormCharacters r
          ∀ [MeasurableSpace U'pt] [BorelSpace U'pt]
            [MeasurableSpace (Upt.subgroupOf U'pt)] [BorelSpace (Upt.subgroupOf U'pt)]
            [MeasurableSpace (QuotientSpace (U := Upt) U'pt)]
            [BorelSpace (QuotientSpace (U := Upt) U'pt)]
            (qν : Measure (QuotientSpace (U := Upt) U'pt))
            (μU' : Measure U'pt) (μI : Measure (Upt.subgroupOf U'pt))
            [IsHaarMeasure μU'] [μU'.Regular] [IsMulRightInvariant μU']
            [IsHaarMeasure μI] [μI.Regular] [IsMulRightInvariant μI]
            (_hqν : QuotientIntegration.IsCompatible (Upt.subgroupOf U'pt) μU' μI qν)
            (π : SmoothRep.{0, u, uV} ℂ Mpt),
            π.IsAdmissible → π.HasFiniteLength →
            let D : LeviParabolic Mpt := ⟨Ppt, Upt, h, hU⟩
            let E : LeviParabolic Mpt := ⟨P'pt, U'pt, h', hU'⟩
            ∃ (_m : MeasurableSpace (WeylQuotient Upt U'pt 1)) (_b : BorelSpace (WeylQuotient Upt U'pt 1))
              (qμ : Measure (WeylQuotient Upt U'pt 1)), qμ ≠ 0 ∧ IsFiniteMeasureOnCompacts qμ ∧
              (∀ y : U'pt, MeasurePreserving
                (QuotientIntegration.rightTranslate ((movedRadical Upt 1).subgroupOf U'pt) y) qμ qμ) ∧
              D.RationalOnCompact E K.toSubgroup π.representation ν qμ

end Langlands.Endoscopy.GenericIntertwining
