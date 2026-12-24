import Langlands.Geometry.Building.KPMoyPrasadLeviStatement
import Langlands.BruhatTits.SpecialCompact.RootDepthWeakContraction
import Langlands.GroupScheme.Rational.SemistandardSpectralIndex
import Langlands.GroupScheme.Rational.ParabolicPointConjugation

/-! # Parabolic products and their factors for weak and strict Moy–Prasad groups -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.BruhatTits.SpecialCompact

namespace Langlands.Geometry.Building

section Factors

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- Both orders of multiplication are homeomorphisms onto `K`, with the three
specified subgroups as the actual factors in `M`, `N` and `V` respectively. -/
def HasParabolicFactors (K M N V L U W : Subgroup (rationalPoints G)) : Prop :=
  IsTopologicalIwahoriDecomposition K M N V ∧
  IsTopologicalIwahoriDecomposition K M V N ∧
  K ⊓ M = L ∧ K ⊓ N = U ∧ K ⊓ V = W

/-- The weak and strict families in the chart translated by `g`. The three
factor families are given before translation. Strict factors use all deeper
levels of those very families. -/
def HasParabolicDepthFactors (g : rationalPoints G)
    (K Kplus : NNReal → Subgroup (rationalPoints G))
    (M N V : Subgroup (rationalPoints G))
    (L U W : NNReal → Subgroup (rationalPoints G)) : Prop :=
  let c := (MulAut.conj g).toMonoidHom
  let factors := fun H A B C : Subgroup (rationalPoints G) =>
    HasParabolicFactors H (M.map c) (N.map c) (V.map c) (A.map c) (B.map c) (C.map c)
  (∀ r : NNReal, 0 < r → factors (K r) (L r) (U r) (W r)) ∧
  ∀ r : NNReal, factors (Kplus r) (⨆ s > r, L s) (⨆ s > r, U s) (⨆ s > r, W s)

/-- A single standard root description for the given pair, with a restricted
Levi apartment point for each `x`. It works simultaneously for all depths and
all rational translates. The subgroup families `K` and `Kplus` are indexed by
the original apartment point and the translating element. -/
def HasMoyPrasadParabolicDecomposition {P : ParahoricBuildingData G}
    (Zf : P.CentralizerFiltration)
    (K Kplus : P.Apartment → rationalPoints G → NNReal → Subgroup (rationalPoints G)) : Prop :=
  ∀ p q : SemistandardSpectralIndex P.i, q.levi = p.levi →
    p.parabolic.rationalPoints ⊓ q.parabolic.rationalPoints = p.levi.rationalPoints →
    ∃ (ν : cocharacterLattice P.S) (J : Set (characterLattice P.S)),
      IsGenericCocharacter P.i ν ∧ J ⊆ simpleRelativeRoots P.i ν ∧
      p.parabolic = standardParabolic P.i ν J ∧
      q.parabolic = standardParabolic P.i (-ν) (Neg.neg '' J) ∧
      p.levi = standardLevi P.i ν J ∧
      p.radical = standardUnipotent P.i ν J ∧
      q.radical = standardUnipotent P.i (-ν) (Neg.neg '' J) ∧
      ∀ x : P.Apartment,
        haveI : IsAffineHom (Standard.leviScheme P.i ν J).X.hom :=
          (Standard.isClosedSubgroup_leviHom P.i ν J).isAffineHom
        haveI : Mono (Standard.leviTorusHom P.i ν J).hom.hom.left :=
          (Standard.isMaximalSplitTorus_leviTorusHom P.i ν J
            P.isMaximalSplitTorus).isSplitSubtorus.mono
        ∃ (DM : KPApartmentData (Standard.leviTorusHom P.i ν J) (localFieldOrder F))
          (xM : DM.Apartment), IsLeviRestriction (Standard.leviHom P.i ν J) x xM ∧
          ∀ g : rationalPoints G,
            HasParabolicDepthFactors g (K x g) (Kplus x g)
              p.levi.rationalPoints p.radical.rationalPoints q.radical.rationalPoints
              (fun r => (Zf.leviMoyPrasad (Standard.leviHom P.i ν J) xM r).map
                (rationalPoints.map (Standard.leviHom P.i ν J)))
              (fun r => standardRadicalDepth P.toValuationBuildingData x ν J r)
              (fun r => standardRadicalDepth P.toValuationBuildingData x (-ν) (Neg.neg '' J) r)

end Factors

/-- Parabolic factorization for supplied filtrations. No covariance or openness
axiom on the centralizer filtration is required to factor the given translates. -/
def MoyPrasadParabolicDecompositionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G) (Zf : P.CentralizerFiltration),
    P.SatisfiesApartmentAxioms → Zf.SatisfiesFiltrationAxioms →
    HasMoyPrasadParabolicDecomposition Zf
      (fun x g r => (Zf.moyPrasad x r).map (MulAut.conj g).toMonoidHom)
      (fun x g r => (Zf.moyPrasadPlus x r).map (MulAut.conj g).toMonoidHom)

end Langlands.Geometry.Building
