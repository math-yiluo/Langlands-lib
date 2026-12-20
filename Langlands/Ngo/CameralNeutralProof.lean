import Langlands.Ngo.CameralNeutral
import Langlands.Ngo.CameralComparisonProof
import Langlands.Ngo.CameralRootOpenProof
import Langlands.Ngo.CameralFactorizationProof
import Langlands.GroupScheme.SectionStabilizerExtensionProof
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange

/-! # The cameral comparison on relative identity components -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.ActionStabilizer

universe u

namespace Langlands.Ngo

/-- Ngô 2.4.8 from the normalized comparison, the open root subgroup and
its identification with the regular centralizer on all affine tests. -/
theorem cameralNeutral_of (hcomp : CameralComparisonStatement.{u})
    (hopen : CameralRootOpenStatement.{u,u,u}) (hfactor : CameralFactorizationStatement.{u}) :
    CameralNeutralStatement.{u} := by
  intro k _ G _ p hc b hb χ hχ ε hε M
  obtain ⟨j, hj, _⟩ := hcomp k G p hc b hb χ hχ ε hε
  obtain ⟨e, he⟩ := hfactor k G p hc b hb χ hχ ε hε j hj
  obtain ⟨N⟩ : Nonempty (Cameral.RootModel M) := by
    classical
    obtain ⟨I, hI, ⟨s⟩⟩ := p.isSplitTorus
    let t : p.torus ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I :=
      CommGroupScheme.isoOfGroupIso s
    let X : characterLattice p.torus ≃ₗ[ℤ] (I → ℤ) :=
      ((characterLattice.congr t).trans (splitTorus.characterLatticeEquiv k I)).toIntLinearEquiv
    let Y : cocharacterLattice p.torus ≃ₗ[ℤ] (I → ℤ) :=
      ((cocharacterLattice.congr t).trans (splitTorus.cocharacterLatticeEquiv k I)).toIntLinearEquiv
    have := Module.Free.of_equiv X.symm
    have := Module.Finite.equiv X.symm
    have := Module.Free.of_equiv Y.symm
    have := Module.Finite.equiv Y.symm
    have := p.isReduced
    exact hopen k p.rootIndex _ _ p.rootDatum p.base hc M
  have : IsAffine (regularCentralizer b ε).X.left := by
    have : IsSeparated (Lie.vectorScheme G).hom := by
      unfold Lie.vectorScheme
      infer_instance
    have : IsAffineHom (stabilizerGroup b).X.hom := isAffineHom_stabilizerGroup b
    have : IsAffineHom (regularCentralizer b ε).X.hom :=
      isAffineHom_isStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback (stabilizerGroup b).X.hom ε.left) inferInstance
    have : IsAffine (toralBase k p.rootDatum).left := by
      unfold toralBase
      infer_instance
    exact isAffine_of_isAffineHom (regularCentralizer b ε).X.hom
  let f := Cameral.realize M j
  have hf : Cameral.Represents M j f := Cameral.represents_realize
  have ho := hf.open_of_factor N e he
  refine ⟨j, f, hj, hf, fun _ hg => hg.unique hf, ho, ?_⟩
  exact @Cameral.identifiesNeutral_of_open _ _ _ M.smooth f ho

/-- The normalized cameral comparison is an open immersion inducing an
isomorphism between any two models of the respective identity components. -/
theorem cameralNeutral : CameralNeutralStatement.{u} :=
  cameralNeutral_of cameralComparison cameralRootOpen cameralFactorization

end Langlands.Ngo
