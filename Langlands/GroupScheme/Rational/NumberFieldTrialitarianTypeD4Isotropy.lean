import Langlands.GroupScheme.Rational.AnisotropicQuadraticTypeAScalarPresentation
import Langlands.GroupScheme.Rational.NumberFieldHermitianMatrixIsotropy
import Langlands.GroupScheme.Rational.NumberFieldTrialitarianQuadraticQuasiSplit
import Langlands.GroupScheme.Rational.NumberFieldTypeE6CubicSplitIsotropy
import Langlands.GroupScheme.Rational.QuadraticOppositeBorelPinning
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Rational.TypeD4SignedPinningTypeA2

/-! # Isotropy of trialitarian D4 over totally complex number fields -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

/-- A simply connected D4 group quasi-split over a quadratic extension
of a totally complex number field has positive split rank. -/
theorem TitsIndexData.not_isAnisotropic_of_typeD4_quadraticQuasiSplit
    {F : Type u} [Field F] [NumberField F] (hF : IsTotallyComplex F)
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (d : TitsIndexData G) (e : d.Vertex ≃ Fin 4) (hsc : IsSimplyConnected G)
    (hD : ∀ a b, d.cartan a b = CartanMatrix.D 4 (e a) (e b))
    (Q : IntermediateField F (SeparableClosure F)) [FiniteDimensional F Q] [IsGalois F Q]
    (hQ : Module.finrank F Q = 2)
    (hqs : IsQuasiSplit ((GroupScheme.baseChange (algebraBaseMap F Q)).obj G)) :
    ¬ IsAnisotropic G := by
  intro hAni
  obtain ⟨T, t, ht⟩ := exists_quadraticOppositeBorelTorus hQ
    hsc.isSemisimple.isConnectedReductive hqs
  obtain ⟨p, eT, hcomp, v, hpair, _, hs⟩ := exists_quadraticOppositeBorelPinning t Q hQ hsc ht d e hD
  let eG : p.torus.toGrp ≅ T.toGrp :=
    ⟨CommGroupScheme.groupHom eT.hom, CommGroupScheme.groupHom eT.inv,
      congrArg CommGroupScheme.groupHom eT.hom_inv_id, congrArg CommGroupScheme.groupHom eT.inv_hom_id⟩
  have hmax : IsMaximalTorus p.inclusion := hcomp ▸ ht.2.1.iso_comp eG
  let f := v.symm.trans e
  have hcartan (i j : Fin 4) :
      p.rootDatum.pairing (f.symm i).val (f.symm j).val = CartanMatrix.D 4 i j := by
    change p.rootDatum.pairing (v (e.symm i)).val (v (e.symm j)).val = _
    rw [hpair, hD, e.apply_symm_apply, e.apply_symm_apply]
  obtain ⟨D, i, hi, hscD, K, _, _, _, _, hK, pD, fD, hA⟩ :=
    p.exists_quadraticSplit_typeA2_of_typeD4_signed Q hQ hsc hmax f hcartan hs
  let : IsAffineHom D.X.hom := hi.isAffineHom
  let : LocallyOfFiniteType D.X.hom := hi.locallyOfFiniteType
  let : Algebra.IsQuadraticExtension F K := ⟨hK⟩
  have hAniD : IsAnisotropic D := by
    change splitRank D = 0
    exact nonpos_iff_eq_zero.mp ((splitRank_le_of_isClosedSubgroup i hi).trans hAni.le)
  obtain ⟨_, ⟨P⟩⟩ :=
    hAniD.exists_quadratic_typeA_hermitian_presentation hscD pD (by decide) fD hA
  exact (P.not_isAnisotropic_of_totallyComplex hF (by decide)) hAniD

/-- Quadratic quasi-splitting for trialitarian D4 yields isotropy over
totally complex number fields. -/
def NumberFieldTotallyComplexTrialitarianTypeD4IsotropyReductionStatement : Prop :=
  NumberFieldTrialitarianQuadraticQuasiSplitStatement.{u} →
    NumberFieldTotallyComplexTrialitarianTypeD4IsotropyStatement.{u}

theorem numberFieldTotallyComplexTrialitarianTypeD4Isotropy_of_quadraticQuasiSplit :
    NumberFieldTotallyComplexTrialitarianTypeD4IsotropyReductionStatement.{u} := by
  intro hSplit F _ _ hF G _ _ d e hsc habs hD hTri
  obtain ⟨Q, hfin, hgal, hQ, _, _, hqs⟩ := hSplit F G d e hsc habs hD hTri
  let : FiniteDimensional F Q := hfin
  let : IsGalois F Q := hgal
  exact d.not_isAnisotropic_of_typeD4_quadraticQuasiSplit hF e hsc hD Q hQ hqs

end Langlands.GroupScheme
