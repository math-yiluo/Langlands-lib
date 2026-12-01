import Langlands.AbelianScheme.CurvePicardZeroAlbaneseStatement
import Langlands.AbelianScheme.SemistableCurveGeometricFibreStatement
import Langlands.AbelianScheme.SemistableJacobianSemiabelianModelStatement
import Langlands.AbelianScheme.SemistablePicardZeroModelStatement
import Langlands.AbelianScheme.SemistablePicardZeroSemiabelianStatement

/-! # Semiabelian group models of Jacobians from `Pic⁰` of a semistable model -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- `SemistableJacobianSemiabelianModelStatement` follows from four results: the identity
component of the Picard functor of a semistable curve over a discrete valuation ring is a
smooth, separated, quasi-compact group scheme with the identity components of the Picard
schemes of the fibres as fibres (`SemistablePicardZeroModelStatement`, Bosch, Lütkebohmert
and Raynaud, *Néron models*, §9.4, Theorem 1); the Albanese variety of a smooth proper curve
is the identity component of its Picard scheme (`CurvePicardZeroAlbaneseStatement`, Milne,
*Jacobian varieties*, Proposition 6.4 and Remark 6.5); the fibres of a semistable curve over
all geometric points are semistable (`SemistableCurveGeometricFibreStatement`); and the
identity component of the Picard scheme of a proper semistable curve over an algebraically
closed field is an extension of an abelian variety by a split torus
(`SemistablePicardZeroSemiabelianStatement`, *Néron models*, §9.2, Example 8). -/
def SemistableJacobianSemiabelianModelReductionStatement : Prop :=
  SemistablePicardZeroModelStatement.{u} → CurvePicardZeroAlbaneseStatement.{u} →
    SemistableCurveGeometricFibreStatement.{u} →
      SemistablePicardZeroSemiabelianStatement.{u} →
        SemistableJacobianSemiabelianModelStatement.{u}

/-- The implication `SemistableJacobianSemiabelianModelReductionStatement`: the group model
is `Pic⁰_{X/V}`; its generic fibre is `Pic⁰_{C/K}`, isomorphic to the Albanese variety `J`,
and its geometric special fibre is `Pic⁰` of a proper semistable curve over an algebraically
closed field. -/
theorem semistableJacobianSemiabelianModelReduction :
    SemistableJacobianSemiabelianModelReductionStatement.{u} := by
  intro hModel hAlbanese hFibre hSemiabelian V K _ _ _ _ _ _ X x C c i J F hx _ hpb hc hJ
  obtain ⟨G, hsmooth, hsep, hqc, hfib⟩ := hModel V X x hx
  refine ⟨G, hsmooth, hsep, hqc, ?_, ?_⟩
  · exact hAlbanese K C c J F _ hc hJ (hfib K (Spec.algebraMap V K) C c i hpb)
  · have : IsProper x := hx.1
    obtain ⟨H, j, hj, hH⟩ := hSemiabelian (AlgebraicClosure (IsLocalRing.ResidueField V))
      (pullback x (geometricSpecialPoint V)) (pullback.snd x (geometricSpecialPoint V)) _
      inferInstance
      (hFibre (Spec (.of V)) X x hx (AlgebraicClosure (IsLocalRing.ResidueField V))
        (geometricSpecialPoint V))
      (hfib (AlgebraicClosure (IsLocalRing.ResidueField V)) (geometricSpecialPoint V)
        (pullback x (geometricSpecialPoint V)) (pullback.snd x (geometricSpecialPoint V))
        (pullback.fst x (geometricSpecialPoint V)) (IsPullback.of_hasPullback _ _))
    exact ⟨H, j, hj, hH⟩

end Langlands.AbelianScheme
