import Langlands.Endoscopy.TorusLLC.RealNaturality
import Langlands.Endoscopy.TorusLLC.RealInduced
import Langlands.Endoscopy.TorusLLC.RealUniqueness
import Langlands.Endoscopy.TorusLLC.Family

/-! # The normalized correspondence for real tori -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

open _root_.AlgebraicGeometry GroupScheme

local notation "q" => MW.realWeilProjection

theorem realCorrespondence_normalized :
    IsNormalizedTorusLLC q realReciprocity realCorrespondence :=
  ⟨real_isNaturalCorrespondence, real_isInducedNormalized⟩

/-- The unique correspondence for real tori with the norm and sign
normalization of real reciprocity. -/
def realFamily : NormalizedFamily q realReciprocity where
  correspondence := realCorrespondence
  abelianization := realReciprocity_abelianization
  normalized := realCorrespondence_normalized
  unique _ h := normalized_real_eq realReciprocity_abelianization h realCorrespondence_normalized

/-- The real torus law with reciprocity `u ↦ u * star u` and `j ↦ -1`
on the base field, and identity reciprocity over the complex field. -/
abbrev realTorusLaw : MW.TorusLaw q := realFamily.law

/-- The real torus law for inverse reciprocity. -/
abbrev oppositeRealTorusLaw : MW.TorusLaw q := realFamily.opposite.law

variable (T : CommGroupScheme (Spec (CommRingCat.of ℝ))) (hT : IsTorus T.toGrp)
  (a : MW.CentralParameters q hT.isConnectedReductive_of_fieldSplitting)
  (x : rationalPoints T.toGrp)

theorem realTorusLaw_assign :
    realTorusLaw.assign T hT a x =
      realCorrespondence T hT (cocharacterCocycle q T hT a) (rationalPointsMulEquiv T x) :=
  realFamily.law_assign T hT a x

theorem oppositeRealTorusLaw_assign :
    oppositeRealTorusLaw.assign T hT a x = (realTorusLaw.assign T hT a x)⁻¹ :=
  realFamily.opposite_law_assign T hT a x

end Langlands.Endoscopy.TorusLLC
