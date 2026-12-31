import Langlands.Endoscopy.TorusLLC.Complex
import Langlands.Endoscopy.TorusLLC.Real
import Langlands.Endoscopy.TorusLLC.NonarchArtin
import Langlands.Endoscopy.TorusLLC.NonarchProof
import Langlands.Endoscopy.TorusLLC.EmbeddedExtension

/-! # The normalized torus laws for the three local Weil projections -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

private def selectFamily {F : Type} [Field F] [TopologicalSpace F] [CharZero F]
    {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    {ρ : W →ₜ* Gal(AlgebraicClosure F/F)} {r : Reciprocity ρ}
    (hr : IsWeilReciprocity ρ r) (h : ∃! L, IsNormalizedTorusLLC ρ r L) :
    NormalizedFamily ρ r where
  correspondence := h.choose
  abelianization := hr
  normalized := h.choose_spec.1
  unique := h.choose_spec.2

open _root_.AlgebraicGeometry GroupScheme

section Nonarchimedean

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

/-- The nonarchimedean correspondence normalized by geometric reciprocity. -/
def geometricFamily : NormalizedFamily (nonarchProjection F) (geometricReciprocity F) :=
  selectFamily (geometricReciprocity_abelianization F)
    (nonarchTorusLLC F _ (geometricReciprocity_spec F))

/-- The nonarchimedean correspondence normalized by arithmetic reciprocity. -/
def arithmeticFamily : NormalizedFamily (nonarchProjection F) (arithmeticReciprocity F) :=
  (geometricFamily F).opposite

/-- The geometric correspondence in cocharacter coordinates. -/
abbrev geometricCorrespondence : Correspondence (nonarchProjection F) :=
  (geometricFamily F).correspondence

/-- The arithmetic correspondence in cocharacter coordinates. -/
abbrev arithmeticCorrespondence : Correspondence (nonarchProjection F) :=
  (arithmeticFamily F).correspondence

theorem geometricCorrespondence_normalized :
    IsNormalizedTorusLLC (nonarchProjection F) (geometricReciprocity F)
      (geometricCorrespondence F) :=
  (geometricFamily F).normalized

theorem arithmeticCorrespondence_normalized :
    IsNormalizedTorusLLC (nonarchProjection F) (arithmeticReciprocity F)
      (arithmeticCorrespondence F) :=
  (arithmeticFamily F).normalized

theorem arithmeticCorrespondence_eq_inv :
    arithmeticCorrespondence F = (geometricCorrespondence F).inv := rfl

/-- The law on fundamental group coordinates for geometric reciprocity. -/
abbrev geometricTorusLaw : MW.TorusLaw (nonarchProjection F) := (geometricFamily F).law

/-- The law on fundamental group coordinates for arithmetic reciprocity. -/
abbrev arithmeticTorusLaw : MW.TorusLaw (nonarchProjection F) := (arithmeticFamily F).law

variable (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
  (a : MW.CentralParameters (nonarchProjection F) hT.isConnectedReductive_of_fieldSplitting)
  (x : rationalPoints T.toGrp)

theorem geometricTorusLaw_assign :
    (geometricTorusLaw F).assign T hT a x =
      geometricCorrespondence F T hT
        (cocharacterCocycle (nonarchProjection F) T hT a) (rationalPointsMulEquiv T x) :=
  (geometricFamily F).law_assign T hT a x

theorem arithmeticTorusLaw_assign :
    (arithmeticTorusLaw F).assign T hT a x =
      ((geometricTorusLaw F).assign T hT a x)⁻¹ :=
  (geometricFamily F).opposite_law_assign T hT a x

end Nonarchimedean

end Langlands.Endoscopy.TorusLLC
