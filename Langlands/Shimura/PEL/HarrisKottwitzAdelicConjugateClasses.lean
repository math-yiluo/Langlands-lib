import Langlands.Shimura.PEL.HarrisKottwitzAdelicTransporterPoints

/-! # Rational classes in an adelic conjugacy class -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.GroupScheme

local notation "closureCover(" k ")" => Over.mk (algebraBaseMap k (AlgebraicClosure k))

/-- Rational conjugacy classes of sections that are conjugate to the specified section over an
algebraic closure and by an adelic point. -/
def AdelicallyConjugateClasses {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    (x : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ G.X) : Type u :=
  Quotient ((IsConj.setoid (𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ G.X)).comap
    (Subtype.val : {y : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ G.X //
      IsConjOnCover (closureCover(F)) x y ∧ IsConjAdelic x y} → _))

/-- When the centralizer is smooth and geometrically connected, the rational classes in the
geometric class of `x` that are adelically conjugate to `x` are those conjugate to `x` over every
completion. -/
def adelicallyConjugateClassesEquivLocallyConjugateClasses {F : Type u} [Field F] [NumberField F]
    {G T : GroupScheme (Spec (CommRingCat.of F))} {i : T ⟶ G}
    {x : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ G.X}
    (hi : (G.pointCentralizer x).IsRepresentedBy i)
    [IsSeparated G.X.hom] [QuasiCompact G.X.hom] [Smooth T.X.hom]
    [GeometricallyConnected T.X.hom] :
    AdelicallyConjugateClasses (F := F) x ≃ LocallyConjugateClasses (F := F) x :=
  Quotient.congr
    (Equiv.subtypeEquivRight fun _ =>
      and_congr_right fun hgeo => isConj_adeles_iff_isConjAtEveryPlace hi hgeo)
    fun _ _ => Iff.rfl

/-- **The rational classes in an adelic conjugacy class.** When the centralizer of `x` is
represented by a smooth geometrically connected group scheme in a separated quasi-compact group
over a number field, the rational conjugacy classes in the geometric class of `x` that are
adelically conjugate to `x` correspond to the relative Hasse kernel
`ker[ker¹(F, I) → ker¹(F, G)]` of the centralizer inclusion. -/
def adelicallyConjugateClassesEquivRelativeHasseKernel {F : Type u} [Field F] [NumberField F]
    {G T : GroupScheme (Spec (CommRingCat.of F))} {i : T ⟶ G}
    {x : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ G.X}
    (hi : (G.pointCentralizer x).IsRepresentedBy i)
    [IsSeparated G.X.hom] [QuasiCompact G.X.hom] [Smooth T.X.hom]
    [GeometricallyConnected T.X.hom] :
    AdelicallyConjugateClasses (F := F) x ≃ NumberFieldHasseKernel.Relative (F := F) i :=
  (adelicallyConjugateClassesEquivLocallyConjugateClasses hi).trans
    (locallyConjugateClassesEquivRelativeHasseKernel hi)

end Langlands.GroupScheme
