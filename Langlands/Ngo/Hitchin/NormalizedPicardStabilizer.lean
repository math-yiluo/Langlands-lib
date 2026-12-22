import Langlands.Ngo.Hitchin.NormalizedPicard

/-! # The normalized Picard group at the universe of the component stabilizer

Ngô, §4.8. The finite group in `NormalizedPicardPremise` is taken in the
universe `max e u w` of the stabilizer `L.2` of the marked component.
-/

noncomputable section
universe u d e w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

open ComponentDeck

/-- The premise applied to the normalized fixed torus `J♭` of the marked component
of the split cameral cover: if its global sections are finite étale and the
stabilizer has order invertible in `k`, then the unframed Picard group of `J♭`
exists and has proper identity component. -/
def NormalizedProperNeutralAtStabilizerStatement : Prop :=
  NormalizedPicardPremise.{u, d, u, max e u w} →
  ∀ {B : Scheme.{u}} {X : Over B} {T C P : Over X.left} {H : GroupScheme X.left}
    {D : Type w} [Group D] {Λ : Type e} {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    {R : RootDatum Λ M N} (δ : D →* R.Aut)
    {π : T ⟶ C} {F : DeckSections P H (weylAction δ)} {α : SchemeAction H T}
    {hπ : α.IsInvariant π} {k : Type u} [Field k] [IsAlgClosed k] {s : Spec (.of k) ⟶ B}
    {a : Parameter X C (Over.mk s)} {t : Spec (.of k) ⟶ T.left} {r : Spec (.of k) ⟶ P.left}
    {L : Subgroup (SemidirectProduct R.weylGroup D (weylAction δ)) ×
      Subgroup (SemidirectProduct R.weylGroup D (weylAction δ))}
    (A : SplitComponent X π F α hπ a t r L) {I : Type d} [Fintype I] [Fintype L.2]
    {J K V : CommGroupScheme (family X (Over.mk s)).left}
    [IsAffineHom J.X.hom] [Smooth J.X.hom] [IsAffineHom V.X.hom] [Smooth V.X.hom]
    (E : UnitRestriction A.projection.left J) (U : PowerCoordinates J K I)
    (b : Module.Basis I ℤ N) (Q : PowerCoordinates K V L.2)
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom],
    CurveProperties A.projection.left (Hitchin.projection X (Over.mk s)) →
    IsUnit (Fintype.card L.2 : k) →
    FiniteEtaleSections (Over.mk (Hitchin.projection X (Over.mk s)))
      (Q.fixedGroup (A.fixedAction δ E U b)) →
    ∃ R' : UnframedPicardRepresentation (Over.mk (Hitchin.projection X (Over.mk s)))
      (Q.fixedGroup (A.fixedAction δ E U b)), ProperNeutralPicard R'

end Langlands.Ngo.Hitchin
