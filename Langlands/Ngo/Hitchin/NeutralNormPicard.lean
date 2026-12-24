import Langlands.Ngo.Hitchin.UnframedPicardModel
import Langlands.Ngo.Hitchin.FixedTorusSections
import Langlands.Ngo.Hitchin.NeutralNorm

/-! # Proper neutral Picard groups under a neutral norm presentation -/

noncomputable section
universe u d e w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry
set_option autoImplicit false

namespace Langlands.Ngo.Hitchin
open ComponentDeck

/-- The properness input from the normalized cover, separated from
representability. It is formulated using a smooth neutral norm presentation
and does not require the full group order to be invertible. -/
def NeutralNormPropernessPremise : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (Y : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 Y.hom] [IsProper Y.hom] [GeometricallyConnected Y.hom]
    {Z : Scheme.{u}} (p : Z ⟶ Y.left), CurveProperties p Y.hom →
    ∀ {J K V : CommGroupScheme Y.left} (E : UnitRestriction p J) {I : Type d} [Fintype I]
      (U : PowerCoordinates J K I) {N : Type e} [AddCommGroup N] (b : Module.Basis I ℤ N)
      {G : Type w} [Group G] [Fintype G] (σ : G →* Aut (Over.mk p))
      (ρ : Representation ℤ G N) (Q : PowerCoordinates K V G),
      Nonempty (Q.NeutralNorm (E.inducedAction σ U b ρ)) →
      IsAffineHom (Q.fixedGroup (E.inducedAction σ U b ρ)).X.hom →
      Smooth (Q.fixedGroup (E.inducedAction σ U b ρ)).X.hom →
      FiniteEtaleSections Y (Q.fixedGroup (E.inducedAction σ U b ρ)) →
      ∀ R : UnframedPicardRepresentation Y (Q.fixedGroup (E.inducedAction σ U b ρ)),
        ProperNeutralPicard R

/-- At the marked component, a finite unramified fixed torus and a smooth
neutral norm presentation give the section and model inputs of the rank
comparison under the two indicated geometric premises. -/
def NeutralNormPicardStatement : Prop :=
  UnframedPicardPremise.{u} → NeutralNormPropernessPremise.{u,d,u,max e u w} →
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
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    [IsFinite (fixedTorus k b ((cameralRepresentation δ).comp L.2.subtype)).X.hom]
    [FormallyUnramified (fixedTorus k b ((cameralRepresentation δ).comp L.2.subtype)).X.hom],
    CurveProperties A.projection.left (Hitchin.projection X (Over.mk s)) →
    Nonempty (Q.NeutralNorm (A.fixedAction δ E U b)) →
    IsAffineHom (Q.fixedGroup (A.fixedAction δ E U b)).X.hom →
    Smooth (Q.fixedGroup (A.fixedAction δ E U b)).X.hom →
    FiniteEtaleSections (Over.mk (Hitchin.projection X (Over.mk s)))
        (Q.fixedGroup (A.fixedAction δ E U b)) ∧
      ∃ R' : UnframedPicardRepresentation (Over.mk (Hitchin.projection X (Over.mk s)))
        (Q.fixedGroup (A.fixedAction δ E U b)), ProperNeutralPicard R'

end Langlands.Ngo.Hitchin
