import Langlands.Ngo.Hitchin.ComponentFixedNorm
import Langlands.Ngo.Hitchin.CameralPicardRank

/-! # The Picard group of the normalized fixed torus

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.8: Corollary 4.8.1
describes the global Néron model as the fixed points of the Weil restriction of
the torus along the normalized cameral curve, and Proposition 4.8.2(2) states
that the neutral component of its Picard stack is an abelian stack. This module
fixes the form in which global sections of such a group are finite étale, and
states the representability and properness of the unframed Picard group as a
named premise with its hypotheses, together with its application to the fixed
torus of the marked component of a split cameral cover.
-/

noncomputable section
universe u d e w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

open ComponentDeck

/-- Global sections of `G` on the families `family Y S` are represented by a
finite étale group scheme over the base field, naturally in the test scheme `S`. -/
def FiniteEtaleSections {k : Type u} [Field k] (Y : Over (Spec (.of k)))
    (G : CommGroupScheme Y.left) : Prop :=
  ∃ (F : CommGroupScheme (Spec (.of k)))
    (e : ∀ S : Over (Spec (.of k)), (family Y S ⟶ G.X) ≃* (S ⟶ F.X)),
    IsFinite F.X.hom ∧ Etale F.X.hom ∧
    ∀ {S S' : Over (Spec (.of k))} (f : S' ⟶ S) (x : family Y S ⟶ G.X),
      e S' ((Over.pullback Y.hom).map f ≫ x) = f ≫ e S x

/-- **Named premise** (Ngô, Proposition 4.8.2(2), with the representability of the
fppf sheaf of classes). Let `Y` be a smooth proper geometrically connected curve
over an algebraically closed field `k`, `p : Z ⟶ Y` a finite flat surjective cover
by a smooth proper integral curve, `J` the restriction of the units along `p`, `K`
the power of `J` indexed by the basis `b` of the cocharacters, and `G` a finite
group of order invertible in `k` acting on `Z` over `Y` by `σ` and on the
cocharacters by `ρ`. If the fixed group of the induced
action on `K` is smooth and affine and its global sections are finite étale, then
the fppf sheaf of classes of its torsors is represented by a smooth commutative
group over `k` with the contracted product law, whose identity component is
proper. -/
def NormalizedPicardPremise : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (Y : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 Y.hom] [IsProper Y.hom] [GeometricallyConnected Y.hom]
    {Z : Scheme.{u}} (p : Z ⟶ Y.left), CurveProperties p Y.hom →
    ∀ {J K V : CommGroupScheme Y.left} (E : UnitRestriction p J) {I : Type d} [Fintype I]
      (U : PowerCoordinates J K I) {N : Type e} [AddCommGroup N] (b : Module.Basis I ℤ N)
      {G : Type w} [Group G] [Fintype G] (σ : G →* Aut (Over.mk p))
      (ρ : Representation ℤ G N) (Q : PowerCoordinates K V G),
      IsUnit (Fintype.card G : k) →
      IsAffineHom (Q.fixedGroup (E.inducedAction σ U b ρ)).X.hom →
      Smooth (Q.fixedGroup (E.inducedAction σ U b ρ)).X.hom →
      FiniteEtaleSections Y (Q.fixedGroup (E.inducedAction σ U b ρ)) →
      ∃ R : UnframedPicardRepresentation Y (Q.fixedGroup (E.inducedAction σ U b ρ)),
        ProperNeutralPicard R

/-- The premise applied to the normalized fixed torus `J♭` of the marked component
of the split cameral cover: if its global sections are finite étale and the
stabilizer has order invertible in `k`, then the unframed Picard group of `J♭`
exists and has proper identity component. -/
def NormalizedProperNeutralStatement : Prop :=
  NormalizedPicardPremise.{u, d, u, max u w} →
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
