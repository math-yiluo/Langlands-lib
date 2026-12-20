import Langlands.Ngo.Hitchin.SplitComponent

/-! # Coinvariant classes from the norm of the marked component -/

noncomputable section
open CategoryTheory AlgebraicGeometry Representation
open Langlands.GroupScheme Langlands.AlgebraicGeometry
universe u v w d e f

namespace Langlands.Ngo.Hitchin.SplitComponent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

open ComponentDeck RegularTorusFrame
attribute [local instance] noeth

variable {B : Scheme.{u}} {X : Over B} {T C P : Over X.left} {H : GroupScheme X.left}
  {W : Type v} [Group W] {D : Type w} [Group D] {φ : D →* MulAut W}
  {π : T ⟶ C} {F : DeckSections P H φ} {α : SchemeAction H T} {hπ : α.IsInvariant π}
  {k : Type u} [Field k] {s : Spec (.of k) ⟶ B} {a : Parameter X C (Over.mk s)}
  {t : Spec (.of k) ⟶ T.left} {r : Spec (.of k) ⟶ P.left}
  {L : Subgroup (SemidirectProduct W D φ) × Subgroup (SemidirectProduct W D φ)}
  (A : SplitComponent X π F α hπ a t r L)

/-- The inverse deck transformation acts by pullback on restricted units. -/
abbrev inverseDeck (g : L.2) : part A.point ⟶ part A.point := (A.deck g⁻¹).asIso.hom.left

instance inverseDeck_iso (g : L.2) : IsIso (A.inverseDeck g) :=
  inferInstanceAs (IsIso (((Over.forget _).mapIso (A.deck g⁻¹).asIso).hom))

theorem inverseDeck_comp (g : L.2) : A.inverseDeck g ≫ A.projection.left = A.projection.left :=
  Over.w (A.deck g⁻¹).asIso.hom

local notation "Y" => Over.mk (Hitchin.projection X (Over.mk s))

variable {I : Type d} [Fintype I] {Λ : Type e} {M : Type f} [AddCommGroup M]
  {N : Type u} [AddCommGroup N] [Fintype L.2]
  {J K V : CommGroupScheme (family X (Over.mk s)).left}
  (E : UnitRestriction A.projection.left J) (U : PowerCoordinates J K I)
  (b : Module.Basis I ℤ N) (Q : PowerCoordinates K V L.2) (ρ : Representation ℤ L.2 N)

/-- The sum of differences for simultaneous translation of the restricted
units and action on the cocharacter lattice. -/
def relations : V ⟶ K :=
  U.differences b Q ρ fun g => E.deckMap (A.inverseDeck g) (A.inverseDeck_comp g)

variable {rs : C.left.Opens} [Etale (π.left ∣_ rs)] [Etale P.hom]
  [IsNoetherian (splitCameralCover X P π a).left]
  {J₀ : CommGroupScheme C.left} (R : RootDatum Λ M N)
  (T₀ : RegularTorusChart rs π P J₀ M) (q : K ⟶ centralizer X J₀ a)
  (hα : SimplyTransitiveOver X rs π α) (hF : F.IsSplitting)
  (hq : (GroupScheme.baseChange (regularTest rs A.toSplit).hom).map (CommGroupScheme.groupHom q) =
    E.regularNormMap U b R ρ T₀ A.deck)

include hα hF hq in
theorem marked_norm [Smooth X.hom] [IsSeparated X.hom] (x : Over.mk s ⟶ X) :
    HasMarkedNorm X R T₀ a x t r A.projection E U b ρ q :=
  hasMarkedNorm_of_regular F α hπ L.2.subtype Subtype.val_injective A.deck A.deck_comm hα hF
    E U b R ρ T₀ q hq A.normal (inclusion A.point) rfl A.mark_spec

variable [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom]
  [IsProper X.hom] [GeometricallyConnected X.hom] [IsFinite π.left] [IsFinite P.hom]
  [IsAffineHom J.X.hom] [Smooth J.X.hom] [IsAffineHom K.X.hom] [Smooth K.X.hom]
  [IsAffineHom V.X.hom] [Smooth V.X.hom]
  [IsAffineHom (centralizer X J₀ a).X.hom] [Smooth (centralizer X J₀ a).X.hom]

/-- Degree gives the simultaneous relations on components. -/
def degreeRelations (ht : Set.range (t ≫ π.left) ⊆ rs) :
    DegreeRelations Y ρ (A.relations E U b Q ρ) := by
  let Z := Over.mk (((inclusion (A.z (IsLocalRing.closedPoint k)) ≫ A.ν) ≫
    (splitCameralCover X P π a).hom) ≫ Hitchin.projection X (Over.mk s))
  have hc := A.curve ht
  have : IsFinite A.projection.left := hc.finite
  have : Flat A.projection.left := hc.flat
  have : LocallyOfFinitePresentation A.projection.left := hc.presentation
  have : IsIntegral Z.left := hc.integral
  have : IsProper Z.hom := hc.proper
  have : SmoothOfRelativeDimension 1 Z.hom := hc.smooth
  exact E.modificationRelations (Z := Z) A.projection U b Q ρ A.inverseDeck A.inverseDeck_comp

include hα hF hq in
/-- For a right exact norm on Picard components, the degree isomorphism
sends the modification at the mark to its cocharacter in coinvariants. -/
theorem computes (ht : Set.range (t ≫ π.left) ⊆ rs) (x : Over.mk s ⟶ X)
    (he : (picardComponentsMap Y q).ker = (picardComponentsMap Y (A.relations E U b Q ρ)).range)
    (hs : Function.Surjective (picardComponentsMap Y q)) :
    ComputesMarkedClasses X R T₀ a x t r
      (cocharacterProjection ((A.degreeRelations E U b Q ρ ht).equiv he hs)) := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have h := A.marked_norm E U b ρ R T₀ q hα hF hq x
  let Z := Over.mk (((inclusion (A.z (IsLocalRing.closedPoint k)) ≫ A.ν) ≫
    (splitCameralCover X P π a).hom) ≫ Hitchin.projection X (Over.mk s))
  have hc := A.curve ht
  have : IsFinite A.projection.left := hc.finite
  have : Flat A.projection.left := hc.flat
  have : LocallyOfFinitePresentation A.projection.left := hc.presentation
  have : IsIntegral Z.left := hc.integral
  have : IsProper Z.hom := hc.proper
  have : SmoothOfRelativeDimension 1 Z.hom := hc.smooth
  exact h.computes (Z := Z) Q A.inverseDeck A.inverseDeck_comp he hs

end Langlands.Ngo.Hitchin.SplitComponent
