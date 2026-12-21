import Langlands.Ngo.Hitchin.NormComparison
import Langlands.Ngo.Hitchin.ComponentNorm

/-! # Marked modifications through a common group model -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry
universe u v w d e f r
open Langlands.GroupScheme.FppfTorsor

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

open MarkedModification RegularTorusFrame

variable {I : Type w} [Fintype I] {L : Type d} {M : Type e} [AddCommGroup M]

/-- On a refinement of each marked modification, one lifted point gives parameters
whose cocharacter columns agree with the original transitions in a common model. -/
def HasMarkedComparison {B : Scheme.{u}} (X : Over B) {T C P : Over X.left}
    {rs : C.left.Opens} {π : T ⟶ C} {H : CommGroupScheme C.left}
    {N : Type u} [AddCommGroup N] (R : RootDatum L M N)
    (F : RegularTorusChart rs π P H M) {k : Type u} [Field k] {s : Spec (.of k) ⟶ B}
    (a : Parameter X C (Over.mk s)) (x : Over.mk s ⟶ X)
    (t : Spec (.of k) ⟶ T.left) (r : Spec (.of k) ⟶ P.left)
    {Z : Scheme.{u}} {p : Z ⟶ (family X (Over.mk s)).left}
    {J K B' : CommGroupScheme (family X (Over.mk s)).left}
    (E : UnitRestriction p J) (D : PowerCoordinates J K I)
    (b : Module.Basis I ℤ N) (j : centralizer X H a ⟶ B') (q : K ⟶ B') : Prop :=
  ∀ A : FramedModification X rs π P a x t r, ∃ (U : A.D.Refinement) (v : U.square.K ⟶ J.X),
    E.IsPointParameter U.square v ∧ ∀ n : N,
    v ≫ (CommGroupScheme.groupHom (D.column b n ≫ q)).hom.hom =
      cocharacterTransition R (A.refinedChart X F a x t r U) U.marked.u n ≫
        (CommGroupScheme.groupHom j).hom.hom

section
variable {G : Type v} [Group G] [Fintype G] {N : Type u} [AddCommGroup N]
variable {B : Scheme.{u}} {X : Over B} {T C P : Over X.left}
  {rs : C.left.Opens} {π : T ⟶ C} {H : CommGroupScheme C.left}
  {k : Type u} [Field k] {s : Spec (.of k) ⟶ B}
  {a : Parameter X C (Over.mk s)} {x : Over.mk s ⟶ X}
  {t : Spec (.of k) ⟶ T.left} {r : Spec (.of k) ⟶ P.left}
  {J K B' : CommGroupScheme (family X (Over.mk s)).left}
  {D : PowerCoordinates J K I} {b : Module.Basis I ℤ N} {R : RootDatum L M N}
  {ρ : Representation ℤ G N} {F : RegularTorusChart rs π P H M}
  {j : centralizer X H a ⟶ B'} {q : K ⟶ B'}

section Lift
variable
  {Z : Scheme.{u}} {ν : Z ⟶ (splitCameralCover X P π a).left}
  {z : Spec (.of k) ⟶ Z}
  {W : Type f} [Group W] {Θ : Type r} [Group Θ] {φ : Θ →* MulAut W}
  {H' : GroupScheme X.left} (S : DeckSections P H' φ)
  (α : SchemeAction H' T) (hπ : α.IsInvariant π)
  (ι : G →* SemidirectProduct W Θ φ) (hι : Function.Injective ι)
  (τ : G →* Aut (Over.mk (ν ≫ (splitCameralCover X P π a).hom)))
  (hτ : ∀ g, (τ g).asIso.hom.left ≫ ν = ν ≫ (splitCameralAction X a π S α hπ (ι g)).asIso.hom.left)
  (hα : SimplyTransitiveOver X rs π α) (hS : S.IsSplitting)
  {E : UnitRestriction (ν ≫ (splitCameralCover X P π a).hom) J}
  (h : E.IsNormComparison ν τ D b R ρ F j q)
  [IsSeparated (ν ≫ (splitCameralCover X P π a).hom)]

include hι hτ hα hS h in
/-- The lifted point gives a unit supported on the identity sheet of the overlap. -/
theorem FramedModification.ComponentLift.comparison [IsClosedImmersion (mark X x)]
    {A : FramedModification X rs π P a x t r} (U : A.ComponentLift ν z) :
    ∃ v : U.refinement.square.K ⟶ J.X, E.IsPointParameter U.refinement.square v ∧ ∀ n : N,
    v ≫ (CommGroupScheme.groupHom (D.column b n ≫ q)).hom.hom =
      cocharacterTransition R (A.refinedChart X F a x t r U.refinement) U.refinement.marked.u n ≫
        (CommGroupScheme.groupHom j).hom.hom := by
  let l : U.refinement.square.K ⟶ Over.mk (ν ≫ (splitCameralCover X P π a).hom) :=
    U.refinement.square.j ≫ Over.homMk U.lift U.base
  let A' := (A.E.restrict ((Over.map a.left).map A.Q.j)).restrict
    ((Over.map a.left).map U.refinement.overlapMap)
  have hd := split_deckSheet_disjoint S α hπ ι hι τ hτ hα hS A' (l := l.left) (Over.w l)
  have := U.openSheet
  obtain ⟨v, hv, hu⟩ := U.refinement.marked.exists_pointParameter U.base E
  refine ⟨v, hv, fun n => h.column A' l U.overlap hd ?_ n⟩
  rw [deckSheet_one]
  exact hu

include hι hτ hα hS h in
/-- Comparison on the regular locus implies comparison at every framed modification. -/
theorem hasMarkedComparison_of_normalization [Smooth X.hom] [IsSeparated X.hom]
    [Etale (π.left ∣_ rs)] [Etale P.hom] [IsNoetherian (splitCameralCover X P π a).left]
    {Y : Scheme.{u}} {ξ : Y ⟶ (splitCameralCover X P π a).left}
    (hξ : IsCurveNormalization ξ) (i : Z ⟶ Y) [IsOpenImmersion i] (hi : ν = i ≫ ξ)
    (hz : IsSplitMark X a π (𝟙 _) t r (z ≫ ν)) :
    HasMarkedComparison X R F a x t r E D b j q := by
  have : IsClosedImmersion (mark X x ≫ projection X (Over.mk s)) := by
    rw [mark_projection]
    infer_instance
  have : IsClosedImmersion (mark X x) := IsClosedImmersion.of_comp _ (projection X (Over.mk s))
  subst ν
  intro A
  obtain ⟨U⟩ := A.lift_normalized hξ i z hz
  exact ⟨U.refinement, U.comparison S α hπ ι hι τ hτ hα hS h⟩

end Lift

end

variable {G : Type v} [Group G] {N : Type u} [AddCommGroup N]
  {B : Scheme.{u}} {X : Over B} {T C P : Over X.left}
  {rs : C.left.Opens} {π : T ⟶ C} {H : CommGroupScheme C.left}
  {k : Type u} [Field k] {s : Spec (.of k) ⟶ B}
  {a : Parameter X C (Over.mk s)} {x : Over.mk s ⟶ X}
  {t : Spec (.of k) ⟶ T.left} {r : Spec (.of k) ⟶ P.left}
  {Z : Over (Spec (.of k))} {p : Z ⟶ Over.mk (projection X (Over.mk s))}
  {J K B' : CommGroupScheme (Over.mk (projection X (Over.mk s))).left}
  {E : UnitRestriction p.left J} {D : PowerCoordinates J K I}
  {b : Module.Basis I ℤ N} {R : RootDatum L M N}
  {ρ : Representation ℤ G N} {F : RegularTorusChart rs π P H M}
  {j : centralizer X H a ⟶ B'} {q : K ⟶ B'}
  [IsAlgClosed k] [IsIntegral Z.left] [IsProper Z.hom] [SmoothOfRelativeDimension 1 Z.hom]
  [IsFinite p.left] [Flat p.left] [LocallyOfFinitePresentation p.left]
  [IsAffineHom J.X.hom] [Smooth J.X.hom] [IsAffineHom K.X.hom] [Smooth K.X.hom]
  [IsAffineHom B'.X.hom] [Smooth B'.X.hom]
  [IsAffineHom (centralizer X H a).X.hom] [Smooth (centralizer X H a).X.hom]

local notation "Yₛ" => Over.mk (projection X (Over.mk s))

/-- The component after extension of the structure group is the image of
one cocharacter under the lattice degree parametrization and the norm. -/
theorem HasMarkedComparison.map_class (hm : HasMarkedComparison X R F a x t r E D b j q)
    (A : FramedModification X rs π P a x t r) (n : N)
    (g : A.Q.K ⟶ (centralizer X H a).X) (P : Picard X H a)
    (hg : HasCocharacterValues X a x t r R F A n g) (hP : IsModification A.Q.i A.Q.j g P) :
    picardComponentsMap Yₛ j (picardClass Yₛ (centralizer X H a) P) =
      picardComponentsMap Yₛ q ((D.latticeDegree (Y := Yₛ) (E.modificationDegree (Z := Z) p) b).symm n) := by
  obtain ⟨U, v, hv, hvn⟩ := hm A
  have h := U.modification hP
  rw [A.refined_values X R F a x t r U hg] at h
  have : IsOpenImmersion (𝟙 B'.toGrp : B'.toGrp ⟶ B'.toGrp).hom.hom.left :=
    inferInstanceAs (IsOpenImmersion (𝟙 B'.X.left))
  obtain ⟨P', hP'⟩ := (torsorModificationStatement _ B'.toGrp B'.toGrp (𝟙 _)
    U.square.U U.square.D U.square.K U.square.i U.square.j U.square.overlap U.square.excision
    (v ≫ (CommGroupScheme.groupHom (D.column b n ≫ q)).hom.hom)).1
  have hc := E.class_column (Y := Yₛ) (Z := Z) p D b q n hv hP'
  rw [hvn n] at hP'
  rw [class_map_modification Yₛ j U.square _ h hP'] at hc
  exact hc

/-- Transfer of a degree formula from a common model under an isomorphism
on components. -/
theorem HasMarkedComparison.computes (hm : HasMarkedComparison X R F a x t r E D b j q)
    (c : picardComponents Yₛ B' ≃+ ρ.Coinvariants)
    (hc : ∀ y, cocharacterProjection c (D.latticeDegree (Y := Yₛ) (E.modificationDegree (Z := Z) p) b y) =
      picardComponentsMap Yₛ q y)
    (hj : Function.Bijective (picardComponentsMap Yₛ j)) :
    ComputesMarkedClasses X R F a x t r
      (cocharacterProjection ((AddEquiv.ofBijective (picardComponentsMap Yₛ j) hj).trans c)) := by
  intro A n g P hg hP
  let e := AddEquiv.ofBijective (picardComponentsMap Yₛ j) hj
  have h := hm.map_class (Z := Z) (p := p) A n g P hg hP
  rw [← hc, AddEquiv.apply_symm_apply] at h
  exact (e.symm_apply_eq.mpr h.symm).symm

/-- Right exactness for the norm into the common model gives the degree formula. -/
theorem HasMarkedComparison.of_rightExact [Fintype G]
    {V : CommGroupScheme (Over.mk (projection X (Over.mk s))).left}
    [IsAffineHom V.X.hom] [Smooth V.X.hom]
    (hm : HasMarkedComparison X R F a x t r E D b j q)
    (Q : PowerCoordinates K V G) (ρ : Representation ℤ G N)
    (i : G → (Z.left ⟶ Z.left)) [∀ g, IsIso (i g)] (hi : ∀ g, i g ≫ p.left = p.left)
    (he : (picardComponentsMap Yₛ q).ker =
      (picardComponentsMap Yₛ (D.differences b Q ρ fun g => E.deckMap (i g) (hi g))).range)
    (hs : Function.Surjective (picardComponentsMap Yₛ q))
    (hj : Function.Bijective (picardComponentsMap Yₛ j)) :
    ComputesMarkedClasses X R F a x t r
      (cocharacterProjection ((AddEquiv.ofBijective (picardComponentsMap Yₛ j) hj).trans
        ((E.modificationRelations p D b Q ρ i hi).equiv he hs))) := by
  let d := E.modificationRelations p D b Q ρ i hi
  exact hm.computes (Z := Z) (p := p) (d.equiv he hs) (d.projection he hs) hj

end Langlands.Ngo.Hitchin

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
local notation "Y" => Over.mk (Hitchin.projection X (Over.mk s))

variable {I : Type d} [Fintype I] {Λ : Type e} {M : Type f} [AddCommGroup M]
  {N : Type u} [AddCommGroup N] [Fintype L.2]
  {J K V : CommGroupScheme (family X (Over.mk s)).left}
  (E : UnitRestriction A.projection.left J) (U : PowerCoordinates J K I)
  (b : Module.Basis I ℤ N) (Q : PowerCoordinates K V L.2) (ρ : Representation ℤ L.2 N)
variable {rs : C.left.Opens} [Etale (π.left ∣_ rs)] [Etale P.hom]
  [IsNoetherian (splitCameralCover X P π a).left]
  {J₀ : CommGroupScheme C.left} (R : RootDatum Λ M N)
  (T₀ : RegularTorusChart rs π P J₀ M)
  {B' : CommGroupScheme (family X (Over.mk s)).left}
  (j : centralizer X J₀ a ⟶ B') (q : K ⟶ B')
  (hα : SimplyTransitiveOver X rs π α) (hF : F.IsSplitting)
  (hq : E.IsNormComparison A.toSplit A.deck U b R ρ T₀ j q)
  [IsAffineHom B'.X.hom] [Smooth B'.X.hom]
variable [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom]
  [IsProper X.hom] [GeometricallyConnected X.hom] [IsFinite π.left] [IsFinite P.hom]
  [IsAffineHom J.X.hom] [Smooth J.X.hom] [IsAffineHom K.X.hom] [Smooth K.X.hom]
  [IsAffineHom V.X.hom] [Smooth V.X.hom]
  [IsAffineHom (centralizer X J₀ a).X.hom] [Smooth (centralizer X J₀ a).X.hom]

include hα hF hq in
/-- The marked component of the normalized cover computes the centralizer
classes if the norm presents a common model on components and `j` is bijective there. -/
theorem computes_of_comparison (ht : Set.range (t ≫ π.left) ⊆ rs) (x : Over.mk s ⟶ X)
    (he : (picardComponentsMap Y q).ker = (picardComponentsMap Y (A.relations E U b Q ρ)).range)
    (hs : Function.Surjective (picardComponentsMap Y q))
    (hj : Function.Bijective (picardComponentsMap Y j)) :
    ComputesMarkedClasses X R T₀ a x t r
      (cocharacterProjection ((AddEquiv.ofBijective (picardComponentsMap Y j) hj).trans
        ((A.degreeRelations E U b Q ρ ht).equiv he hs))) := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  let Z := Over.mk (((inclusion (A.z (IsLocalRing.closedPoint k)) ≫ A.ν) ≫
    (splitCameralCover X P π a).hom) ≫ Hitchin.projection X (Over.mk s))
  have hc := A.curve ht
  have : IsFinite A.projection.left := hc.finite
  have : Flat A.projection.left := hc.flat
  have : LocallyOfFinitePresentation A.projection.left := hc.presentation
  have : IsIntegral Z.left := hc.integral
  have : IsProper Z.hom := hc.proper
  have : SmoothOfRelativeDimension 1 Z.hom := hc.smooth
  have : IsSeparated (A.toSplit ≫ (splitCameralCover X P π a).hom) :=
    inferInstanceAs (IsSeparated A.projection.left)
  have h : HasMarkedComparison X R T₀ a x t r E U b j q :=
    hasMarkedComparison_of_normalization F α hπ L.2.subtype Subtype.val_injective A.deck A.deck_comm
      hα hF hq A.normal (inclusion A.point) rfl A.mark_spec
  exact h.of_rightExact (Z := Z) (p := A.projection) Q ρ A.inverseDeck A.inverseDeck_comp he hs hj

end Langlands.Ngo.Hitchin.SplitComponent
