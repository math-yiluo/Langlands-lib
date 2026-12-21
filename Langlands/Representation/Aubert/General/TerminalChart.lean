import Langlands.Representation.Aubert.General.GroupTransport
import Langlands.Representation.Aubert.General.Naturality

/-! # Transport of the signed terminal quotient through a group chart -/

noncomputable section
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Aubert.General.Complex
open CategoryTheory

universe i g r

/-- A family in removed-root coordinates for the normalized Aubert complex. -/
structure ParabolicFamily (ι : Type i) (G : Type g) [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] where
  P : Finset ι → Subgroup G
  M : Finset ι → Subgroup G
  U : Finset ι → Subgroup G
  dec : ∀ s, IsSemidirectDecomposition (P s) (M s) (U s)
  closed : ∀ s, IsClosed (U s : Set G)
  unimod : ∀ s, IsUnimodularModulus (U s) (closed s)
  anti : Antitone P
  mono : Monotone U

variable {ι : Type i} {G H : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H]

/-- Both families have the same ordered root indices. A chart changes the
ambient group while preserving each parabolic, Levi and radical. -/
structure FamilyChart (C : ParabolicFamily ι G) (B : ParabolicFamily ι H) where
  e : H ≃ₜ* G
  parabolic : ∀ s x, x ∈ B.P s ↔ e x ∈ C.P s
  levi : ∀ s x, x ∈ B.M s ↔ e x ∈ C.M s
  radical : ∀ s x, x ∈ B.U s ↔ e x ∈ C.U s

namespace FamilyChart
variable {C : ParabolicFamily ι G} {B : ParabolicFamily ι H} (E : FamilyChart C B)
    (A : SmoothRep.{0,g,max g r} ℂ G)

/-- Use the two normalized change-of-group isomorphisms on each term. -/
def termIso (s : Finset ι) :
    inductionJacquetFunctor.{g,r} (C.dec s) (C.closed s) ⋙ SmoothRep.pullbackFunctor E.e ≅
      SmoothRep.pullbackFunctor E.e ⋙ inductionJacquetFunctor (B.dec s) (B.closed s) :=
  Functor.isoWhiskerLeft (jacquetFunctor (C.dec s) (C.closed s))
    (GroupTransport.inductionIso (C.dec s) (B.dec s) E.e (E.parabolic s) (E.levi s)
      (E.radical s) (C.closed s) (B.closed s)) ≪≫
  Functor.isoWhiskerRight (GroupTransport.jacquetIso (C.dec s) (B.dec s) E.e (E.levi s)
    (E.radical s) (C.closed s) (B.closed s)) (normalizedInductionFunctor (B.dec s) (B.closed s))

variable [LinearOrder ι]

/-- The change of group respects all the inclusion maps of the cut diagram. -/
def diagramEquiv : CutComplex.Diagram.Equivalence
    (diagram C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono A)
    (diagram B.P B.M B.U B.dec B.closed B.unimod B.anti B.mono (SmoothRep.pullback E.e A)) where
  obj s := (SmoothRep.equivOfIso ((E.termIso.{i,g,r} s).app A)).toLinearEquiv
  natural {s t} h f := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    let j (a : Finset ι) := SmoothRep.hom (GroupTransport.jacquetIsoApp (C.dec a) (B.dec a)
      E.e (E.levi a) (E.radical a) (C.closed a) (B.closed a) A).hom
    let v := Induction.eval (C.P s) (coefficientRepresentation C.P C.M C.U C.dec C.closed A s) f (E.e x)
    change j t (Jacquet.Localization.transitionLinear (C.U s) (C.U t) (C.mono h) 1 1
        (fun _ => rfl) A.representation v) =
      Jacquet.Localization.transitionLinear (B.U s) (B.U t) (B.mono h) 1 1 (fun _ => rfl)
        (SmoothRep.pullback E.e A).representation (j s v)
    obtain ⟨w, hw⟩ := Jacquet.Localization.mk_surjective A.representation (C.U s) 1 v
    rw [← hw]
    rfl

variable [Fintype ι]

/-- Product of the term comparisons in degree `k`. -/
def degree (k : ℕ) : Degree C.P C.M C.U C.dec C.closed A k ≃ₗ[ℂ]
    Degree B.P B.M B.U B.dec B.closed (SmoothRep.pullback E.e A) k :=
  (E.diagramEquiv A).degreeEquiv k

theorem degree_differential (k : ℕ) (x : Degree C.P C.M C.U C.dec C.closed A k) :
    E.degree A (k + 1) (differential C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono A k x) =
      differential B.P B.M B.U B.dec B.closed B.unimod B.anti B.mono (SmoothRep.pullback E.e A)
        k (E.degree A k x) :=
  (E.diagramEquiv A).degreeEquiv_differential k x

/-- In every degree the transported incoming boundary is exactly the new one. -/
theorem map_boundary (k : ℕ) :
    (boundary C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono A k).map
        (E.degree A k).toLinearMap =
      boundary B.P B.M B.U B.dec B.closed B.unimod B.anti B.mono (SmoothRep.pullback E.e A) k := by
  cases k with
  | zero => exact Submodule.map_bot _
  | succ k =>
    apply le_antisymm
    · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨E.degree A k y, (E.degree_differential A k y).symm⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := (E.degree A k).surjective y
      exact ⟨_, ⟨x, rfl⟩, E.degree_differential A k x⟩

omit [Fintype ι] in
theorem degree_action (k : ℕ) (y : H) (x : Degree C.P C.M C.U C.dec C.closed A k) :
    E.degree A k (degreeRepresentation C.P C.M C.U C.dec C.closed A k (E.e y) x) =
    degreeRepresentation B.P B.M B.U B.dec B.closed (SmoothRep.pullback E.e A) k y (E.degree A k x) := by
  funext s
  exact LinearMap.congr_fun ((SmoothRep.hom ((E.termIso.{i,g,r} s.1).app A).hom).isIntertwining' y)
    (x s)

/-- On the actual terminal quotients the diagram isomorphism is equivariant. -/
def quotientIso (k : ℕ) :
    SmoothRep.pullback E.e (terminalObject C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono A k) ≅
      terminalObject B.P B.M B.U B.dec B.closed B.unimod B.anti B.mono (SmoothRep.pullback E.e A) k :=
  SmoothRep.mkIso (Representation.Equiv.mk (Submodule.Quotient.equiv _ _
    (E.degree A k) (E.map_boundary A k)) (fun y => by
      apply Submodule.linearMap_qext
      apply LinearMap.ext
      intro x
      exact congrArg (boundary B.P B.M B.U B.dec B.closed B.unimod B.anti B.mono
        (SmoothRep.pullback E.e A) k).mkQ (E.degree_action A k y x)))

omit [Fintype ι] [LinearOrder ι] [LocallyCompactSpace H] [NonarchimedeanGroup H]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem square {P Q : SmoothRep.{0,g,r} ℂ G ⥤ SmoothRep.{0,g,r} ℂ H}
    (a : P ≅ Q) {X Y : SmoothRep.{0,g,r} ℂ G} (f : X ⟶ Y) (x : P.obj X) :
    SmoothRep.hom (a.app Y).hom (SmoothRep.hom (P.map f) x) =
      SmoothRep.hom (Q.map f) (SmoothRep.hom (a.app X).hom x) :=
  congrArg (fun u : P.obj X ⟶ Q.obj Y => SmoothRep.hom u x) (a.hom.naturality f)

omit [Fintype ι] in
theorem degree_natural {A A' : SmoothRep.{0,g,max g r} ℂ G} (f : A ⟶ A') (k : ℕ)
    (x : Degree C.P C.M C.U C.dec C.closed A k) :
    E.degree A' k (degreeMap C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono f k x) =
    degreeMap B.P B.M B.U B.dec B.closed B.unimod B.anti B.mono
      ((SmoothRep.pullbackFunctor E.e).map f) k (E.degree A k x) := by
  funext s
  exact square (E.termIso.{i,g,r} s.1) f (x s)

/-- The comparison is natural in all smooth maps and preserves the signed
quotient at the specified degree. -/
def terminalIso (k : ℕ) :
    terminalFunctor.{i,g,r} C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono k ⋙
        SmoothRep.pullbackFunctor E.e ≅
      SmoothRep.pullbackFunctor E.e ⋙ terminalFunctor.{i,g,r} B.P B.M B.U B.dec B.closed
        B.unimod B.anti B.mono k :=
  NatIso.ofComponents (fun A => E.quotientIso A k) (fun {A A'} f => by
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    apply DFunLike.ext
    intro v
    obtain ⟨x, rfl⟩ := terminalProjection_surjective C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono A k v
    exact congrArg (boundary B.P B.M B.U B.dec B.closed B.unimod B.anti B.mono
      (SmoothRep.pullback E.e A') k).mkQ (E.degree_natural f k x))

end FamilyChart
end Langlands.Aubert.General.Complex
