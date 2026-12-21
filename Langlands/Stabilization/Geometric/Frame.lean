import Langlands.GroupScheme.Derived.Basic
import Langlands.GroupScheme.GaloisCocycle
import Langlands.GroupScheme.LocalGroupIso
import Langlands.GroupScheme.Rational.Characters
import Langlands.GroupScheme.Reductive.QuasiSplit
import Langlands.GroupScheme.SimplyConnected.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.Topology.LocallyConstant.Basic

/-! # Frames of multiple groups and the component condition for K-groups -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.Geometric

/-- A connected reductive component with its derived inclusion and simply connected cover. -/
structure Component (F : Type u) [Field F] [CharZero F] where
  G : GroupScheme (Spec (CommRingCat.of F))
  reductive : IsConnectedReductive G
  der : GroupScheme (Spec (CommRingCat.of F))
  d : der ⟶ G
  derived : IsDerivedSubgroup d
  sc : GroupScheme (Spec (CommRingCat.of F))
  π : sc ⟶ der
  cover : IsSimplyConnectedCover π

variable {F : Type u} [Field F] [CharZero F]

/-- The ordinary group of rational points of a single component. -/
abbrev Component.points (C : Component F) : Type u :=
  rationalPoints C.G

/-- Projection from the simply connected cover to the component on test points. -/
def Component.project (C : Component F) {T : Over (Spec (CommRingCat.of F))}
    (x : T ⟶ C.sc.X) : T ⟶ C.G.X :=
  x ≫ (C.π ≫ C.d).hom.hom

/-- The geometric point of the base used for the frame. -/
abbrev barSpec (F : Type u) [Field F] :=
  GaloisCocycle.cover F (AlgebraicClosure F)

/-- Precomposition by this arrow gives the left action on geometric points. -/
def galArrow (σ : Field.absoluteGaloisGroup F) : barSpec F ⟶ barSpec F :=
  GaloisCocycle.arrow F (AlgebraicClosure F) σ

/-- Arthur's frame. The isomorphism in position `i j` goes from `j` to `i`. -/
structure Frame {I : Type} (C : I → Component F) where
  ψ : ∀ i j, LocalGroupIso (C j).G (C i).G (barSpec F)
  ψsc : ∀ i j, LocalGroupIso (C j).sc (C i).sc (barSpec F)
  lift : ∀ i j {T : Over (Spec (CommRingCat.of F))} (a : T ⟶ barSpec F)
    (x : T ⟶ (C j).sc.X),
    (C i).project ((ψsc i j).toFun a x) = (ψ i j).toFun a ((C j).project x)
  u : ∀ i (_j : I), Field.absoluteGaloisGroup F → (barSpec F ⟶ (C i).sc.X)
  locallyConstant : ∀ i j, IsLocallyConstant (u i j)
  inner : ∀ i j (σ : Field.absoluteGaloisGroup F) {T : Over (Spec (CommRingCat.of F))}
    (a : T ⟶ barSpec F) (x : T ⟶ (C j).G.X),
    (ψ i j).toFun a x = MulAut.conj ((C i).project (a ≫ u i j σ))
      ((ψ i j).toFun (a ≫ galArrow σ) x)
  comp : ∀ i j k {T : Over (Spec (CommRingCat.of F))} (a : T ⟶ barSpec F)
    (x : T ⟶ (C k).G.X),
    (ψ i k).toFun a x = (ψ i j).toFun a ((ψ j k).toFun a x)
  comp_u : ∀ i j k σ,
    u i k σ = (ψsc i j).toFun (𝟙 _) (u j k σ) * u i j σ

namespace Frame

variable {I : Type} {C : I → Component F}

/-- Simultaneous inner change of the isomorphisms and their chosen cochains. -/
def Equivalent (f f' : Frame C) : Prop :=
  ∃ g : ∀ i (_j : I), barSpec F ⟶ (C i).sc.X,
    (∀ i j {T : Over (Spec (CommRingCat.of F))} (a : T ⟶ barSpec F) (x : T ⟶ (C j).G.X),
      (f'.ψ i j).toFun a x =
        MulAut.conj ((C i).project (a ≫ g i j)) ((f.ψ i j).toFun a x)) ∧
    ∀ i j σ, f'.u i j σ = g i j * f.u i j σ * (galArrow σ ≫ g i j)⁻¹

/-- The whole inner class of a frame. -/
def IsClass (s : Set (Frame C)) : Prop :=
  ∃ f ∈ s, ∀ f', f' ∈ s ↔ f.Equivalent f'

/-- Restriction to a subfamily of components. -/
def restrict (f : Frame C) {J : Type} (e : J ↪ I) : Frame (fun j => C (e j)) where
  ψ i j := f.ψ (e i) (e j)
  ψsc i j := f.ψsc (e i) (e j)
  lift i j := f.lift (e i) (e j)
  u i j := f.u (e i) (e j)
  locallyConstant i j := f.locallyConstant (e i) (e j)
  inner i j := f.inner (e i) (e j)
  comp i j k := f.comp (e i) (e j) (e k)
  comp_u i j k := f.comp_u (e i) (e j) (e k)

/-- The continuous crossed homomorphism condition in the simply connected cover. -/
def IsCocycle (A : Component F)
    (c : Field.absoluteGaloisGroup F → (barSpec F ⟶ A.sc.X)) : Prop :=
  IsLocallyConstant c ∧ ∀ σ τ, c (σ * τ) = c σ * (galArrow σ ≫ c τ)

/-- Equality of classes after projection to the component, with the coboundary in `G`. -/
def SameImage (A : Component F)
    (c d : Field.absoluteGaloisGroup F → (barSpec F ⟶ A.sc.X)) : Prop :=
  ∃ g : barSpec F ⟶ A.G.X, ∀ σ,
    A.project (d σ) = g * A.project (c σ) * (galArrow σ ≫ g)⁻¹

/-- The components enumerate the image of `H¹(F,Gsc)` in `H¹(F,G)` from every base component. -/
def IsK (f : Frame C) : Prop :=
  (∀ i j, IsCocycle (C i) (f.u i j)) ∧
  ∀ i c, IsCocycle (C i) c → ∃! j, SameImage (C i) c (f.u i j)

end Frame

/-- The finite family of components with an inner class of frames. -/
structure MultipleGroup (F : Type u) [Field F] [CharZero F] where
  Index : Type
  nonempty : Nonempty Index
  finite : Finite Index
  component : Index → Component F
  frames : Set (Frame component)
  isClass : Frame.IsClass frames

/-- The K-condition on a multiple group, before adding any global local product. -/
def MultipleGroup.IsK (G : MultipleGroup F) : Prop :=
  ∀ f ∈ G.frames, f.IsK

/-- It suffices that one component be quasi-split over the base. -/
def MultipleGroup.IsQuasiSplit (G : MultipleGroup F) : Prop :=
  ∃ i, Langlands.GroupScheme.IsQuasiSplit (G.component i).G

/-- A multiple group with the component condition, over a local field or before
specifying the local product structure over a global field. -/
structure KFamily (F : Type u) [Field F] [CharZero F] extends MultipleGroup F where
  isK : toMultipleGroup.IsK

/-- Over a local field the component condition gives the full K-group definition. -/
abbrev LocalKGroup (F : Type u) [Field F] [CharZero F] := KFamily F

/-- Rational points of a multiple group, retaining their component tags. -/
abbrev MultipleGroup.points (G : MultipleGroup F) : Type u :=
  Σ i, (G.component i).points

/-- Adjoin the proposed quasi-split component at the extra index `none`. -/
def MultipleGroup.adjoin (G : MultipleGroup F) (A : Component F) :
    Option G.Index → Component F
  | none => A
  | some i => G.component i

/-- A quasi-split inner twist of the whole multiple group. The class on the enlarged
family restricts to the given class on the original components. -/
structure QuasiSplitTwist (G : MultipleGroup F) where
  star : Component F
  quasiSplit : IsQuasiSplit star.G
  frames : Set (Frame (G.adjoin star))
  isClass : Frame.IsClass frames
  compatible : ∃ f ∈ frames, f.restrict ⟨some, Option.some_injective _⟩ ∈ G.frames

end Langlands.Stabilization.Geometric
