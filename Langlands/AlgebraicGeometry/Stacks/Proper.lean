import Langlands.AlgebraicGeometry.Stacks.BaseChange
import Langlands.AlgebraicGeometry.Stacks.TopologicalSpace
import Langlands.AlgebraicGeometry.AlgebraicSpace.ConnectedStructuralFibres
import Langlands.AlgebraicGeometry.AlgebraicSpace.SpaceMorphismProperties
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! # Proper stacks and the homeomorphism criterion over an algebraically closed field -/

universe u

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck

noncomputable section

namespace Langlands.AlgebraicGeometry.Stacks

variable {S S' : Scheme.{u}} (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1})

/-- Separatedness over `S` means properness of the diagonal over `S`. -/
def IsSeparatedStack : Prop :=
  ∀ (T : Over S) (x y : F.obj (.mk (op T))), ∃ A : AlgebraicSpace T.left,
    Nonempty (A.presheaf ≅ diagonalFiber F x y) ∧
    AlgebraicSpace.IsProperMorphism (AlgebraicSpace.structuralMorphism A)

/-- Local finite type on a smooth presentation. -/
def LocallyOfFiniteTypeStack : Prop :=
  ∃ (U : Over S) (ξ : F.obj (.mk (op U))), IsPresentation F (@Smooth) ξ ∧
    LocallyOfFiniteType U.hom

/-- A smooth presentation by a scheme of finite type over the base. -/
def FiniteTypeStack : Prop :=
  ∃ (U : Over S) (ξ : F.obj (.mk (op U))), IsPresentation F (@Smooth) ξ ∧
    LocallyOfFiniteType U.hom ∧ QuasiCompact U.hom

/-- Closedness on topological points after all changes of the base scheme. -/
def UniversallyClosedStack : Prop :=
  ∀ (T : Scheme.{u}) (s : T ⟶ S), IsClosedMap (pointsToBase (baseChange F s))

/-- Properness over the base scheme, for a stack with representable diagonal. -/
structure IsProperStack : Prop extends IsArtinStack F where
  separated : IsSeparatedStack F
  finiteType : FiniteTypeStack F
  universallyClosed : UniversallyClosedStack F

variable {F} (s : S' ⟶ S)

lemma IsSeparatedStack.hasSpaceDiagonal (h : IsSeparatedStack F) : HasSpaceDiagonal F := by
  intro T x y
  obtain ⟨A, e, _⟩ := h T x y
  exact ⟨A, e⟩

lemma IsSeparatedStack.baseChange (h : IsSeparatedStack F) :
    IsSeparatedStack (baseChange F s) := by
  intro T x y
  obtain ⟨A, ⟨e⟩, ha⟩ := h ((Over.map s).obj T) x y
  exact ⟨A, ⟨e ≪≫ (baseChangeDiagonalIso F s x y).symm⟩, ha⟩

lemma LocallyOfFiniteTypeStack.baseChange (h : LocallyOfFiniteTypeStack F) :
    LocallyOfFiniteTypeStack (baseChange F s) := by
  obtain ⟨U, ξ, hξ, hu⟩ := h
  exact ⟨_, _, hξ.baseChange s,
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd U.hom s))⟩

lemma FiniteTypeStack.baseChange (h : FiniteTypeStack F) :
    FiniteTypeStack (baseChange F s) := by
  obtain ⟨U, ξ, hξ, hu, hq⟩ := h
  exact ⟨_, _, hξ.baseChange s,
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd U.hom s)),
    inferInstanceAs (QuasiCompact (Limits.pullback.snd U.hom s))⟩

lemma FiniteTypeStack.locallyOfFiniteType (h : FiniteTypeStack F) :
    LocallyOfFiniteTypeStack F := by
  obtain ⟨U, ξ, hξ, hu, _⟩ := h
  exact ⟨U, ξ, hξ, hu⟩

/-- Universal closedness descends from a proper scheme whose map to the stack
is surjective on points after every scheme base change. -/
lemma universallyClosedStack_of_proper_cover {U : Over S} (ξ : F.obj (.mk (op U)))
    [IsProper U.hom]
    (hs : ∀ (T : Scheme.{u}) (t : T ⟶ S), Function.Surjective
      (pointOf (F := baseChange F t) ⟨(Over.pullback t).obj U, baseChangePoint F t ξ⟩)) :
    UniversallyClosedStack F := by
  intro T t Z hZ
  let X : ∫ᶜ (baseChange F t) := ⟨(Over.pullback t).obj U, baseChangePoint F t ξ⟩
  have e : pointsToBase (baseChange F t) '' Z =
      (Limits.pullback.snd U.hom t) '' (pointOf X ⁻¹' Z) := by
    change _ = (pointsToBase (baseChange F t) ∘ pointOf X) '' (pointOf X ⁻¹' Z)
    rw [Set.image_comp, Set.image_preimage_eq _ (hs T t)]
  rw [e]
  exact (Limits.pullback.snd U.hom t).isClosedMap _ (hZ.preimage (continuous_pointOf X))

/-- Geometric homeomorphism criterion for the product formula, over an algebraically
closed field. Only the component over the base itself is assumed to be an equivalence. -/
def ProperDMHomeomorphismStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k]
    (F G : LocallyDiscrete (Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1})
    (α : Pseudofunctor.StrongTrans F G),
    IsDeligneMumford F → IsProperStack F → IsDeligneMumford G →
    IsSeparatedStack G → LocallyOfFiniteTypeStack G →
    (α.app (.mk (op (Over.mk (𝟙 (Spec (CommRingCat.of k))))))).toFunctor.IsEquivalence →
    IsHomeomorph (pointsMap α) ∧ IsProperStack G

end Langlands.AlgebraicGeometry.Stacks
