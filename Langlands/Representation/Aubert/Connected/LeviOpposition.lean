import Langlands.Representation.Aubert.Connected.Parabolic
import Langlands.Group.RelativeWeylAssociatedSubsetEquiv
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! # Opposition on the full-rank Levi categories -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
universe u v

namespace Langlands.Aubert.General.RationalPointFamily.Connected
open GroupScheme Group.RelativeWeylIndexing SmoothRep FaceStage
open Langlands.AlgebraicGeometry.PointTopology

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology
  rationalFaceLeviAffine rationalFaceLeviTopology

/-- After using the two pullback coordinates in succession, the comparison
from the square acts by the specified element of the initial group. -/
def IsOppositionSquare {B : Type*} [Category* B] {H J : Type u} [Group H] [Group J]
    [TopologicalSpace H] [TopologicalSpace J] (W : B ⥤ B) (s : W ⋙ W ≅ 𝟭 B)
    (P : B ⥤ SmoothRep.{0,u,v} ℂ H) (Q : B ⥤ SmoothRep.{0,u,v} ℂ J)
    (e : H ≃ₜ* J) (d : J ≃ₜ* H) (a : W ⋙ P ≅ Q ⋙ pullbackFunctor e)
    (b : W ⋙ Q ≅ P ⋙ pullbackFunctor d) (m : H) : Prop :=
  ∀ (Y : B) (x : P.obj (W.obj (W.obj Y))),
    SmoothRep.hom (P.map (s.hom.app Y)) x = (P.obj Y).representation m
      (SmoothRep.hom (b.hom.app Y) (SmoothRep.hom (a.hom.app (W.obj Y)) x))

section
variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)
  (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (t : ℕ)

/-- Evaluate a Levi family on the literal subgroup of the ambient group. -/
def literalComponent (K : Index i ν t) :
    LeviFamily.{u,v} hG i ν hi hν t ⥤ SmoothRep.{0,u,max (u+1) v} ℂ (levi i ν K.val) := by
  let := (aubertLeviScheme_isConnectedReductive hG i ν hi hν K.val).isAffineHom
  let b := leviRationalPointHomeomorph i ν K.val
  exact {
    obj Y := pullback b.symm (Y K).obj
    map f := (pullbackFunctor b.symm).map (f K).hom }

/-- Addition of arrows is pointwise in the Levi index. -/
local instance leviFamilyPreadditive : Preadditive (LeviFamily.{u,v} hG i ν hi hν t) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ K, X K ⟶ Y K))
  add_comp _ _ _ f f' g := by
    funext K
    exact Preadditive.add_comp _ _ _ (f K) (f' K) (g K)
  comp_add _ _ _ f g g' := by
    funext K
    exact Preadditive.comp_add _ _ _ (f K) (g K) (g' K)

variable [Mono i.hom.hom.left] [Fintype (SimpleRoot i ν)] [LinearOrder (SimpleRoot i ν)] [Fintype (Weyl i)]
local notation "cs" => canonicalCoxeterSystem hG i hi ν hν

/-- A coherent involution with specified longest lifts and coordinates. At a
fixed index the square of the lift can act nontrivially on the Levi module. -/
structure LeviOpposition where
  W : (LeviFamily.{u,v} hG i ν hi hν t) ⥤ (LeviFamily.{u,v} hG i ν hi hν t)
  additive : W.Additive
  s : W ⋙ W ≅ 𝟭 (LeviFamily.{u,v} hG i ν hi hν t)
  coherent : ∀ Y, W.map (s.hom.app Y) = s.hom.app (W.obj Y)
  n : Index i ν t → Group.RelativeWeyl.normalizer (torusPoints i)
  lift : ∀ K, QuotientGroup.mk (n K) = longestRep cs K.val
  paired : ∀ K J : Index i ν t, associatedSubset cs K.val = J.val → K ≠ J → n J = (n K)⁻¹
  e : ∀ K J : Index i ν t, associatedSubset cs K.val = J.val →
    levi i ν K.val ≃ₜ* levi i ν J.val
  conj : ∀ K J h x, (e K J h x).val = (n K).val⁻¹ * x.val * (n K).val
  view : ∀ K J h, W ⋙ literalComponent hG i ν hi hν t K ≅
    literalComponent hG i ν hi hν t J ⋙ pullbackFunctor (e K J h)
  square : ∀ (K J : Index i ν t) (h : associatedSubset cs K.val = J.val)
    (h' : associatedSubset cs J.val = K.val),
    ∃ m : levi i ν K.val, m.val = (n K).val * (n J).val ∧
      IsOppositionSquare W s (literalComponent hG i ν hi hν t K)
        (literalComponent hG i ν hi hν t J) (e K J h) (e J K h') (view K J h) (view J K h') m

end

/-- Existence on the actual product of cuspidal support categories. -/
def LeviOppositionStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G)
    [IsAffineHom G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    [Fintype (SimpleRoot i ν)] [LinearOrder (SimpleRoot i ν)] [Fintype (Weyl i)]
    (t : ℕ), Nonempty (LeviOpposition.{u,v} hG i ν hi hν t)

end Langlands.Aubert.General.RationalPointFamily.Connected
