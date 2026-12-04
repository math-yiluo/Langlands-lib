import Langlands.Covering.BrylinskiDeligne.TorusK2Cover
import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupTheory.ExtensionPullback
import Langlands.KTheory.MilnorK2Finite
import Mathlib.GroupTheory.GroupExtension.Basic

/-!
# The symbolic K₂ cover over a finite field

Brylinski–Deligne (2001), Introduction, printed p. 6: a central extension of a reductive group
`G` by `K₂` over a field `k` gives a central extension of `G(k)` by `K₂(k)`. Over a finite field
`K₂(k)` is trivial (Milnor (1971), Corollary 9.13, printed p. 78; here `MilnorK2.eq_one_of_finite`
for the symbolic group `MilnorK2 k`), so such an extension of `G(k)` is `G(k)` itself.

`groupExtension G` is the extension of any group `G` by `MilnorK2 k` with middle group `G`,
trivial inclusion and identity projection. `extensionEquiv` identifies every extension of `G` by
`MilnorK2 k` with it through its projection; consequently every homomorphism into `G` lifts
uniquely (`liftHom`, `liftHom_unique`) and every pullback splits (`pullbackSplitting`).
`torusPullbackEquiv` compares the pullback to the rational points of the torus of a split pinning
with the bisector cover `TorusK2Cover.groupExtension`, whose cocycle is the bilinear symbol
cocycle of Brylinski–Deligne (3.9.3), printed p. 31.
-/

noncomputable section

open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne.FiniteFieldK2Cover

open Langlands.GroupScheme Langlands.GroupTheory Langlands.KTheory

variable {k : Type*} [Field k] [Finite k]

/-- The extension of a group `G` by the symbolic Milnor K₂ of a finite field with middle group
`G` itself, trivial inclusion and identity projection. The inclusion is injective because
`MilnorK2 k` is trivial. For `G` the rational points of a group scheme over `k` this is the
extension of `G(k)` by `K₂(k)`. -/
def groupExtension (G : Type*) [Group G] : GroupExtension (MilnorK2 k) G G where
  inl := 1
  rightHom := MonoidHom.id G
  inl_injective := fun a b _ =>
    (MilnorK2.eq_one_of_finite a).trans (MilnorK2.eq_one_of_finite b).symm
  range_inl_eq_ker_rightHom := by
    ext g
    change (∃ a : MilnorK2 k, (1 : G) = g) ↔ g = 1
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨1, h.symm⟩⟩
  rightHom_surjective := fun g => ⟨g, rfl⟩

/-- The coefficient inclusion has central image. -/
theorem central (G : Type*) [Group G] :
    (groupExtension (k := k) G).inl.range ≤ Subgroup.center G := by
  rintro _ ⟨a, rfl⟩
  change (1 : G) ∈ Subgroup.center G
  exact (Subgroup.center G).one_mem

variable {E G H : Type*} [Group E] [Group G] [Group H]

/-- Projection identifies any extension by the symbolic Milnor K₂ of a finite field
with the identity extension on its base group. -/
def extensionEquiv (S : GroupExtension (MilnorK2 k) E G) :
    S.Equiv (groupExtension (k := k) G) :=
  GroupExtension.Equiv.ofMonoidHom S.rightHom S.rightHom_comp_inl rfl

@[simp] theorem extensionEquiv_apply (S : GroupExtension (MilnorK2 k) E G) (x : E) :
    extensionEquiv S x = S.rightHom x :=
  rfl

/-- A homomorphism to the base group lifts through the inverse of projection. -/
def liftHom (S : GroupExtension (MilnorK2 k) E G) (f : H →* G) : H →* E :=
  (extensionEquiv S).toMulEquiv.symm.toMonoidHom.comp f

@[simp] theorem rightHom_liftHom (S : GroupExtension (MilnorK2 k) E G) (f : H →* G) (x : H) :
    S.rightHom (liftHom S f x) = f x :=
  (extensionEquiv S).toMulEquiv.apply_symm_apply (f x)

theorem liftHom_unique (S : GroupExtension (MilnorK2 k) E G) (f : H →* G)
    (l : H →* E) (hl : S.rightHom.comp l = f) : l = liftHom S f := by
  apply MonoidHom.ext
  intro x
  apply (extensionEquiv S).toMulEquiv.injective
  change S.rightHom (l x) = S.rightHom (liftHom S f x)
  rw [rightHom_liftHom]
  exact DFunLike.congr_fun hl x

/-- The pullback along any group homomorphism is split by its unique lift, for instance along
the inclusion of the rational points of a unipotent subgroup. -/
def pullbackSplitting (S : GroupExtension (MilnorK2 k) E G) (f : H →* G) :
    (pullbackExtension S f).Splitting where
  __ := pullbackLift S.rightHom f (liftHom S f) (MonoidHom.id H)
    (MonoidHom.ext fun x => rightHom_liftHom S f x)
  rightInverse_rightHom _ := rfl

/-- On the maximal torus of a split pinning the finite-field cover recovers the
bisector extension, with identity maps on base and coefficients. -/
def torusPullbackEquiv {J : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom J.X.hom] (p : SplitPinning J)
    {Q : QuadraticForm ℤ (cocharacterLattice p.torus)} (D : Bisector Q) :
    (TorusK2Cover.groupExtension p.isSplitTorus D).Equiv
      (pullbackExtension (groupExtension (k := k) (rationalPoints J))
        (rationalPoints.map p.inclusion)) :=
  (extensionEquiv (TorusK2Cover.groupExtension p.isSplitTorus D)).trans
    (extensionEquiv (pullbackExtension (groupExtension (k := k) (rationalPoints J))
      (rationalPoints.map p.inclusion))).symm

/-- The comparison sends an element of the bisector cover lying over a torus point `t` to the
pair `(ι t, t)` of the pullback, where `ι` is the inclusion of the torus points. -/
theorem torusPullbackEquiv_apply {J : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom J.X.hom] (p : SplitPinning J)
    {Q : QuadraticForm ℤ (cocharacterLattice p.torus)} (D : Bisector Q)
    (e : TorusK2Cover.Extension p.isSplitTorus D) :
    (torusPullbackEquiv p D e).1 =
      (rationalPoints.map p.inclusion ((TorusK2Cover.groupExtension p.isSplitTorus D).rightHom e),
        (TorusK2Cover.groupExtension p.isSplitTorus D).rightHom e) := by
  have h₂ : (torusPullbackEquiv p D e).1.2 =
      (TorusK2Cover.groupExtension p.isSplitTorus D).rightHom e :=
    (torusPullbackEquiv p D).rightHom_map e
  have h₁ : (torusPullbackEquiv p D e).1.1 =
      rationalPoints.map p.inclusion (torusPullbackEquiv p D e).1.2 :=
    (torusPullbackEquiv p D e).property
  exact Prod.ext (h₁.trans (congrArg _ h₂)) h₂

end Langlands.Covering.BrylinskiDeligne.FiniteFieldK2Cover
