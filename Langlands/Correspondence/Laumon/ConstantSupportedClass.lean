import Langlands.Correspondence.Laumon.SupportedClassAdjunction
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleSquareCoherence

/-!
# Pullback of supported classes with constant coefficients

The coefficient object is pulled back from the ground field. The composition
isomorphism for ordinary pullback identifies its inverse image with the same
constant coefficient object on the new ambient scheme.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "L[" f "]" => boundedConstructibleUpperStar Λ ℓ f
local notation "R[" f "]" => boundedConstructibleLowerShriek ℓ f
local notation "C[" f "," g "]" => boundedConstructibleUpperStarComp Λ ℓ f g
local notation "unit(" Z ")" => (𝟙_ (Dᵇc(Over.left Z)⟦Λ⟧))

section Coefficient

variable {X Y Z : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
  (T : Dᵇc((point k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)

/-- The comparison of ordinary pullbacks of a coefficient from the field. -/
def upperStarFromPointIso (g : X ⟶ Y) :
    L[g].obj (L[toPoint Y].obj T) ≅ L[toPoint X].obj T :=
  ((C[g, toPoint Y]).app T).symm ≪≫
    eqToIso (congrArg (fun h : X ⟶ point k ↦ L[h].obj T) (comp_toPoint g))

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Comparison with the constant coefficient object respects composition. -/
theorem upperStarFromPointIso_paste (f : X ⟶ Y) (g : Y ⟶ Z) :
    C[f, g].hom.app (L[toPoint Z].obj T) ≫
        L[f].map (upperStarFromPointIso ℓ T g).hom ≫ (upperStarFromPointIso ℓ T f).hom =
      (upperStarFromPointIso ℓ T (f ≫ g)).hom := by
  simp only [upperStarFromPointIso, Iso.trans_hom, Iso.symm_hom, Iso.app_inv,
    eqToIso.hom, Functor.map_comp, Category.assoc]
  rw [reassoc_of% (boundedConstructibleUpperStarComp_hom_app_map_inv_app Λ ℓ f g (toPoint Z) T),
    reassoc_of% (boundedConstructibleUpperStarComp_hom_app_map_eqToHom_inv_app Λ ℓ
      (comp_toPoint g) f T)]
  simp only [eqToHom_trans]

end Coefficient

section Pullback

variable {A B X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType A.hom] [QuasiCompact A.hom] [IsSeparated A.hom]
  [LocallyOfFiniteType B.hom] [QuasiCompact B.hom] [IsSeparated B.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  (T : Dᵇc((point k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
  {a : A ⟶ X} {b : B ⟶ Y} {h : A ⟶ B} {g : X ⟶ Y}

set_option backward.isDefEq.respectTransparency false in
/-- Pull back a supported class with coefficient pulled back from the field. -/
def supportedClassPullbackFromPoint (sq : IsPullback h a b g) :
    (R[b].obj unit(B) ⟶ L[toPoint Y].obj T) →+
      (R[a].obj unit(A) ⟶ L[toPoint X].obj T) where
  toFun z := supportedClassPullback ℓ sq z ≫ (upperStarFromPointIso ℓ T g).hom
  map_zero' := by rw [map_zero, zero_comp]
  map_add' z w := by rw [map_add, Preadditive.add_comp]

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem supportedClassPullbackFromPoint_apply (sq : IsPullback h a b g)
    (z : R[b].obj unit(B) ⟶ L[toPoint Y].obj T) :
    supportedClassPullbackFromPoint ℓ T sq z =
      supportedClassPullback ℓ sq z ≫ (upperStarFromPointIso ℓ T g).hom := rfl

variable {D Z : Over (Spec (.of k))}
  [LocallyOfFiniteType D.hom] [QuasiCompact D.hom] [IsSeparated D.hom]
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
  {d : D ⟶ Z} {c : B ⟶ D} {v : Y ⟶ Z}

set_option backward.isDefEq.respectTransparency false in
/-- Two supported pullbacks with coefficients from the field compose. -/
theorem supportedClassPullbackFromPoint_paste (sq₁ : IsPullback h a b g)
    (sq₂ : IsPullback c b d v) (z : R[d].obj unit(D) ⟶ L[toPoint Z].obj T) :
    supportedClassPullbackFromPoint ℓ T sq₁ (supportedClassPullbackFromPoint ℓ T sq₂ z) =
      supportedClassPullbackFromPoint ℓ T (sq₁.paste_horiz sq₂) z := by
  rw [supportedClassPullbackFromPoint_apply ℓ T sq₁,
    supportedClassPullbackFromPoint_apply ℓ T sq₂, supportedClassPullback_comp,
    ← supportedClassPullback_paste_horiz ℓ sq₁ sq₂ z]
  simp only [Category.assoc, upperStarFromPointIso_paste,
    supportedClassPullbackFromPoint_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Equality of the two horizontal maps identifies the pullbacks of a constant supported class. -/
theorem supportedClassPullbackFromPoint_congr {h' : A ⟶ B} {g' : X ⟶ Y}
    (sq : IsPullback h a b g) (sq' : IsPullback h' a b g')
    (hh : h = h') (hg : g = g') (z : R[b].obj unit(B) ⟶ L[toPoint Y].obj T) :
    supportedClassPullbackFromPoint ℓ T sq z = supportedClassPullbackFromPoint ℓ T sq' z := by
  subst h' g'
  rfl

end Pullback

section Identity

variable {A X : Over (Spec (.of k))}
  [LocallyOfFiniteType A.hom] [QuasiCompact A.hom] [IsSeparated A.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  (T : Dᵇc((point k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
  {a : A ⟶ X}

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Supported pullback along the identity preserves a class with coefficients from the field. -/
@[simp]
theorem supportedClassPullbackFromPoint_id (sq : IsPullback (𝟙 A) a a (𝟙 X))
    (z : R[a].obj unit(A) ⟶ L[toPoint X].obj T) :
    supportedClassPullbackFromPoint ℓ T sq z = z := by
  let F := supportedClassPullbackFromPoint ℓ T sq
  have : L[𝟙 X].Faithful := Functor.Faithful.of_iso
    (boundedConstructibleUpperStarId Λ ℓ X).symm
  have hF : Function.Injective F := by
    intro r s hrs
    simp only [F, supportedClassPullbackFromPoint_apply, supportedClassPullback_apply,
      cancel_mono, cancel_epi] at hrs
    exact L[𝟙 X].map_injective hrs
  apply hF
  exact (supportedClassPullbackFromPoint_paste ℓ T sq sq z).trans
    (supportedClassPullbackFromPoint_congr ℓ T (sq.paste_horiz sq) sq
      (Category.id_comp _) (Category.id_comp _) z)

end Identity

end AlgebraicGeometry.ProEtale.CondensedRing

#print axioms AlgebraicGeometry.ProEtale.CondensedRing.supportedClassPullbackFromPoint_paste
#print axioms AlgebraicGeometry.ProEtale.CondensedRing.supportedClassPullbackFromPoint_id
