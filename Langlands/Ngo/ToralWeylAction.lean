import Langlands.Ngo.ToralQuotient
import Mathlib.AlgebraicGeometry.Restrict

/-! # Weyl translations of the split toral cover -/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w z

namespace Langlands.Ngo

section Algebra

variable (k : Type u) [CommRing k] {ι : Type v} {X : Type w} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y)

/-- The Weyl action on polynomial functions as automorphisms over the invariant ring. -/
def toralInvariantAction :
    P.weylGroup →* (toralAlgebra k X →ₐ[toralInvariants k P] toralAlgebra k X) where
  toFun w := { (toralAction k P w).toRingHom with commutes' := fun a => a.property w }
  map_one' := by
    ext a
    exact AlgHom.congr_fun (map_one (toralAction k P)) a
  map_mul' w v := by
    ext a
    exact AlgHom.congr_fun (map_mul (toralAction k P) w v) a

/-- The subalgebra recovers all fixed elements for the action over the quotient. -/
theorem toralInvariantAction_fixed (a : toralAlgebra k X)
    (h : ∀ g, toralInvariantAction k P g a = a) :
    ∃ b, algebraMap (toralInvariants k P) (toralAlgebra k X) b = a :=
  ⟨⟨a, h⟩, rfl⟩

/-- Any ideal containing a root form contains the pullback of the discriminant. -/
theorem rootDiscriminant_mem_of_root_mem [Finite ι] {I : Ideal (toralAlgebra k X)}
    {i : ι} (h : toralLinear k (P.root i) ∈ I) :
    algebraMap (toralInvariants k P) (toralAlgebra k X) (rootDiscriminant k P) ∈ I := by
  classical
  let := Fintype.ofFinite ι
  change (rootDiscriminant k P).val ∈ I
  rw [rootDiscriminant_val]
  exact I.mem_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) h

end Algebra

variable (k : Type u) [CommRing k] {ι : Type v} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y)

/-- Left translation on the split toral Lie algebra, with inverse pullback. -/
def toralTranslate (w : P.weylGroup) : (toralSpace k X).left ⟶ (toralSpace k X).left :=
  Spec.map (CommRingCat.ofHom (toralAction k P w⁻¹).toRingHom)

@[simp] theorem toralTranslate_one : toralTranslate k P 1 = 𝟙 _ := by
  unfold toralTranslate
  rw [inv_one, map_one]
  exact Spec.map_id _

theorem toralTranslate_mul (w v : P.weylGroup) :
    toralTranslate k P (w * v) = toralTranslate k P v ≫ toralTranslate k P w := by
  unfold toralTranslate
  rw [mul_inv_rev, map_mul]
  exact Spec.map_comp (CommRingCat.ofHom (toralAction k P w⁻¹).toRingHom)
    (CommRingCat.ofHom (toralAction k P v⁻¹).toRingHom)

@[reassoc (attr := simp)] theorem toralTranslate_cover (w : P.weylGroup) :
    toralTranslate k P w ≫ (toralCover k P).left = (toralCover k P).left := by
  let i := CommRingCat.ofHom (toralInvariants k P).val.toRingHom
  let f := CommRingCat.ofHom (toralAction k P w⁻¹).toRingHom
  have h : i ≫ f = i := by
    ext a
    exact a.property w⁻¹
  exact (Spec.map_comp i f).symm.trans (congrArg Spec.map h)

variable [Finite ι]

/-- The open in the toral Lie algebra lying over the regular locus. -/
abbrev toralRegularSource : (toralSpace k X).left.Opens :=
  (toralCover k P).left ⁻¹ᵁ toralRegular k P

/-- The actual restriction of the Weyl quotient to the regular locus. -/
abbrev toralRegularCover :
    (toralRegularSource k P).toScheme ⟶ (toralRegular k P).toScheme :=
  (toralCover k P).left ∣_ toralRegular k P

/-- The left Weyl action restricted to the regular open. -/
def toralRegularTranslate (w : P.weylGroup) :
    (toralRegularSource k P).toScheme ⟶ (toralRegularSource k P).toScheme :=
  (toralTranslate k P w).resLE _ _ (by
    unfold toralRegularSource
    rw [← Scheme.Hom.comp_preimage, toralTranslate_cover])

@[reassoc (attr := simp)] theorem toralRegularTranslate_ι (w : P.weylGroup) :
    toralRegularTranslate k P w ≫ (toralRegularSource k P).ι =
      (toralRegularSource k P).ι ≫ toralTranslate k P w :=
  Scheme.Hom.resLE_comp_ι _ _

@[simp] theorem toralRegularTranslate_one : toralRegularTranslate k P 1 = 𝟙 _ := by
  apply (cancel_mono (toralRegularSource k P).ι).mp
  simp

theorem toralRegularTranslate_mul (w v : P.weylGroup) :
    toralRegularTranslate k P (w * v) =
      toralRegularTranslate k P v ≫ toralRegularTranslate k P w := by
  apply (cancel_mono (toralRegularSource k P).ι).mp
  simp [toralTranslate_mul]

@[reassoc (attr := simp)] theorem toralRegularTranslate_cover (w : P.weylGroup) :
    toralRegularTranslate k P w ≫ toralRegularCover k P = toralRegularCover k P := by
  apply (cancel_mono (toralRegular k P).ι).mp
  simp only [toralRegularCover, Category.assoc, morphismRestrict_ι]
  rw [toralRegularTranslate_ι_assoc, toralTranslate_cover]

/-- The graph of a Weyl translation, ordered as `(w • x, x)`. -/
def toralRegularGraph (w : P.weylGroup) : (toralRegularSource k P).toScheme ⟶
    pullback (toralRegularCover k P) (toralRegularCover k P) :=
  pullback.lift (toralRegularTranslate k P w) (𝟙 _) (by simp)

end Langlands.Ngo
