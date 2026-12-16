import Langlands.GroupScheme.AffinePoints
import Mathlib.RingTheory.LaurentSeries
import Mathlib.GroupTheory.Coset.Basic

/-! # Positive loops, loops and their coset presheaf on affine tests -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.Loop

variable {k : CommRingCat.{u}} {A B : CommAlgCat.{u} k}

/-- The map on discs induced by a map of coefficient algebras. -/
def discMap (f : A ⟶ B) : PowerSeries A →ₐ[PowerSeries k] PowerSeries B where
  __ := PowerSeries.map f.hom.toRingHom
  commutes' x := by
    change PowerSeries.map f.hom.toRingHom (PowerSeries.map (algebraMap k A) x) =
      PowerSeries.map (algebraMap k B) x
    ext n
    simp only [PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.commutes]

/-- Coefficient extension on Laurent series, including nonreduced coefficient rings. -/
def laurentMap (f : A ⟶ B) : LaurentSeries A →+* LaurentSeries B where
  toFun x := x.map f.hom.toRingHom
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' _ _ := HahnSeries.map_mul (f.hom.toRingHom : A →ₙ+* B)
  map_zero' := by ext; simp
  map_add' _ _ := HahnSeries.map_add (f.hom.toRingHom : A →+ B)

@[simp] theorem laurentMap_coeff (f : A ⟶ B) (x : LaurentSeries A) (n : ℤ) :
    (laurentMap f x).coeff n = f.hom (x.coeff n) := rfl

@[simp] theorem laurentMap_coe (f : A ⟶ B) (x : PowerSeries A) :
    laurentMap f x = (discMap f x : LaurentSeries B) := by
  ext n
  rw [laurentMap_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split
  · exact map_zero _
  · rfl

/-- The map on punctured discs as a map of algebras over the original disc. -/
def puncturedMap (f : A ⟶ B) : LaurentSeries A →ₐ[PowerSeries k] LaurentSeries B where
  __ := laurentMap f
  commutes' x := by
    change laurentMap f (algebraMap (PowerSeries k) (PowerSeries A) x) =
      ((algebraMap (PowerSeries k) (PowerSeries B) x) : LaurentSeries B)
    rw [laurentMap_coe, AlgHom.commutes]

variable (k) in
/-- Completed disc coefficients, with a chosen parameter. -/
def disc : CommAlgCat.{u} k ⥤ CommAlgCat.{u} (CommRingCat.of (PowerSeries k)) where
  obj A := CommAlgCat.of _ (PowerSeries A)
  map f := CommAlgCat.ofHom (discMap f)
  map_id A := by ext x n; rfl
  map_comp f g := by ext x n; rfl

variable (k) in
/-- Punctured disc coefficients, obtained by inverting the parameter. -/
def punctured : CommAlgCat.{u} k ⥤ CommAlgCat.{u} (CommRingCat.of (PowerSeries k)) where
  obj A := CommAlgCat.of _ (LaurentSeries A)
  map f := CommAlgCat.ofHom (puncturedMap f)
  map_id A := by ext x n; rfl
  map_comp f g := by ext x n; rfl

variable (k) in
/-- Restriction to the punctured disc on coordinate rings. -/
def restrict : disc k ⟶ punctured k where
  app A := CommAlgCat.ofHom
    ({ __ := algebraMap (PowerSeries A) (LaurentSeries A)
       commutes' := fun _ => rfl } : PowerSeries A →ₐ[PowerSeries k] LaurentSeries A)
  naturality A B f := by
    ext x
    exact (laurentMap_coe f x).symm

variable (G : GroupScheme (Spec (CommRingCat.of (PowerSeries k))))

/-- The positive loop group `A ↦ G(A[[t]])`. -/
abbrev positive : CommAlgCat.{u} k ⥤ GrpCat.{u} := disc k ⋙ G.affinePointFunctor

/-- The loop group `A ↦ G(A((t)))`. -/
abbrev loop : CommAlgCat.{u} k ⥤ GrpCat.{u} := punctured k ⋙ G.affinePointFunctor

/-- Restrict a point of the group to the punctured disc. -/
def inclusion : positive G ⟶ loop G := Functor.whiskerRight (restrict k) G.affinePointFunctor

/-- The image of the positive loops inside the loops. -/
def integral (A : CommAlgCat.{u} k) : Subgroup ((loop G).obj A) :=
  ((inclusion G).app A).hom.range

/-- Naive loop cosets, with integral changes of frame on the right. -/
abbrev Cosets (A : CommAlgCat.{u} k) := (loop G).obj A ⧸ integral G A

/-- Change of coefficients on cosets. -/
def mapCosets (f : A ⟶ B) : Cosets G A → Cosets G B :=
  Quotient.map' ((loop G).map f) (by
    intro x y h
    rw [QuotientGroup.leftRel_apply] at h ⊢
    obtain ⟨z, hz⟩ := h
    rw [← map_inv, ← map_mul, ← hz]
    exact ⟨(positive G).map f z, ConcreteCategory.congr_hom ((inclusion G).naturality f) z⟩)

/-- The quotient presheaf, before sheafification. -/
def cosets : CommAlgCat.{u} k ⥤ Type u where
  obj A := Cosets G A
  map f := TypeCat.ofHom (mapCosets G f)
  map_id A := by
    ext x
    induction x using QuotientGroup.induction_on with
    | _ g =>
      change QuotientGroup.mk ((loop G).map (𝟙 A) g) = QuotientGroup.mk g
      rw [(loop G).map_id]; rfl
  map_comp {A B C} f g := by
    ext x
    induction x using QuotientGroup.induction_on with
    | _ h =>
      change QuotientGroup.mk ((loop G).map (f ≫ g) h) =
        QuotientGroup.mk ((loop G).map g ((loop G).map f h))
      rw [(loop G).map_comp]; rfl

/-- Send a loop to its class, naturally in the test algebra. -/
def project : loop G ⋙ forget GrpCat ⟶ cosets G where
  app _ := TypeCat.ofHom QuotientGroup.mk
  naturality _ _ _ := rfl

end Langlands.GroupScheme.Loop
