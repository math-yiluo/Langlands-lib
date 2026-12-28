import Langlands.Endoscopy.Weighted.CoverProductEtale
import Langlands.Endoscopy.Weighted.CoverResidueIsogeny
import Langlands.GroupScheme.LocalGroupIso

/-! # Descending a power through a central isogeny -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme RationalLie
open private overDesc overDesc_fac from Langlands.GroupScheme.LocalGroupIso

namespace CentralProjection
variable {S : Scheme.{u}} {A G : GroupScheme S} {π : A ⟶ G} {n : ℕ}

/-- An inverse up to powers on both sides, in the category of schemes over the base.
The map need not be a group homomorphism. -/
structure PowerSection (π : A ⟶ G) (n : ℕ) where
  lift : G.X ⟶ A.X
  source : π.hom.hom ≫ lift = (𝟙 A.X) ^ n
  target : lift ≫ π.hom.hom = (𝟙 G.X) ^ n

theorem power_eq_of_image (hπ : IsCentralIsogeny π) (hk : IntegralIsogeny.Killed π n)
    {V : Over S} (a b : V ⟶ A.X) (he : a ≫ π.hom.hom = b ≫ π.hom.hom) :
    a ^ n = b ^ n := by
  have hc : (a * b⁻¹) ≫ π.hom.hom = 1 := by
    rw [MonObj.mul_comp, GrpObj.inv_comp, he, mul_inv_cancel]
  have hcomm : Commute (a * b⁻¹) b :=
    commute_of_mem_center (hπ.mem_center_of_comp_eq_one hc) _
  calc
    a ^ n = (a * b⁻¹ * b) ^ n := by rw [inv_mul_cancel_right]
    _ = b ^ n := by rw [hcomm.mul_pow, hk _ _ hc, one_mul]

/-- The power is independent of the choice of a local lift, so it descends
along the finite faithfully flat map. -/
theorem exists_powerSection (hπ : IsCentralIsogeny π) (hk : IntegralIsogeny.Killed π n) :
    Nonempty (PowerSection π n) := by
  have := hπ.isFinite
  have := hπ.flat
  have := hπ.surjective
  have h : ∀ {V : Over S} (a b : V ⟶ A.X), a ≫ π.hom.hom = b ≫ π.hom.hom →
      a ≫ (𝟙 A.X) ^ n = b ≫ (𝟙 A.X) ^ n := by
    intro V a b he
    rw [MonObj.comp_pow, MonObj.comp_pow, Category.comp_id, Category.comp_id]
    exact power_eq_of_image hπ hk a b he
  let d := overDesc π.hom.hom ((𝟙 A.X) ^ n) h
  have hd : π.hom.hom ≫ d = (𝟙 A.X) ^ n := overDesc_fac _ _ h
  refine ⟨⟨d, hd, ?_⟩⟩
  apply Over.OverMorphism.ext
  apply (cancel_epi π.hom.hom.left).mp
  change (π.hom.hom ≫ d ≫ π.hom.hom).left = (π.hom.hom ≫ (𝟙 G.X) ^ n).left
  rw [← Category.assoc, hd, MonObj.pow_comp, MonObj.comp_pow, Category.id_comp, Category.comp_id]

namespace PowerSection
variable (D : PowerSection π n)

theorem lift_image {V : Over S} (x : V ⟶ A.X) : (x ≫ π.hom.hom) ≫ D.lift = x ^ n := by
  rw [Category.assoc, D.source, MonObj.comp_pow, Category.comp_id]

theorem image_lift {V : Over S} (x : V ⟶ G.X) : (x ≫ D.lift) ≫ π.hom.hom = x ^ n := by
  rw [Category.assoc, D.target, MonObj.comp_pow, Category.comp_id]

theorem lift_pow (hπ : IsCentralIsogeny π) {V : Over S} (x : V ⟶ G.X) (m : ℕ) :
    (x ^ m) ≫ D.lift = (x ≫ D.lift) ^ m := by
  have := hπ.isFinite
  have := hπ.flat
  have := hπ.surjective
  have he : ((𝟙 G.X) ^ m) ≫ D.lift = D.lift ^ m := by
    apply Over.OverMorphism.ext
    apply (cancel_epi π.hom.hom.left).mp
    change (π.hom.hom ≫ ((𝟙 G.X) ^ m) ≫ D.lift).left = (π.hom.hom ≫ D.lift ^ m).left
    rw [← Category.assoc, MonObj.comp_pow, Category.comp_id, MonObj.comp_pow, D.source,
      ← Category.id_comp π.hom.hom, ← MonObj.pow_comp, D.lift_image, ← pow_mul, ← pow_mul,
      Nat.mul_comm]
  have ht := congrArg (fun y => x ≫ y) he
  simpa only [← Category.assoc, MonObj.comp_pow, Category.comp_id] using ht

variable {Z H : GroupScheme S} {z : Z ⟶ G} {i : H ⟶ G} {hz : IsCentral z}
  (B : PowerSection (prodHom z i (hz.commute_values _)) n)

def pair {V : Over S} (x : V ⟶ G.X) : (V ⟶ Z.X) × (V ⟶ H.X) :=
  productPointsEquiv Z H V (x ≫ B.lift)

theorem pair_product {V : Over S} (p : (V ⟶ Z.X) × (V ⟶ H.X)) :
    B.pair (hz := hz) (CoverProduct.multiply z i hz V p) = p ^ n := by
  obtain ⟨x,rfl⟩ := (productPointsEquiv Z H V).surjective p
  have he : CoverProduct.multiply z i hz V (productPointsEquiv Z H V x) =
      x ≫ (prodHom z i (hz.commute_values _)).hom.hom := by rw [comp_prodHom]; rfl
  unfold pair
  rw [he, B.lift_image, map_pow]

theorem product_pair {V : Over S} (x : V ⟶ G.X) :
    CoverProduct.multiply z i hz V (B.pair (hz := hz) x) = x ^ n := by
  have h := B.image_lift x
  rw [comp_prodHom] at h
  exact h

end PowerSection
end CentralProjection
end Langlands.Endoscopy.Weighted
