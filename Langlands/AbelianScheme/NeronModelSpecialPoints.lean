import Langlands.AbelianScheme.NeronModelPoints
import Langlands.AlgebraicGeometry.StrictHenselianEtaleSections
import Langlands.GroupScheme.SmoothTorsionEtale
import Langlands.AbelianScheme.Tate.PointHomPrimeAdic

/-! # Torsion points of a Néron model over a strictly Henselian trait and its special fibre -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianScheme.NeronModel

open GroupScheme Langlands.AlgebraicGeometry

variable {W L : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
  [Field L] [Algebra W L] [IsFractionRing W L]
  {A : AbelianScheme (Spec (CommRingCat.of L))} (N : NeronModel W L A)

/-- A natural number invertible in a ring is invertible in the global sections of its
spectrum. -/
lemma isUnit_natCast_globalSections {R : Type u} [CommRing R] {n : ℕ} (h : IsUnit (n : R)) :
    IsUnit (n : Γ(Spec (CommRingCat.of R), ⊤)) := by
  simpa using h.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

/-- The geometric special point, as a morphism to the terminal object over `Spec W`. -/
def specialBase (W : Type u) [CommRing W] [IsLocalRing W] :
    (Over.map (geometricSpecialPoint W)).obj
        (Over.mk (𝟙 (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W)))))) ⟶
      Over.mk (𝟙 (Spec (CommRingCat.of W))) :=
  Over.homMk (geometricSpecialPoint W) (by simp)

@[simp]
lemma specialBase_left (W : Type u) [CommRing W] [IsLocalRing W] :
    (specialBase W).left = geometricSpecialPoint W := rfl

/-- Reduction of integral points of the Néron model to points of its geometric special
fibre. -/
def specialPointsHom :
    (Over.mk (𝟙 (Spec (CommRingCat.of W))) ⟶ N.group.X) →*
      (Over.mk (𝟙 (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W))))) ⟶
        N.geometricSpecialFibre.toGrp.X) :=
  (baseChangePointsEquiv (geometricSpecialPoint W) N.group.toGrp
      (Over.mk (𝟙 _))).symm.toMonoidHom.comp
    (precompPoints (specialBase W) N.group.toGrp)

lemma specialPointsHom_apply (x : Over.mk (𝟙 (Spec (CommRingCat.of W))) ⟶ N.group.X) :
    N.specialPointsHom x = (baseChangePointsEquiv (geometricSpecialPoint W) N.group.toGrp
      (Over.mk (𝟙 _))).symm (specialBase W ≫ x) := rfl

/-- Over a discrete valuation ring, reduction is injective on `m`-torsion points
when `m` is invertible: the torsion is étale and sections of an étale scheme are determined by
their value at the geometric special point. -/
theorem specialPointsHom_eq_one_of_torsion {m : ℕ} (hm : IsUnit (m : W))
    (x : Over.mk (𝟙 (Spec (CommRingCat.of W))) ⟶ N.group.X) (hx : x ^ m = 1)
    (h1 : N.specialPointsHom x = 1) : x = 1 := by
  have : Smooth N.group.toGrp.X.hom := N.property.smooth
  have : Etale (torsion N.group.toGrp (m : ℤ)).X.hom :=
    torsion_etale_of_smooth N.group.toGrp m (isUnit_natCast_globalSections hm)
  have hx' : specialBase W ≫ x = specialBase W ≫ 1 := by
    rw [MonObj.comp_one]
    have := congrArg (baseChangePointsEquiv (geometricSpecialPoint W) N.group.toGrp
      (Over.mk (𝟙 _))) h1
    rw [specialPointsHom_apply, MulEquiv.apply_symm_apply, map_one] at this
    exact this
  obtain ⟨σ₁, hσ₁⟩ := (exists_torsion_lift_iff_pow N.group.toGrp m x).mpr hx
  obtain ⟨σ₂, hσ₂⟩ := (exists_torsion_lift_iff_pow N.group.toGrp m 1).mpr (one_pow m)
  have hs : specialBase W ≫ σ₁ = specialBase W ≫ σ₂ := by
    apply (cancel_mono (torsionι N.group.toGrp (m : ℤ)).hom.hom).mp
    rw [Category.assoc, Category.assoc, hσ₁, hσ₂, hx']
  have hσ : σ₁ = σ₂ := by
    apply Over.OverMorphism.ext
    apply eq_of_geometricSpecialPoint_comp_eq (torsion N.group.toGrp (m : ℤ)).X.hom
    · simp
    · simp
    · simpa using congrArg CommaMorphism.left hs
  rw [← hσ₁, ← hσ₂, hσ]

variable [HenselianLocalRing W] [IsSepClosed (ResidueField W)]

/-- Over a strictly Henselian discrete valuation ring, every `m`-torsion point of the geometric
special fibre lifts to an `m`-torsion integral point when `m` is invertible. -/
theorem exists_specialPointsHom_eq_of_torsion {m : ℕ} (hm : IsUnit (m : W))
    (y : Over.mk (𝟙 (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W))))) ⟶
      N.geometricSpecialFibre.toGrp.X) (hy : y ^ m = 1) :
    ∃ x : Over.mk (𝟙 (Spec (CommRingCat.of W))) ⟶ N.group.X,
      x ^ m = 1 ∧ N.specialPointsHom x = y := by
  have : Smooth N.group.toGrp.X.hom := N.property.smooth
  have : Etale (torsion N.group.toGrp (m : ℤ)).X.hom :=
    torsion_etale_of_smooth N.group.toGrp m (isUnit_natCast_globalSections hm)
  let e := baseChangePointsEquiv (geometricSpecialPoint W) N.group.toGrp (Over.mk (𝟙 _))
  have hy' : e y ^ m = 1 := by rw [← map_pow, hy, map_one]
  obtain ⟨τ, hτ⟩ := (exists_torsion_lift_iff_pow N.group.toGrp m (e y)).mpr hy'
  have hτw : τ.left ≫ (torsion N.group.toGrp (m : ℤ)).X.hom = geometricSpecialPoint W := by
    simp
  obtain ⟨σ, hσ, hστ⟩ := exists_section_of_geometricSpecialPoint
    (torsion N.group.toGrp (m : ℤ)).X.hom τ.left hτw
  let σ' : Over.mk (𝟙 (Spec (CommRingCat.of W))) ⟶ (torsion N.group.toGrp (m : ℤ)).X :=
    Over.homMk σ (by simpa using hσ)
  refine ⟨σ' ≫ (torsionι N.group.toGrp (m : ℤ)).hom.hom,
    (exists_torsion_lift_iff_pow N.group.toGrp m _).mp ⟨σ', rfl⟩, ?_⟩
  have hb : specialBase W ≫ σ' = τ := by
    apply Over.OverMorphism.ext
    simp [σ', hστ]
  rw [specialPointsHom_apply, ← Category.assoc, hb, hτ]
  exact e.symm_apply_apply y

/-- Over a strictly Henselian discrete valuation ring in which `ℓ` is invertible, reduction to
the geometric special fibre is bijective on every `ℓ`-power torsion level. -/
theorem specialPointsHom_level_bijective {ℓ : ℕ} (hℓ : IsUnit (ℓ : W)) (n : ℕ) :
    Function.Bijective (GroupScheme.Tate.pointLevelMap N.specialPointsHom (ℓ ^ n)) := by
  have hm : IsUnit ((ℓ ^ n : ℕ) : W) := by
    rw [Nat.cast_pow]
    exact hℓ.pow n
  exact GroupScheme.Tate.pointLevelMap_bijective
    (fun x hx h1 => N.specialPointsHom_eq_one_of_torsion hm x hx h1)
    (fun y hy => N.exists_specialPointsHom_eq_of_torsion hm y hy)

end Langlands.AbelianScheme.NeronModel
