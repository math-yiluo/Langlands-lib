import Langlands.GroupScheme.Torus.HenselianSplitTorusConjugacy
import Langlands.GroupScheme.Torus.RelativeHenselianSplitting
import Langlands.GroupScheme.Torus.FieldPointMaximality
import Langlands.GroupScheme.Torus.MaximalSplitComparison
import Langlands.GroupScheme.RelativeParabolicNormalizerReduction
import Langlands.GroupScheme.IntegralModel.RelativeComponentConstruction
import Langlands.GroupScheme.IntegralModel.GenericPointGroup
import Langlands.GroupScheme.Rational.TorusNormalizer
import Langlands.GroupScheme.HomConjugacy

/-! # Conjugating two maximal tori of a reductive group over a strictly Henselian ring -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme AlgebraicGeometry.PointTopology

section Forget

variable {C D A : Type u} [CommRing C] [CommRing D] [Algebra C D] [CommRing A] [Algebra C A]
  [Algebra D A] [IsScalarTower C D A] (H : GroupScheme (Spec (CommRingCat.of C)))

/-- The points of the base change of `H` along `C → D` with values in a `D`-algebra `A` are the
points of `H` with values in `A`, multiplicatively. -/
def forgetBaseChangeMulEquiv :
    Lie.AffinePoints ((GroupScheme.baseChange (Spec.algebraMap C D)).obj H) A ≃*
      Lie.AffinePoints H A where
  toFun := IntegralModel.forgetBaseChange H
  invFun := ringPointBaseChangeEquiv C D A H.X
  left_inv p := (ringPointBaseChangeEquiv C D A H.X).apply_symm_apply p
  right_inv p := (ringPointBaseChangeEquiv C D A H.X).symm_apply_apply p
  map_mul' := IntegralModel.forgetBaseChange_mul H

/-- Forgetting the base change is natural for homomorphisms of group schemes. -/
theorem forgetBaseChangeMulEquiv_comp {H' : GroupScheme (Spec (CommRingCat.of C))} (f : H' ⟶ H)
    (p : Lie.AffinePoints ((GroupScheme.baseChange (Spec.algebraMap C D)).obj H') A) :
    forgetBaseChangeMulEquiv H
        (p ≫ ((GroupScheme.baseChange (Spec.algebraMap C D)).map f).hom.hom) =
      forgetBaseChangeMulEquiv H' p ≫ f.hom.hom := by
  change (ringPointBaseChangeEquiv C D A H.X).symm _ = _
  rw [Equiv.symm_apply_eq, ringPointBaseChangeEquiv_natural]
  change _ = (ringPointBaseChangeEquiv C D A H'.X)
    ((ringPointBaseChangeEquiv C D A H'.X).symm p) ≫ _
  rw [Equiv.apply_symm_apply]
  rfl

/-- Forgetting the base change is compatible with extending the coefficients from `D` to `A`. -/
theorem forgetBaseChangeMulEquiv_affineMap
    (g : Lie.AffinePoints ((GroupScheme.baseChange (Spec.algebraMap C D)).obj H) D) :
    forgetBaseChangeMulEquiv H
        (Lie.affineMap ((GroupScheme.baseChange (Spec.algebraMap C D)).obj H)
          (Algebra.ofId D A) g) =
      Lie.affineMap H (IsScalarTower.toAlgHom C D A) (forgetBaseChangeMulEquiv H g) := by
  change (ringPointBaseChangeEquiv C D A H.X).symm _ = _
  rw [Equiv.symm_apply_eq]
  have h := ringPointBaseChangeEquiv_changeRing C D D A H.X (Algebra.ofId D A)
    ((ringPointBaseChangeEquiv C D D H.X).symm g)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- A point of the base change lies in the image of a homomorphism `i` exactly when the point of
`H` it represents lies in the image of `i`. -/
theorem exists_forgetBaseChangeMulEquiv_eq_comp_iff {H' : GroupScheme (Spec (CommRingCat.of C))}
    (i : H' ⟶ H) (x : Lie.AffinePoints ((GroupScheme.baseChange (Spec.algebraMap C D)).obj H) A) :
    (∃ y : Lie.AffinePoints H' A, forgetBaseChangeMulEquiv H x = y ≫ i.hom.hom) ↔
      ∃ y : Lie.AffinePoints ((GroupScheme.baseChange (Spec.algebraMap C D)).obj H') A,
        x = y ≫ ((GroupScheme.baseChange (Spec.algebraMap C D)).map i).hom.hom := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(forgetBaseChangeMulEquiv H').symm y, (forgetBaseChangeMulEquiv H).injective ?_⟩
    rw [hy, forgetBaseChangeMulEquiv_comp, MulEquiv.apply_symm_apply]
  · rintro ⟨y, rfl⟩
    exact ⟨forgetBaseChangeMulEquiv H' y, forgetBaseChangeMulEquiv_comp H i y⟩

/-- A conjugator of two subgroups found after base change along `C → D` gives a conjugator of
the original subgroups, by forgetting the base change. -/
theorem forgetBaseChangeMulEquiv_conj_iff {H₁ H₂ : GroupScheme (Spec (CommRingCat.of C))}
    (i₁ : H₁ ⟶ H) (i₂ : H₂ ⟶ H)
    (g : Lie.AffinePoints ((GroupScheme.baseChange (Spec.algebraMap C D)).obj H) D)
    (hg : ∀ x : Lie.AffinePoints ((GroupScheme.baseChange (Spec.algebraMap C D)).obj H) A,
      (∃ y : Lie.AffinePoints ((GroupScheme.baseChange (Spec.algebraMap C D)).obj H₁) A,
          x = y ≫ ((GroupScheme.baseChange (Spec.algebraMap C D)).map i₁).hom.hom) ↔
        ∃ y : Lie.AffinePoints ((GroupScheme.baseChange (Spec.algebraMap C D)).obj H₂) A,
          Lie.affineMap _ (Algebra.ofId D A) g * x * (Lie.affineMap _ (Algebra.ofId D A) g)⁻¹ =
            y ≫ ((GroupScheme.baseChange (Spec.algebraMap C D)).map i₂).hom.hom)
    (x : Lie.AffinePoints H A) :
    (∃ y : Lie.AffinePoints H₁ A, x = y ≫ i₁.hom.hom) ↔
      ∃ y : Lie.AffinePoints H₂ A,
        Lie.affineMap H (IsScalarTower.toAlgHom C D A) (forgetBaseChangeMulEquiv H g) * x *
          (Lie.affineMap H (IsScalarTower.toAlgHom C D A) (forgetBaseChangeMulEquiv H g))⁻¹ =
            y ≫ i₂.hom.hom := by
  obtain ⟨x', rfl⟩ := (forgetBaseChangeMulEquiv (C := C) (D := D) (A := A) H).surjective x
  rw [← forgetBaseChangeMulEquiv_affineMap, ← map_inv, ← map_mul, ← map_mul,
    exists_forgetBaseChangeMulEquiv_eq_comp_iff, exists_forgetBaseChangeMulEquiv_eq_comp_iff]
  exact hg x'

end Forget

variable {R : Type u} [CommRing R]

/-- Extending the coefficients of the constant point of a section from `R` to `A` gives the
constant point over `Spec A`. -/
theorem affineMap_constantPoint {A : Type u} [CommRing A] [Algebra R A]
    {G : GroupScheme (Spec (CommRingCat.of R))}
    (s : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ G.X) :
    Lie.affineMap G (Algebra.ofId R A) (G.constantPoint s _ : Lie.AffinePoints G R) =
      (G.constantPoint s _ : Lie.AffinePoints G A) := by
  rw [Lie.affineMap_apply]
  conv_lhs => rw [GroupScheme.constantPoint]
  rw [← Category.assoc]
  exact comp_eq_constantPoint _ s

/-- If conjugation by a section `s` carries `i₁` to `φ ≫ i₂`, then conjugation by the
corresponding point carries `y ≫ i₁` to `(y ≫ φ) ≫ i₂` for every point `y`. -/
theorem affineMap_constantPoint_conj {A : Type u} [CommRing A] [Algebra R A]
    {G H₁ H₂ : GroupScheme (Spec (CommRingCat.of R))} {i₁ : H₁ ⟶ G} {i₂ : H₂ ⟶ G}
    {φ : H₁ ⟶ H₂} (s : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ G.X)
    (h : i₁ ≫ (G.innerIso s).hom = φ ≫ i₂) (y : Lie.AffinePoints H₁ A) :
    Lie.affineMap G (Algebra.ofId R A) (G.constantPoint s _ : Lie.AffinePoints G R) *
        (y ≫ i₁.hom.hom) *
        (Lie.affineMap G (Algebra.ofId R A) (G.constantPoint s _ : Lie.AffinePoints G R))⁻¹ =
      (y ≫ φ.hom.hom) ≫ i₂.hom.hom := by
  rw [affineMap_constantPoint, ← comp_innerIso_hom]
  simp only [Category.assoc, ← Grp.comp_hom_hom, h]

/-- **Conjugacy of maximal tori over a strictly Henselian ring.** Two closed fibrewise maximal
relative tori of a reductive group over a Henselian local ring with separably closed residue
field are conjugate by a point `g` with values in the ring: for every algebra `A`, conjugation
by `g` carries the `A`-points of the first torus onto those of the second. -/
theorem exists_affinePoint_conj_torus_iff [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)]
    {G : GroupScheme (Spec (CommRingCat.of R))} (hG : IsReductive G)
    {T₁ T₂ : CommGroupScheme (Spec (CommRingCat.of R))} (i₁ : T₁.toGrp ⟶ G)
    (i₂ : T₂.toGrp ⟶ G) (hT₁ : RelativeTorus.IsTorus T₁.toGrp) (hm₁ : IsFibrewiseMaximalTorus i₁)
    (hT₂ : RelativeTorus.IsTorus T₂.toGrp) (hm₂ : IsFibrewiseMaximalTorus i₂) :
    ∃ g : Lie.AffinePoints G R, ∀ (A : Type u) [CommRing A] [Algebra R A]
      (x : Lie.AffinePoints G A),
      (∃ y : Lie.AffinePoints T₁.toGrp A, x = y ≫ i₁.hom.hom) ↔
        ∃ y : Lie.AffinePoints T₂.toGrp A,
          Lie.affineMap G (Algebra.ofId R A) g * x * (Lie.affineMap G (Algebra.ofId R A) g)⁻¹ =
            y ≫ i₂.hom.hom := by
  let k := IsLocalRing.ResidueField R
  have hk : Function.Surjective (algebraMap R k) := IsLocalRing.residue_surjective
  have : Smooth G.X.hom := hG.smooth
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : GeometricallyConnected G.X.hom := hG.geometricallyConnected
  have : ConnectedSpace ((baseChange (Spec.algebraMap R k)).obj G).X.left :=
    connectedSpace_baseChange_of_geometricallyConnected G (Spec.algebraMap R k)
  have hs₁ : IsSplitTorus T₁.toGrp := hT₁.isSplitTorus_of_henselian hk
  have hs₂ : IsSplitTorus T₂.toGrp := hT₂.isSplitTorus_of_henselian hk
  obtain ⟨⟨s, τ, hs⟩⟩ := exists_splitTorusConjugator_of_residue (k := k) i₁ i₂ hG.smooth hk
    hs₁ hs₂ ((hm₁.fieldPoint (Spec.algebraMap R k)).isMaximalSplitTorus (hs₁.baseChange _))
    ((hm₂.fieldPoint (Spec.algebraMap R k)).isMaximalSplitTorus (hs₂.baseChange _))
  have hc : i₁ ≫ (G.innerIso s).hom = CommGroupScheme.groupHom τ.hom ≫ i₂ :=
    SplitTorusConjugator.comm i₁ i₂ ⟨s, τ, hs⟩
  have hc' : i₂ ≫ (G.innerIso s⁻¹).hom = CommGroupScheme.groupHom τ.inv ≫ i₁ := by
    rw [innerIso_inv_hom, Iso.comp_inv_eq, Category.assoc, hc, ← Category.assoc]
    change i₂ = CommGroupScheme.groupHom (τ.inv ≫ τ.hom) ≫ i₂
    rw [Iso.inv_hom_id]
    exact (Category.id_comp _).symm
  refine ⟨(G.constantPoint s _ : Lie.AffinePoints G R), fun A _ _ x => ?_⟩
  have hinv : Lie.affineMap G (Algebra.ofId R A) (G.constantPoint s⁻¹ _ : Lie.AffinePoints G R) =
      (Lie.affineMap G (Algebra.ofId R A) (G.constantPoint s _ : Lie.AffinePoints G R))⁻¹ := by
    rw [← map_inv]
    congr 1
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y ≫ (CommGroupScheme.groupHom τ.hom).hom.hom, affineMap_constantPoint_conj s hc y⟩
  · rintro ⟨y, hy⟩
    refine ⟨y ≫ (CommGroupScheme.groupHom τ.inv).hom.hom, ?_⟩
    rw [← affineMap_constantPoint_conj s⁻¹ hc' y, ← hy, hinv]
    group

end Langlands.Endoscopy.Weighted
