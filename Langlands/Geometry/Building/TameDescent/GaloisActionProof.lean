import Langlands.Geometry.Building.TameDescent.GaloisAction
import Langlands.Geometry.Building.TameDescent.EquivariantRigidityProof
import Langlands.GroupScheme.IntegralModel.InnerSemilinearCoherence
import Mathlib.Analysis.AbsoluteValue.Equivalence

/-! # The Galois action on the reduced building of a base change -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

/-- Every base-field automorphism preserves the given extended valuative relation. -/
private theorem galois_isValuativeRingEquiv
    (F l : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
    [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l]
    (hval : IsValuationExtension F l) (σ : l ≃ₐ[F] l) :
    IsValuativeRingEquiv σ.toRingEquiv := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_complete F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField l
  let := LocalGalois.localNormedField_ultrametric l
  have hbase : ((NormedField.toAbsoluteValue l).under F).IsEquiv
      (NormedField.toAbsoluteValue F) := by
    intro x y
    change ‖algebraMap F l x‖ ≤ ‖algebraMap F l y‖ ↔ ‖x‖ ≤ ‖y‖
    rw [LocalGalois.localNormedField_le, LocalGalois.localNormedField_le,
      ← (ValuativeRel.valuation l).vle_iff_le, ← (ValuativeRel.valuation F).vle_iff_le]
    exact hval x y
  obtain ⟨c, hc, hscale⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp hbase
  let abs : AbsoluteValue l ℝ :=
    { toFun := fun x => ‖x‖ ^ c
      map_mul' := fun x y => by rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      nonneg' := fun x => Real.rpow_nonneg (norm_nonneg x) _
      eq_zero' := fun x => by rw [Real.rpow_eq_zero (norm_nonneg x) hc.ne', norm_eq_zero]
      add_le' := fun x y => by
        calc
          ‖x + y‖ ^ c ≤ (max ‖x‖ ‖y‖) ^ c :=
            Real.rpow_le_rpow (norm_nonneg _) (IsUltrametricDist.norm_add_le_max x y) hc.le
          _ = max (‖x‖ ^ c) (‖y‖ ^ c) := Real.rpow_max (norm_nonneg _) (norm_nonneg _) hc.le
          _ ≤ ‖x‖ ^ c + ‖y‖ ^ c := max_le
            (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
            (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)) }
  have hext (x : F) : abs (algebraMap F l x) = ‖x‖ := congrFun hscale x
  have habs (x : l) : abs x = spectralNorm F l x :=
    spectralNorm_unique_field_norm_ext hext x
  have habs_le (a b : l) : abs a ≤ abs b ↔ a ≤ᵥ b := by
    change ‖a‖ ^ c ≤ ‖b‖ ^ c ↔ a ≤ᵥ b
    rw [Real.rpow_le_rpow_iff (norm_nonneg a) (norm_nonneg b) hc,
      LocalGalois.localNormedField_le, (ValuativeRel.valuation l).vle_iff_le]
  intro a b
  change σ a ≤ᵥ σ b ↔ a ≤ᵥ b
  rw [← habs_le (σ a) (σ b), ← habs_le a b]
  simp only [habs, ← spectralNorm_eq_of_equiv σ a, ← spectralNorm_eq_of_equiv σ b]

/-- Reindex a group isomorphism and its section formula along an equality of base maps. -/
private theorem exists_coveringIso_of_baseMap_eq
    {l : Type u} [Field l] (σ : l ≃+* l) (H : GroupScheme (Spec (CommRingCat.of l)))
    (c : rationalPoints H → rationalPoints H) {a : Spec (CommRingCat.of l) ⟶
      Spec (CommRingCat.of l)} (ha : a = specMapOfRingEquiv σ)
    (f : (GroupScheme.baseChange a).obj H ≅ H)
    (hf : ∀ g, baseChangeBasePoint a H g ≫ f.hom.hom.hom = c g) :
    ∃ fG : (GroupScheme.baseChange (specMapOfRingEquiv σ)).obj H ≅ H,
      ∀ g, coveringPointsMap σ fG.hom g = c g := by
  subst a
  refine ⟨f, ?_⟩
  intro g
  rw [coveringPointsMap_apply, baseChangeSectionHom_eq_baseChangeBasePoint,
    rationalPoints.map_apply]
  exact hf g

/-- The canonical Galois descent comparison induces the coefficient action. -/
private theorem exists_galoisCover
    (F l : Type u) [Field F] [Field l] [Algebra F l]
    (G : GroupScheme (Spec (CommRingCat.of F))) (σ : l ≃ₐ[F] l) :
    ∃ fG : (GroupScheme.baseChange (specMapOfRingEquiv σ.toRingEquiv)).obj
        (baseChanged F l G) ≅ baseChanged F l G,
      ∀ g, coveringPointsMap σ.toRingEquiv fG.hom g = rationalConjugate F l G σ g :=
  exists_coveringIso_of_baseMap_eq σ.toRingEquiv (baseChanged F l G)
    (rationalConjugate F l G σ) (a := galoisBaseMap F l σ) rfl
    (galoisDescentIso F l G σ) (IntegralModel.galoisDescentIso_baseChangeBasePoint F l G σ)

/-- Axiom 4.1.17 supplies an isomorphism of buildings semilinear for `σ`. -/
private theorem exists_galoisBuildingIso
    (𝔅 : KPBuildingAssignment.{u}) (hValid : 𝔅.IsValid)
    (F l : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
    [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l]
    (hval : IsValuationExtension F l) (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] (hG : IsConnectedReductive G) (σ : l ≃ₐ[F] l) :
    ∃ e : Equiv.Perm (𝔅.baseChangeBuilding F l G hG),
      ValuationBuildingData.IsEquivariantBuildingIso (𝔅.baseChangeBuildingData F l G hG)
        (𝔅.baseChangeBuildingData F l G hG) (rationalConjugate F l G σ).toMonoidHom e := by
  let hGl := isConnectedReductive_baseChanged F l G hG
  have hAvailable : 𝔅.IsAvailableFor l (baseChanged F l G) hGl := hValid.isAvailableFor
  obtain ⟨fG, hfG⟩ := exists_galoisCover F l G σ
  obtain ⟨e, he⟩ := hAvailable.isomorphismCompatibility
    l σ.toRingEquiv (galois_isValuativeRingEquiv F l hval σ)
    (baseChanged F l G) hGl fG
  refine ⟨e, he.1, ?_⟩
  intro g y
  change e (g • y) = rationalConjugate F l G σ g • e y
  rw [he.2 g y, hfG g]

/-- The valuation-preserving Galois automorphisms act on the reduced building of `G_l`. -/
theorem galoisBuildingAction : GaloisBuildingActionStatement.{u} := by
  intro 𝔅 hValid F _ _ _ _ l _ _ _ _ _ _ _ hval G _ hG
  let hGl := isConnectedReductive_baseChanged F l G hG
  let B := 𝔅.baseChangeBuildingData F l G hG
  let Good (σ : l ≃ₐ[F] l) (e : Equiv.Perm B.ReducedBuilding) : Prop :=
    ValuationBuildingData.IsEquivariantBuildingIso B B (rationalConjugate F l G σ).toMonoidHom e
  have hexists (σ : l ≃ₐ[F] l) : ∃ e, Good σ e :=
    exists_galoisBuildingIso 𝔅 hValid F l hval G hG σ
  choose Φ hΦ using hexists
  have compose {σ τ : l ≃ₐ[F] l} {e f : Equiv.Perm B.ReducedBuilding}
      (he : Good σ e) (hf : Good τ f) : Good (σ * τ) (e * f) := by
    refine ⟨hf.1.trans he.1, ?_⟩
    intro g y
    change e (f (g • y)) = rationalConjugate F l G (σ * τ) g • e (f y)
    simp only [hf.2, he.2, rationalConjugate_mul, MulEquiv.coe_toMonoidHom]
  have identity {e : Equiv.Perm B.ReducedBuilding} (he : Good 1 e) : e = 1 := by
    apply equivariantBuildingAutomorphism.{u} 𝔅 hValid l (baseChanged F l G) hGl e
    refine ⟨he.1, ?_⟩
    intro g y
    simpa only [MulEquiv.coe_toMonoidHom, rationalConjugate_one, MonoidHom.id_apply] using
      he.2 g y
  have unique (σ : l ≃ₐ[F] l) {e : Equiv.Perm B.ReducedBuilding} (he : Good σ e) :
      Φ σ = e := by
    have cancel {f : Equiv.Perm B.ReducedBuilding} (hf : Good σ f) : f * Φ σ⁻¹ = 1 := by
      apply identity
      simpa only [mul_inv_cancel] using compose hf (hΦ σ⁻¹)
    exact mul_right_cancel ((cancel (hΦ σ)).trans (cancel he).symm)
  let ρ : (l ≃ₐ[F] l) →* Equiv.Perm B.ReducedBuilding :=
    { toFun := Φ
      map_one' := identity (hΦ 1)
      map_mul' := fun σ τ => unique (σ * τ) (compose (hΦ σ) (hΦ τ)) }
  exact ⟨ρ, hΦ⟩

end Langlands.Geometry.Building
