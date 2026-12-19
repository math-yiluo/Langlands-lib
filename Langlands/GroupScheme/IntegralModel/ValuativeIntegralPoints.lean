import Langlands.GroupScheme.IntegralModel
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-! # Integral points along model homomorphisms with the valuative existence property -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

section BasePoints

variable {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)

/-- A section restricted to `T` is a given point of the base change exactly when the
restricted section and the point have the same underlying morphism to `G`. -/
theorem baseChangeSectionHom_eq_point_iff (x : Over.mk (𝟙 S) ⟶ G.X)
    (z : Over.mk (𝟙 T) ⟶ ((baseChange b).obj G).X) :
    baseChangeSectionHom b G x = z ↔ b ≫ x.left = (baseChangeBasePointsEquiv b G z).left := by
  constructor
  · rintro rfl
    rw [baseChangeBasePointsEquiv_left, baseChangeSectionHom_fst]
  · intro h
    apply (baseChangeBasePointsEquiv b G).injective
    apply Over.OverMorphism.ext
    rw [← h]
    change (baseChangeBasePointsEquiv b G
      ((baseChangeBasePointsEquiv b G).symm _)).left = _
    rw [MulEquiv.apply_symm_apply]
    rfl

end BasePoints

namespace IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]
  {G H : GroupScheme (Spec (CommRingCat.of K))}
  {M : IntegralModel R K G} {N : IntegralModel R K H} {f : G ⟶ H}

/-- The integral-point map is the base change of sections followed by the chosen generic
identification. -/
theorem integralPointMap_eq (M : IntegralModel R K G) (x : M.integralSections) :
    M.integralPointMap x =
      baseChangeSectionHom (Spec.algebraMap R K) M.group x ≫ M.genericIso.hom.hom.hom :=
  rfl

/-- **Integral points through the valuative criterion.** Let `φ` be a homomorphism of integral
models over a valuation ring `R`, extending `f : G ⟶ H`, whose underlying morphism of schemes
has the existence part of the valuative criterion (for instance, is universally closed). A
rational point of `G` whose image in `H` is integral is itself integral. -/
theorem Hom.mem_integralPoints_of_existence [ValuationRing R] (φ : M.Hom N f)
    (hφ : ValuativeCriterion.Existence φ.hom.hom.hom.left) {g : rationalPoints G}
    (hg : rationalPoints.map f g ∈ N.integralPoints) : g ∈ M.integralPoints := by
  obtain ⟨y, hy⟩ := hg
  -- the point of the model over the generic point attached to `g`
  let x₀ : Over.mk (Spec.algebraMap R K) ⟶ M.group.X :=
    baseChangeBasePointsEquiv (Spec.algebraMap R K) M.group (g ≫ M.genericIso.inv.hom.hom)
  have h2 : M.genericIso.inv ≫ (baseChange (Spec.algebraMap R K)).map φ.hom =
      f ≫ N.genericIso.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← φ.generic_comm, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hy' : baseChangeSectionHom (Spec.algebraMap R K) N.group y =
      (g ≫ M.genericIso.inv.hom.hom) ≫
        ((baseChange (Spec.algebraMap R K)).map φ.hom).hom.hom := by
    have h1 : baseChangeSectionHom (Spec.algebraMap R K) N.group y ≫
        N.genericIso.hom.hom.hom = g ≫ f.hom.hom := by
      rw [← integralPointMap_eq, hy, rationalPoints.map_apply]
    calc baseChangeSectionHom (Spec.algebraMap R K) N.group y
        = baseChangeSectionHom (Spec.algebraMap R K) N.group y ≫
            (N.genericIso.hom ≫ N.genericIso.inv).hom.hom := by
          rw [Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id]
      _ = (baseChangeSectionHom (Spec.algebraMap R K) N.group y ≫
            N.genericIso.hom.hom.hom) ≫ N.genericIso.inv.hom.hom := by
          rw [Grp.comp_hom_hom, Category.assoc]
      _ = g ≫ (f ≫ N.genericIso.inv).hom.hom := by
          rw [h1, Grp.comp_hom_hom, Category.assoc]
      _ = _ := by
          rw [← h2, Grp.comp_hom_hom, Category.assoc]
  have hsq : x₀.left ≫ φ.hom.hom.hom.left =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ y.left := by
    have h3 := (baseChangeSectionHom_eq_point_iff (Spec.algebraMap R K) N.group y _).mp hy'
    rw [baseChangeBasePointsEquiv_comp] at h3
    exact h3.symm
  let sq : ValuativeCommSq φ.hom.hom.hom.left :=
    { R := R
      K := K
      i₁ := x₀.left
      i₂ := y.left
      commSq := ⟨hsq⟩ }
  obtain ⟨⟨l, hl₁, hl₂⟩⟩ := (hφ sq).exists_lift
  have hl : l ≫ M.group.X.hom = (Over.mk (𝟙 (Spec (CommRingCat.of R)))).hom := by
    rw [← Over.w φ.hom.hom.hom, ← Category.assoc, hl₂]
    exact Over.w y
  refine ⟨Over.homMk l hl, ?_⟩
  have h4 : baseChangeSectionHom (Spec.algebraMap R K) M.group (Over.homMk l hl) =
      g ≫ M.genericIso.inv.hom.hom :=
    (baseChangeSectionHom_eq_point_iff (Spec.algebraMap R K) M.group _ _).mpr hl₁
  rw [integralPointMap_eq, h4, Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id,
    Grp.id_hom_hom, Category.comp_id]

/-- **Integral points along a universally closed model homomorphism.** If the homomorphism of
integral models `φ` over a valuation ring, extending `f : G ⟶ H`, is universally closed on
underlying schemes, then the integral points of `M` are exactly the rational points of `G`
whose image in `H` is integral for `N`. -/
theorem Hom.comap_integralPoints_of_universallyClosed [ValuationRing R] (φ : M.Hom N f)
    [UniversallyClosed φ.hom.hom.hom.left] :
    N.integralPoints.comap (rationalPoints.map f) = M.integralPoints := by
  have hφ : ValuativeCriterion.Existence φ.hom.hom.hom.left := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) φ.hom.hom.hom.left := by
      rw [← UniversallyClosed.eq_valuativeCriterion]
      infer_instance
    exact h.1
  ext g
  exact ⟨φ.mem_integralPoints_of_existence hφ, φ.map_mem_integralPoints⟩

end IntegralModel

end Langlands.GroupScheme
