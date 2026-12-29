import Langlands.Ngo.UnramifiedComponents
import Langlands.GroupScheme.HenselianComponentsProof
import Langlands.GroupScheme.IntegralModel.HenselianReduction
import Langlands.GroupScheme.IntegralModel.SemilinearPoints
import Langlands.GroupScheme.IntegralModel.UnramifiedImagePreimage
import Langlands.GroupScheme.RelativeIdentityComponent.OpenSubgroup

/-! # Passing from a component calculation to the neutral integral subgroup -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Ngo
open LocalGalois.Separable
universe u v

private theorem value_ker {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {G : GroupScheme (Spec (.of K))}
    {M N : IntegralModel R K G} (φ : M.Hom N (𝟙 _))
    (hφ : IsRelativeIdentityComponent N.group φ.hom)
    {W : GroupScheme (Spec (.of R))} [Smooth W.X.hom] [IsAffineHom W.X.hom]
    (e : N.group ≅ W) (x : rationalPoints W) :
    reductionComponent (IsLocalRing.ResidueField R) W x = 1 ↔
      N.integralPointMap (rationalPoints.map e.inv x) ∈ M.integralPoints := by
  have : IsIso e.hom.hom.hom.left := Functor.map_isIso (Grp.forget _ ⋙ Over.forget _) e.hom
  have h := RelativeIdentityComponent.comp_open e.hom φ.hom hφ
  rw [← MonoidHom.mem_ker, reductionComponent_ker
    (K := IsLocalRing.ResidueField R) IsLocalRing.residue_surjective h]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y, ?_⟩
    rw [← φ.integralPointMap_identity]
    have he : rationalPoints.map (φ.hom ≫ e.hom) y =
        rationalPoints.map e.hom (rationalPoints.map φ.hom y) := by
      simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
    rw [he]
    exact congrArg N.integralPointMap
      (rationalPoints.map_iso_inv_hom e.symm (rationalPoints.map φ.hom y)).symm
  · rintro ⟨y, hy⟩
    have he : rationalPoints.map φ.hom y = rationalPoints.map e.inv x :=
      N.integralPointMap_injective ((φ.integralPointMap_identity y).trans hy)
    refine ⟨y, ?_⟩
    rw [← rationalPoints.map_iso_inv_hom e x, ← he]
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

theorem unramifiedComponents : UnramifiedComponentsStatement.{u,v} := by
  intro F _ _ _ _ G M N _ φ hφ W _ _ e
  let r := reductionComponent (IsLocalRing.ResidueField (fixedFieldIntegers F)) W
  let f := unramifiedValue N e
  have hi : IsRelativeIdentityComponent N.baseChangeUnramified.group
      φ.baseChangeUnramifiedId.hom := hφ.baseChange (Spec.map (CommRingCat.ofHom (integerToFixedField F)))
  have h (x y : rationalPoints W) : r x = r y ↔
      f x / f y ∈ M.baseChangeUnramified.integralPoints := by
    rw [← div_eq_one, ← map_div, ← map_div]
    exact value_ker φ.baseChangeUnramifiedId hi e (x / y)
  refine ⟨h, ?_⟩
  intro I s hs b hb
  obtain ⟨x, rfl⟩ := hb
  obtain ⟨i, hi⟩ := hs (r (rationalPoints.map e.hom x))
  refine ⟨i, ?_⟩
  have hx := (h _ _).mp hi.symm
  have he : f (rationalPoints.map e.hom x) = N.baseChangeUnramified.integralPointMap x :=
    congrArg N.baseChangeUnramified.integralPointMap (rationalPoints.map_iso_inv_hom e.symm x)
  rw [he] at hx
  exact hx

end Langlands.Ngo
