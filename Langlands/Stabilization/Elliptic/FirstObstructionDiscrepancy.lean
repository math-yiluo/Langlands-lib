import Langlands.Stabilization.Elliptic.FirstObstructionDerived
import Langlands.GroupScheme.SplitExistence.ExtPoints
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # The discrepancy of an inner twisting on all test schemes -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.LocalGroupIso

variable {F : Type u} [Field F] (L : Type u) [Field L] [IsAlgClosed L] [Algebra F L]

set_option quotPrecheck false in
local notation "U" => (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F L))

/-- Let `ψ` be a local isomorphism over `Spec L`, for an algebraically closed field `L`, from a
smooth group to a separated one. If, on `L`-points, precomposing the structure map with an
endomorphism `c` of `Spec L` changes `ψ` by conjugation by an `L`-point `u`, then the same holds
on every test scheme over `Spec L`. -/
theorem toFun_comp_eq_conj {G₀ G : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth G₀.X.hom] [IsSeparated G.X.hom]
    (ψ : LocalGroupIso G₀ G ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F L))))
    (c : (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F L)) ⟶
      (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F L)))
    (u : (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F L)) ⟶ G.X)
    (h : ∀ y, ψ.toFun c y = u * ψ.toFun (𝟙 _) y * u⁻¹)
    {Z : Over (Spec (CommRingCat.of F))}
    (a : Z ⟶ (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F L))) (w : Z ⟶ G₀.X) :
    ψ.toFun (a ≫ c) w = (a ≫ u) * ψ.toFun a w * (a ≫ u)⁻¹ := by
  have hP : ∀ {Z Z' : Over (Spec (CommRingCat.of F))} (t : Z' ⟶ Z) (a : Z ⟶ U)
      (w : Z ⟶ G₀.X), ψ.toFun (a ≫ c) w = (a ≫ u) * ψ.toFun a w * (a ≫ u)⁻¹ →
      ψ.toFun ((t ≫ a) ≫ c) (t ≫ w) =
        ((t ≫ a) ≫ u) * ψ.toFun (t ≫ a) (t ≫ w) * ((t ≫ a) ≫ u)⁻¹ := by
    intro Z Z' t a w hw
    simp only [Category.assoc, ψ.naturality, hw, MonObj.comp_mul, GrpObj.comp_inv]
  have hbase : ∀ y : U ⟶ G₀.X,
      ψ.toFun (𝟙 U ≫ c) y = (𝟙 U ≫ u) * ψ.toFun (𝟙 U) y * (𝟙 U ≫ u)⁻¹ := by
    intro y
    simpa only [Category.id_comp] using h y
  -- The `L`-point of `Spec L` regarded over itself.
  let E : Over (U).left := SplitExistence.extPoint (k := L) L
  let a' : (Over.map (U).hom).obj E ⟶ U := baseChangeTestPoint E
  have hE : E.hom = 𝟙 (U).left := by
    change Spec.map (CommRingCat.ofHom (algebraMap L L)) = 𝟙 _
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  let j : U ⟶ (Over.map (U).hom).obj E := Over.homMk (𝟙 (U).left) (by
    change 𝟙 (U).left ≫ E.hom ≫ (U).hom = (U).hom
    rw [hE, Category.id_comp, Category.id_comp])
  have haj : a' ≫ j = 𝟙 _ := by
    ext
    change E.hom ≫ 𝟙 (U).left = 𝟙 E.left
    rw [Category.comp_id]
    exact hE
  have hK : ∀ y : (Over.map (U).hom).obj E ⟶ G₀.X,
      ψ.toFun (a' ≫ c) y = (a' ≫ u) * ψ.toFun a' y * (a' ≫ u)⁻¹ := by
    intro y
    have := hP a' (𝟙 U) (j ≫ y) (hbase _)
    rwa [Category.comp_id, ← Category.assoc, haj, Category.id_comp] at this
  -- The universal point.
  let X := ((GroupScheme.baseChange (U).hom).obj G₀).X
  let a₀ : (Over.map (U).hom).obj X ⟶ U := baseChangeTestPoint X
  let w₀ : (Over.map (U).hom).obj X ⟶ G₀.X := baseChangePointsEquiv (U).hom G₀ X (𝟙 X)
  have huniv : ψ.toFun (a₀ ≫ c) w₀ = (a₀ ≫ u) * ψ.toFun a₀ w₀ * (a₀ ≫ u)⁻¹ := by
    apply (baseChangePointsEquiv (U).hom G X).symm.injective
    have : Smooth X.hom := by
      change Smooth (pullback.snd G₀.X.hom (U).hom)
      infer_instance
    have : IsReduced X.left :=
      Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field L _ X.hom
    have : IsSeparated ((GroupScheme.baseChange (U).hom).obj G).X.hom := by
      change IsSeparated (pullback.snd G.X.hom (U).hom)
      infer_instance
    apply SplitExistence.ext_of_extPoints (k := L) L
    intro q
    apply (baseChangePointsEquiv (U).hom G _).injective
    rw [baseChangePointsEquiv_naturality, baseChangePointsEquiv_naturality,
      MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    have key := hK ((Over.map (U).hom).map q ≫ w₀)
    have hq : (Over.map (U).hom).map q ≫ a₀ = a' :=
      map_comp_baseChangeTestPoint (T := X) (T' := E) q
    rw [← hq] at key
    simpa only [Category.assoc, ψ.naturality, MonObj.comp_mul, GrpObj.comp_inv] using key
  -- Specialize the universal point.
  let v := (baseChangePointsEquiv (U).hom G₀ (Over.mk a.left)).symm ((overBaseIso a).inv ≫ w)
  let p : Z ⟶ (Over.map (U).hom).obj X := (overBaseIso a).hom ≫ (Over.map (U).hom).map v
  have hpa : p ≫ a₀ = a := by
    simp only [p, a₀, Category.assoc, map_comp_baseChangeTestPoint, overBaseIso_hom_comp]
  have hpw : p ≫ w₀ = w := by
    simp only [p, w₀, Category.assoc]
    rw [← baseChangePointsEquiv_naturality, Category.comp_id, MulEquiv.apply_symm_apply,
      Iso.hom_inv_id_assoc]
  have := hP p a₀ w₀ huniv
  rwa [hpa, hpw] at this

end Langlands.GroupScheme.LocalGroupIso

namespace Langlands.Stabilization.Elliptic.RegularDatum

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Global

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (r : RegularDatum F G)

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- The discrepancy relation `σψ = Int(d h) ψ σ` on every test scheme over `F̄`: precomposing
the structure map with `Spec σ` changes `ψ` by conjugation by the pulled-back point `d h`. -/
theorem discrepancy_comp (hG : IsConnectedReductive G) {σ : Γ} {h : Lie.AffinePoints r.D K}
    (hh : r.IsDiscrepancy σ h) {Z : Over (Spec (CommRingCat.of F))}
    (a : Z ⟶ (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K))) (w : Z ⟶ r.G₀.X) :
    r.ψ.toFun (a ≫ (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom σ.toAlgHom).op) w =
      (a ≫ h ≫ r.d.hom.hom) * r.ψ.toFun a w * (a ≫ h ≫ r.d.hom.hom)⁻¹ := by
  have := r.a.isCover.isConnectedReductive.smooth
  have := hG.isAffineHom
  apply LocalGroupIso.toFun_comp_eq_conj K r.ψ
  intro y
  have key := hh (Lie.affineMap r.G₀ σ⁻¹.toAlgHom y)
  have hy : Lie.affineMap r.G₀ σ.toAlgHom (Lie.affineMap r.G₀ σ⁻¹.toAlgHom y) = y := by
    rw [← Lie.affineMap_comp, AlgEquiv.aut_inv, AlgEquiv.comp_symm, Lie.affineMap_id]
  rw [hy] at key
  rw [Lie.affineMap_apply, ← r.ψ.naturality, Category.comp_id] at key
  rw [Lie.affineMap_apply] at hy
  rw [hy] at key
  exact key

end Langlands.Stabilization.Elliptic.RegularDatum
