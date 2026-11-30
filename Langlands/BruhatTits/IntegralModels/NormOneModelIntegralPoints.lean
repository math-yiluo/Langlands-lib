import Langlands.BruhatTits.IntegralModels.RamifiedQuadraticNormOne
import Langlands.BruhatTits.IntegralModels.NormOneTorusDepthZero

/-! # Integral points of the norm-one model

Let `B` be a finite free `𝒪[F]`-algebra with `F ⊗ B ≃ E` and smooth norm-one kernel, and
let `normOneModel F B E eF hB` be the norm-one model `R¹_{B/𝒪[F]} G_m` of `R¹_{E/F} G_m`.
If every norm-one unit of `B ⊗ S'`, for an `𝒪[F]`-algebra `S'` isomorphic to `F`, is of the
form `c ⊗ 1` for a norm-one unit `c` of `B`, then every rational point of `R¹_{E/F} G_m` is
integral for this model.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct ValuativeRel

namespace Langlands.BruhatTits.IntegralModels.NormOneModel

open GroupScheme WeilGm

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (B : Type u) [CommRing B] [Algebra 𝒪[F] B] [Module.Finite 𝒪[F] B] [Module.Free 𝒪[F] B]
  (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E]
  (eF : F ⊗[𝒪[F]] B ≃ₐ[F] E)
  (hB : Smooth (normOne (CommRingCat.of 𝒪[F]) B).X.hom)

/-- Base change of norm-one units from `B ⊗ Γ` to `(F ⊗ B) ⊗ Γ`, for `Γ` the global
sections of `Spec F`. The instance arguments are those of
`normOneAlgebraBaseChangeIso_hom_points`. -/
def genericTensorEquiv :=
  @normOneTensorEquiv (CommRingCat.of 𝒪[F]) (CommRingCat.of F) B
    (restrictedSections (CommRingCat.of 𝒪[F]) (CommRingCat.of F)
      (Over.mk (𝟙 (Spec (CommRingCat.of F)))))
    (@CommRingCat.instCommRingObjForgetRingHomCarrier (CommRingCat.of 𝒪[F])) _ _ _ _ _
    (restrictedSectionsAlgebra _ _ _) _ (restrictedSectionsScalarTower _ _ _)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
set_option maxRecDepth 4000 in
/-- The integral-point map on norm-one units: restrict to the generic point, then
transport along `F ⊗ B ≃ E`. -/
theorem integralPointMap_points (x : (normOneModel F B E eF hB).integralSections) :
    normOnePointsEquiv (CommRingCat.of F) E (Over.mk (𝟙 _))
        ((normOneModel F B E eF hB).integralPointMap x) =
      normOneCongrUnitsEquiv eF
        ((algΓ (CommRingCat.of F)).obj (Over.mk (𝟙 (Spec (CommRingCat.of F))))).unop
        (genericTensorEquiv F B
          (normOneUnitsRestrict (CommRingCat.of 𝒪[F]) B
            (Over.homMk (baseMap (CommRingCat.of 𝒪[F]) (CommRingCat.of F)) (by simp) :
              (Over.map (baseMap (CommRingCat.of 𝒪[F]) (CommRingCat.of F))).obj
                (Over.mk (𝟙 _)) ⟶ Over.mk (𝟙 _))
            (normOnePointsEquiv (CommRingCat.of 𝒪[F]) B (Over.mk (𝟙 _)) x))) := by
  have h : (normOneModel F B E eF hB).integralPointMap x =
      (baseChangeSectionHom (baseMap (CommRingCat.of 𝒪[F]) (CommRingCat.of F))
          (normOne (CommRingCat.of 𝒪[F]) B) x ≫
        (normOneAlgebraBaseChangeIso (CommRingCat.of 𝒪[F]) (CommRingCat.of F)
          B).hom.hom.hom) ≫ (normOneCongrIso eF).hom.hom.hom := by
    rw [Category.assoc]
    rfl
  refine (congrArg (normOnePointsEquiv (CommRingCat.of F) E (Over.mk (𝟙 _))) h).trans ?_
  have h3 := normOneAlgebraBaseChangeIso_hom_points (CommRingCat.of 𝒪[F]) (CommRingCat.of F)
    B (Over.mk (𝟙 (Spec (CommRingCat.of F))))
    (baseChangeSectionHom (baseMap (CommRingCat.of 𝒪[F]) (CommRingCat.of F))
          (normOne (CommRingCat.of 𝒪[F]) B) x)
  have h4 := baseChangePointsEquiv_baseChangeSectionHom
    (baseMap (CommRingCat.of 𝒪[F]) (CommRingCat.of F)) (normOne (CommRingCat.of 𝒪[F]) B) x
  have h5 := normOnePointsEquiv_naturality (CommRingCat.of 𝒪[F]) B
    (Over.homMk (baseMap (CommRingCat.of 𝒪[F]) (CommRingCat.of F)) (by simp) :
      (Over.map (baseMap (CommRingCat.of 𝒪[F]) (CommRingCat.of F))).obj
        (Over.mk (𝟙 _)) ⟶ Over.mk (𝟙 _)) x
  refine (normOneCongrIso_hom_points _ _ _).trans ?_
  congr 1
  refine h3.trans ?_
  exact congrArg (genericTensorEquiv F B) ((congrArg (normOnePointsEquiv (CommRingCat.of 𝒪[F])
    B ((Over.map (baseMap (CommRingCat.of 𝒪[F]) (CommRingCat.of F))).obj
      (Over.mk (𝟙 (Spec (CommRingCat.of F)))))) h4).trans h5)

/-- The generic transport of norm-one units: base change from `B ⊗ Γ` to `(F ⊗ B) ⊗ Γ`,
then `F ⊗ B ≃ E`, for `Γ` the global sections of `Spec F`. -/
def genericNormOneEquiv :=
  (genericTensorEquiv F B).trans (normOneCongrUnitsEquiv eF
    ((algΓ (CommRingCat.of F)).obj (Over.mk (𝟙 (Spec (CommRingCat.of F))))).unop)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [FiniteDimensional F E]
  [Module.Finite 𝒪[F] B] [Module.Free 𝒪[F] B] in
theorem genericNormOneEquiv_apply (y : (Langlands.Algebra.tensorNormUnits (CommRingCat.of 𝒪[F])
    B ((algΓ (CommRingCat.of 𝒪[F])).obj ((Over.map (baseMap (CommRingCat.of 𝒪[F])
      (CommRingCat.of F))).obj (Over.mk (𝟙 _)))).unop).ker) :
    genericNormOneEquiv F B E eF y = normOneCongrUnitsEquiv eF
      ((algΓ (CommRingCat.of F)).obj (Over.mk (𝟙 (Spec (CommRingCat.of F))))).unop
      (genericTensorEquiv F B y) := rfl

/-- A norm-one unit `c` of `B` gives the constant norm-one unit `c ⊗ 1` of `B ⊗ S`. -/
def constantNormOne (S : Type u) [CommRing S] [Algebra 𝒪[F] S] (c : Bˣ)
    (hc : Algebra.norm 𝒪[F] (c : B) = 1) :
    (Langlands.Algebra.tensorNormUnits (CommRingCat.of 𝒪[F]) B S).ker :=
  ⟨Units.map (Algebra.TensorProduct.includeLeft :
      B →ₐ[CommRingCat.of 𝒪[F]] B ⊗[CommRingCat.of 𝒪[F]] S).toMonoidHom c, by
    apply Units.ext
    change Langlands.Algebra.tensorNorm _ B S ((c : B) ⊗ₜ 1) = 1
    have h := Langlands.Algebra.tensorNorm_naturality
      (Algebra.ofId (CommRingCat.of 𝒪[F]) S) ((c : B) ⊗ₜ (1 : CommRingCat.of 𝒪[F]))
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one] at h
    rw [h]
    change algebraMap _ _ (Algebra.norm (CommRingCat.of 𝒪[F])
      ((Algebra.TensorProduct.lid (CommRingCat.of 𝒪[F]) B).symm c)) = 1
    rw [Algebra.norm_eq_of_algEquiv]
    change algebraMap _ _ (Algebra.norm 𝒪[F] (c : B)) = 1
    rw [hc, map_one]⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Constant norm-one units are unchanged by restriction along test morphisms. -/
theorem normOneUnitsRestrict_constantNormOne {T T' : Over (Spec (CommRingCat.of 𝒪[F]))}
    (a : T' ⟶ T) (c : Bˣ) (hc : Algebra.norm 𝒪[F] (c : B) = 1) :
    normOneUnitsRestrict (CommRingCat.of 𝒪[F]) B a (constantNormOne F B _ c hc) =
      constantNormOne F B _ c hc := by
  apply Subtype.ext
  apply Units.ext
  change Algebra.TensorProduct.lTensor (S := B) B _ ((c : B) ⊗ₜ 1) = (c : B) ⊗ₜ 1
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- **Every norm-one point is integral.** If every norm-one unit of `B ⊗ S'`, for an
`𝒪[F]`-algebra `S'` isomorphic to `F`, is `c ⊗ 1` for a norm-one unit `c` of `B`, then the
integral points of the norm-one model are all of `R¹_{E/F} G_m (F)`. -/
theorem integralPoints_eq_top
    (hconst : ∀ (S' : Type u) [CommRing S'] [Algebra 𝒪[F] S'] (_ : S' ≃ₐ[𝒪[F]] F)
      (u : (B ⊗[CommRingCat.of 𝒪[F]] S')ˣ),
      Langlands.Algebra.tensorNormUnits (CommRingCat.of 𝒪[F]) B S' u = 1 →
        ∃ c : Bˣ, Algebra.norm 𝒪[F] (c : B) = 1 ∧ u.val = (c : B) ⊗ₜ (1 : S')) :
    (normOneModel F B E eF hB).integralPoints = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨c, hc, hcv⟩ := hconst
    (restrictedSections (CommRingCat.of 𝒪[F]) (CommRingCat.of F)
      (Over.mk (𝟙 (Spec (CommRingCat.of F))))) (RamifiedQuadraticData.genericSectionsEquiv (F := F))
    ((genericNormOneEquiv F B E eF).symm
      (normOnePointsEquiv (CommRingCat.of F) E (Over.mk (𝟙 _)) g)).val
    ((genericNormOneEquiv F B E eF).symm
      (normOnePointsEquiv (CommRingCat.of F) E (Over.mk (𝟙 _)) g)).property
  have hv : constantNormOne F B (restrictedSections (CommRingCat.of 𝒪[F]) (CommRingCat.of F)
      (Over.mk (𝟙 (Spec (CommRingCat.of F))))) c hc =
      (genericNormOneEquiv F B E eF).symm
        (normOnePointsEquiv (CommRingCat.of F) E (Over.mk (𝟙 _)) g) :=
    Subtype.ext (Units.ext hcv.symm)
  have e1 : normOneUnitsRestrict (CommRingCat.of 𝒪[F]) B
      (Over.homMk (baseMap (CommRingCat.of 𝒪[F]) (CommRingCat.of F)) (by simp) :
        (Over.map (baseMap (CommRingCat.of 𝒪[F]) (CommRingCat.of F))).obj
          (Over.mk (𝟙 _)) ⟶ Over.mk (𝟙 _))
      (normOnePointsEquiv (CommRingCat.of 𝒪[F]) B (Over.mk (𝟙 _))
        ((normOnePointsEquiv (CommRingCat.of 𝒪[F]) B (Over.mk (𝟙 _))).symm
          (constantNormOne F B _ c hc))) =
      (genericNormOneEquiv F B E eF).symm
        (normOnePointsEquiv (CommRingCat.of F) E (Over.mk (𝟙 _)) g) :=
    (congrArg (normOneUnitsRestrict (CommRingCat.of 𝒪[F]) B _)
      (MulEquiv.apply_symm_apply _ _)).trans
      ((normOneUnitsRestrict_constantNormOne F B _ c hc).trans hv)
  refine ⟨(normOnePointsEquiv (CommRingCat.of 𝒪[F]) B (Over.mk (𝟙 _))).symm
    (constantNormOne F B _ c hc), ?_⟩
  apply (normOnePointsEquiv (CommRingCat.of F) E (Over.mk (𝟙 _))).injective
  exact (integralPointMap_points F B E eF hB _).trans
    ((genericNormOneEquiv_apply F B E eF _).symm.trans
    ((congrArg (genericNormOneEquiv F B E eF) e1).trans
      (MulEquiv.apply_symm_apply (genericNormOneEquiv F B E eF)
        (normOnePointsEquiv (CommRingCat.of F) E (Over.mk (𝟙 _)) g))))

end Langlands.BruhatTits.IntegralModels.NormOneModel
