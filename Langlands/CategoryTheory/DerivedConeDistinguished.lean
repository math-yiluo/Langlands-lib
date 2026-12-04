import Langlands.MathlibBase
import Langlands.CategoryTheory.DerivedConeTriangle
import Langlands.CategoryTheory.DerivedConeTriangleQuotient

/-!
# The derived cone of a natural transformation on a distinguished triangle

For a natural transformation `τ : F ⟶ G` of additive functors between abelian categories, the
third vertex of `derivedConeTriangle τ` (module `Langlands.CategoryTheory.DerivedConeTriangle`)
sends the first two morphisms of a distinguished triangle to the first two morphisms of a
distinguished triangle (`exists_distinguished_derivedConeTriangle`). On complexes this rests on
the isomorphism `coneSwap` between the two total complexes of a commutative square of complexes:
the mapping cone of the map of mapping cones of the rows and that of the columns.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Pretriangulated

namespace Langlands.DerivedCone

section Completion

variable {𝒯 : Type*} [Category* 𝒯] [Preadditive 𝒯] [HasZeroObject 𝒯] [HasShift 𝒯 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯]

/-- A pair of composable morphisms isomorphic to the first two morphisms of a distinguished
triangle is itself the first two morphisms of a distinguished triangle. -/
theorem exists_distinguished_of_iso {X₁ X₂ X₃ Y₁ Y₂ Y₃ : 𝒯} (f₁ : X₁ ⟶ X₂) (f₂ : X₂ ⟶ X₃)
    (g₁ : Y₁ ⟶ Y₂) (g₂ : Y₂ ⟶ Y₃) (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂) (e₃ : X₃ ≅ Y₃)
    (h₁ : f₁ ≫ e₂.hom = e₁.hom ≫ g₁) (h₂ : f₂ ≫ e₃.hom = e₂.hom ≫ g₂)
    (hg : ∃ c, Triangle.mk g₁ g₂ c ∈ distTriang 𝒯) :
    ∃ c, Triangle.mk f₁ f₂ c ∈ distTriang 𝒯 := by
  obtain ⟨c, hc⟩ := hg
  refine ⟨e₃.hom ≫ c ≫ e₁.inv⟦(1 : ℤ)⟧', isomorphic_distinguished _ hc _
    (Triangle.isoMk _ _ e₁ e₂ e₃ h₁ h₂ ?_)⟩
  simp [← Functor.map_comp]

/-- A triangulated functor sends the first two morphisms of a distinguished triangle to the first
two morphisms of a distinguished triangle. -/
theorem exists_distinguished_map {𝒰 : Type*} [Category* 𝒰] [Preadditive 𝒰] [HasZeroObject 𝒰]
    [HasShift 𝒰 ℤ] [∀ n : ℤ, (shiftFunctor 𝒰 n).Additive] [Pretriangulated 𝒰]
    (F : 𝒯 ⥤ 𝒰) [F.CommShift ℤ] [F.IsTriangulated] {X₁ X₂ X₃ : 𝒯} {f₁ : X₁ ⟶ X₂}
    {f₂ : X₂ ⟶ X₃} (h : ∃ c, Triangle.mk f₁ f₂ c ∈ distTriang 𝒯) :
    ∃ c, Triangle.mk (F.map f₁) (F.map f₂) c ∈ distTriang 𝒰 := by
  obtain ⟨c, hc⟩ := h
  exact ⟨_, F.map_distinguished _ hc⟩

end Completion

section ChainLevel

open CochainComplex CochainComplex.HomComplex CochainComplex.mappingCone

variable {D : Type*} [Category* D] [Preadditive D] [HasBinaryBiproducts D]
  {K₁ L₁ K₂ L₂ : CochainComplex D ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (α : K₁ ⟶ K₂) (β : L₁ ⟶ L₂)
  (comm : φ₁ ≫ β = α ≫ φ₂)

/-- The commutative square `inr` of the map of mapping cones of the transposed square. -/
theorem inr_map_transpose :
    φ₂ ≫ inr β = inr α ≫ mappingCone.map α β φ₁ φ₂ comm.symm :=
  ((triangleMap α β φ₁ φ₂ comm.symm).comm₂).symm

section Map

variable {K₁ L₁ K₂ L₂ : CochainComplex D ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂)
  (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂)

theorem inl_comp_ofHom_map :
    (inl φ₁).comp (Cochain.ofHom (mappingCone.map φ₁ φ₂ a b comm)) (add_zero _) =
      (Cochain.ofHom a).comp (inl φ₂) (zero_add _) := by
  simp [mappingCone.map]

theorem inl_comp_ofHom_map_comp {X : CochainComplex D ℤ} {n n' : ℤ}
    (γ : Cochain (mappingCone φ₂) X n) (h : -1 + n = n') :
    (inl φ₁).comp ((Cochain.ofHom (mappingCone.map φ₁ φ₂ a b comm)).comp γ (zero_add n)) h =
      (Cochain.ofHom a).comp ((inl φ₂).comp γ h) (zero_add n') := by
  rw [← Cochain.comp_assoc_of_second_is_zero_cochain, inl_comp_ofHom_map,
    Cochain.comp_assoc_of_first_is_zero_cochain]

@[reassoc]
theorem inr_comp_map : inr φ₁ ≫ mappingCone.map φ₁ φ₂ a b comm = b ≫ inr φ₂ := by
  simp [mappingCone.map]

@[reassoc (attr := simp)]
theorem inl_v_map_f (p q : ℤ) (h : p + (-1) = q) :
    (inl φ₁).v p q h ≫ (mappingCone.map φ₁ φ₂ a b comm).f q = a.f p ≫ (inl φ₂).v p q h := by
  simp [mappingCone.map]

@[reassoc (attr := simp)]
theorem inr_f_map_f (p : ℤ) :
    (inr φ₁).f p ≫ (mappingCone.map φ₁ φ₂ a b comm).f p = b.f p ≫ (inr φ₂).f p := by
  simp [mappingCone.map]

end Map

/-- The cocycle condition for the components of `coneSwap` on the mapping cone of the rows. -/
theorem coneSwap_eq :
    δ (-1) 0 (descCochain φ₁ (m := -2) (n := -1)
      (-((inl α).comp (inl (mappingCone.map α β φ₁ φ₂ comm.symm)) (by norm_num)))
      ((inl β).comp (Cochain.ofHom (inr (mappingCone.map α β φ₁ φ₂ comm.symm))) (add_zero _))
      (by norm_num)) =
    Cochain.ofHom (mappingCone.map φ₁ φ₂ α β comm ≫
      mappingCone.map φ₂ (mappingCone.map α β φ₁ φ₂ comm.symm) (inr α) (inr β)
        (inr_map_transpose φ₁ φ₂ α β comm)) := by
  rw [ext_cochain_from_iff φ₁ (-1) 0 (neg_add_cancel 1),
    δ_descCochain _ _ _ _ 0 (neg_add_cancel 1)]
  constructor
  · rw [δ_neg, δ_comp _ _ _ 0 0 (-1) (by norm_num) (neg_add_cancel 1) (neg_add_cancel 1)]
    simp only [Cochain.comp_add, inl_fst_assoc, inl_snd_assoc, add_zero, δ_inl,
      Cochain.ofHom_comp, inl_comp_ofHom_map_comp, inl_comp_ofHom_map,
      Cochain.comp_assoc_of_first_is_zero_cochain]
    simp only [Int.negOnePow_neg, Int.negOnePow_one, Int.negOnePow_zero, Units.neg_smul, one_smul]
    abel
  · simp only [Cochain.comp_add, inr_fst_assoc, inr_snd_assoc, zero_add,
      δ_comp_zero_cochain _ _ 0 (neg_add_cancel 1), δ_inl, δ_ofHom, Cochain.comp_zero]
    rw [← Cochain.ofHom_comp, ← Cochain.ofHom_comp, inr_comp_map_assoc, inr_comp_map,
      Category.assoc]

/-- The comparison between the two total complexes of a commutative square of cochain
complexes: the mapping cone of the induced map of mapping cones of the rows, and that of the
columns. -/
def coneSwap :
    mappingCone (mappingCone.map φ₁ φ₂ α β comm) ⟶
      mappingCone (mappingCone.map α β φ₁ φ₂ comm.symm) :=
  desc _ (descCochain φ₁ (m := -2) (n := -1)
      (-((inl α).comp (inl (mappingCone.map α β φ₁ φ₂ comm.symm)) (by norm_num)))
      ((inl β).comp (Cochain.ofHom (inr (mappingCone.map α β φ₁ φ₂ comm.symm))) (add_zero _))
      (by norm_num))
    (mappingCone.map φ₂ (mappingCone.map α β φ₁ φ₂ comm.symm) (inr α) (inr β)
      (inr_map_transpose φ₁ φ₂ α β comm)) (coneSwap_eq φ₁ φ₂ α β comm)

@[reassoc (attr := simp)]
theorem inr_coneSwap :
    inr (mappingCone.map φ₁ φ₂ α β comm) ≫ coneSwap φ₁ φ₂ α β comm =
      mappingCone.map φ₂ (mappingCone.map α β φ₁ φ₂ comm.symm) (inr α) (inr β)
        (inr_map_transpose φ₁ φ₂ α β comm) := by
  simp [coneSwap]

/-- `coneSwap` of the transposed square is a left inverse of `coneSwap`. -/
theorem coneSwap_coneSwap :
    coneSwap φ₁ φ₂ α β comm ≫ coneSwap α β φ₁ φ₂ comm.symm = 𝟙 _ := by
  ext n
  rw [ext_from_iff _ (n + 1) n rfl]
  constructor
  · rw [ext_from_iff _ (n + 2) (n + 1) (by lia)]
    constructor
    · simp [coneSwap, Cochain.comp_v _ _ (show (-1 : ℤ) + -1 = -2 by norm_num) (n + 2) (n + 1) n
        (by lia) (by lia)]
    · simp [coneSwap, Cochain.comp_v _ _ (add_zero (-1 : ℤ)) (n + 1) n n (by lia) (by lia)]
  · rw [ext_from_iff _ (n + 1) n rfl]
    constructor
    · simp [coneSwap]
    · simp [coneSwap]

/-- The comparison `coneSwap` is an isomorphism, with inverse the comparison of the transposed
square. -/
@[simps]
def coneSwapIso :
    mappingCone (mappingCone.map φ₁ φ₂ α β comm) ≅
      mappingCone (mappingCone.map α β φ₁ φ₂ comm.symm) where
  hom := coneSwap φ₁ φ₂ α β comm
  inv := coneSwap α β φ₁ φ₂ comm.symm
  hom_inv_id := coneSwap_coneSwap φ₁ φ₂ α β comm
  inv_hom_id := coneSwap_coneSwap α β φ₁ φ₂ comm.symm

/-- `coneSwap` sends the map of mapping cones induced by the `inr` of the rows to the `inr` of
the map of mapping cones of the columns. -/
theorem map_inr_coneSwap :
    mappingCone.map β (mappingCone.map φ₁ φ₂ α β comm) (inr φ₁) (inr φ₂)
        (inr_map_transpose α β φ₁ φ₂ comm.symm) ≫ coneSwap φ₁ φ₂ α β comm =
      inr (mappingCone.map α β φ₁ φ₂ comm.symm) := by
  rw [← inr_coneSwap α β φ₁ φ₂ comm.symm, Category.assoc, coneSwap_coneSwap α β φ₁ φ₂ comm.symm,
    Category.comp_id]

section MapIso

variable {K₁ L₁ K₂ L₂ : CochainComplex D ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂)

theorem map_congr {a a' : K₁ ⟶ K₂} {b b' : L₁ ⟶ L₂} (ha : a = a') (hb : b = b')
    (comm : φ₁ ≫ b = a ≫ φ₂) :
    mappingCone.map φ₁ φ₂ a b comm =
      mappingCone.map φ₁ φ₂ a' b' (by rw [← ha, ← hb]; exact comm) := by
  subst ha hb
  rfl

/-- The isomorphism of mapping cones induced by an isomorphism of arrows. -/
@[simps]
def mapIso (a : K₁ ≅ K₂) (b : L₁ ≅ L₂) (comm : φ₁ ≫ b.hom = a.hom ≫ φ₂) :
    mappingCone φ₁ ≅ mappingCone φ₂ where
  hom := mappingCone.map φ₁ φ₂ a.hom b.hom comm
  inv := mappingCone.map φ₂ φ₁ a.inv b.inv (by
    rw [← cancel_epi a.hom, ← reassoc_of% comm]
    simp)
  hom_inv_id := by
    rw [← mappingCone.map_comp]
    exact (map_congr _ _ a.hom_inv_id b.hom_inv_id _).trans (mappingCone.map_id _)
  inv_hom_id := by
    rw [← mappingCone.map_comp]
    exact (map_congr _ _ a.inv_hom_id b.inv_hom_id _).trans (mappingCone.map_id _)

end MapIso

end ChainLevel

section Functorial

open CochainComplex CochainComplex.mappingCone

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G)

/-- On a mapping cone, the morphism `τ` corresponds, under the comparison isomorphisms of
`F` and `G` with mapping cones, to the morphism of mapping cones induced by `τ`. -/
theorem natTrans_app_mappingCone {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app (mappingCone φ) ≫
        (mapHomologicalComplexIso φ G).hom =
      (mapHomologicalComplexIso φ F).hom ≫
        mappingCone.map ((F.mapHomologicalComplex _).map φ) ((G.mapHomologicalComplex _).map φ)
          ((NatTrans.mapHomologicalComplex τ _).app K) ((NatTrans.mapHomologicalComplex τ _).app L)
          ((NatTrans.mapHomologicalComplex τ _).naturality φ) := by
  ext n
  dsimp [mapHomologicalComplexIso]
  rw [ext_to_iff _ n (n + 1) rfl]
  simp [mapHomologicalComplexXIso_eq φ _ n (n + 1) rfl]

/-- For a morphism `φ` of complexes, the mapping cone of `τ` on the mapping cone of `φ` is
isomorphic to the mapping cone of the morphism of mapping cones of `τ` induced by `φ`. -/
def mappingConeConeIso {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    mappingCone ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app (mappingCone φ)) ≅
      mappingCone (mappingCone.map ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app K)
        ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app L)
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)
        ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).naturality φ).symm) :=
  mapIso _ _ (mapHomologicalComplexIso φ F) (mapHomologicalComplexIso φ G)
      (natTrans_app_mappingCone τ φ) ≪≫
    coneSwapIso _ _ _ _ ((NatTrans.mapHomologicalComplex τ _).naturality φ)

theorem map_inr_comp_mappingConeConeIso {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    mappingCone.map ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app L)
        ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app (mappingCone φ))
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (inr φ))
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map (inr φ))
        ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).naturality (inr φ)).symm ≫
      (mappingConeConeIso τ φ).hom =
    inr (mappingCone.map ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app K)
        ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app L)
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)
        ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).naturality φ).symm) := by
  rw [mappingConeConeIso, Iso.trans_hom, mapIso_hom, coneSwapIso_hom,
    ← mappingCone.map_comp_assoc,
    map_congr _ _ (mappingCone.map_inr φ F) (mappingCone.map_inr φ G)]
  exact map_inr_coneSwap _ _ _ _ _

theorem mappingConeTriangleFunctor_map_inr_comp_mappingConeConeIso
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    ((mappingConeTriangleFunctor τ).map (inr φ)).hom₃ ≫ (mappingConeConeIso τ φ).hom =
      inr ((mappingConeTriangleFunctor τ).map φ).hom₃ :=
  map_inr_comp_mappingConeConeIso τ φ

variable [HasDerivedCategory D]

/-- The images in the derived category of the mapping cones of `τ` on a morphism `φ` of
complexes and on the inclusion of the target of `φ` into its mapping cone are the first two
morphisms of a distinguished triangle. -/
theorem exists_distinguished_mappingConeTriangleFunctor {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    ∃ c, Triangle.mk (DerivedCategory.Q.map ((mappingConeTriangleFunctor τ).map φ).hom₃)
      (DerivedCategory.Q.map ((mappingConeTriangleFunctor τ).map (inr φ)).hom₃) c ∈
        distTriang (DerivedCategory D) :=
  exists_distinguished_of_iso _ _
    (DerivedCategory.Q.map ((mappingConeTriangleFunctor τ).map φ).hom₃)
    (DerivedCategory.Q.map (inr ((mappingConeTriangleFunctor τ).map φ).hom₃))
    (Iso.refl _) (Iso.refl _) (DerivedCategory.Q.mapIso (mappingConeConeIso τ φ))
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (by
      refine Eq.trans ?_ (Category.id_comp _).symm
      exact (DerivedCategory.Q.map_comp _ _).symm.trans
        (congrArg DerivedCategory.Q.map
          (mappingConeTriangleFunctor_map_inr_comp_mappingConeConeIso τ φ)))
    ⟨_, DerivedCategory.mappingCone_triangle_distinguished _⟩

end Functorial

section Derived

open CochainComplex

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G)

variable [HasDerivedCategory C] [HasDerivedCategory D] [HasKInjectiveResolutions C]

/-- The third vertex of the derived cone triangle of `τ` sends the first two morphisms of a
distinguished triangle to the first two morphisms of a distinguished triangle. -/
theorem exists_distinguished_derivedConeTriangle (T : Triangle (DerivedCategory C))
    (hT : T ∈ distTriang (DerivedCategory C)) :
    ∃ c, Triangle.mk ((derivedConeTriangle τ).map T.mor₁).hom₃
      ((derivedConeTriangle τ).map T.mor₂).hom₃ c ∈ distTriang (DerivedCategory D) := by
  obtain ⟨I, _, ⟨e₁⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isKInjective T.obj₁
  obtain ⟨J, _, ⟨e₂⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isKInjective T.obj₂
  obtain ⟨φ, hφ⟩ := CochainComplex.IsKInjective.exists_Q_map_eq I J (e₁.inv ≫ T.mor₁ ≫ e₂.hom)
  have := isKInjective_mappingCone φ
  obtain ⟨e, -, -⟩ := exists_iso_of_arrow_iso T
    (DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle φ)) hT
    (DerivedCategory.mappingCone_triangle_distinguished φ)
    (Arrow.isoMk e₁ e₂ (by
      change e₁.hom ≫ DerivedCategory.Q.map φ = T.mor₁ ≫ e₂.hom
      rw [hφ, Iso.hom_inv_id_assoc]))
  let H := derivedConeTriangle τ ⋙ Triangle.π₃
  refine exists_distinguished_of_iso _ _ (H.map (DerivedCategory.Q.map φ))
    (H.map (DerivedCategory.Q.map (mappingCone.inr φ))) (H.mapIso (Triangle.π₁.mapIso e))
    (H.mapIso (Triangle.π₂.mapIso e)) (H.mapIso (Triangle.π₃.mapIso e)) ?_ ?_ ?_
  · change H.map T.mor₁ ≫ H.map e.hom.hom₂ = H.map e.hom.hom₁ ≫ H.map (DerivedCategory.Q.map φ)
    rw [← H.map_comp, ← H.map_comp]
    exact congrArg H.map e.hom.comm₁
  · change H.map T.mor₂ ≫ H.map e.hom.hom₃ =
      H.map e.hom.hom₂ ≫ H.map (DerivedCategory.Q.map (mappingCone.inr φ))
    rw [← H.map_comp, ← H.map_comp]
    exact congrArg H.map e.hom.comm₂
  let fac := fun X : KInjectives C => Triangle.π₃.mapIso ((derivedConeTriangleFac τ).app X)
  refine exists_distinguished_of_iso _ _ _ _ (fac (KInjectives.mk I)) (fac (KInjectives.mk J))
    (fac (KInjectives.mk (mappingCone φ))) ?_ ?_
    (exists_distinguished_mappingConeTriangleFunctor τ φ)
  · have h := congrArg TriangleMorphism.hom₃ ((derivedConeTriangleFac τ).hom.naturality
      (ObjectProperty.homMk (X := KInjectives.mk I) (Y := KInjectives.mk J) φ))
    rw [Pretriangulated.comp_hom₃, Pretriangulated.comp_hom₃] at h
    exact h
  · have h := congrArg TriangleMorphism.hom₃ ((derivedConeTriangleFac τ).hom.naturality
      (ObjectProperty.homMk (X := KInjectives.mk J) (Y := KInjectives.mk (mappingCone φ))
        (mappingCone.inr φ)))
    rw [Pretriangulated.comp_hom₃, Pretriangulated.comp_hom₃] at h
    exact h

end Derived

end Langlands.DerivedCone
