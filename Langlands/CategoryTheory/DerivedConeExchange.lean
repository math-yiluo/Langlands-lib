import Langlands.MathlibBase
import Langlands.CategoryTheory.DerivedFunctorOnComplexes

/-!
# Exchange of derived cone triangles
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Pretriangulated

namespace Langlands.DerivedCone

section MappingCone

open CochainComplex

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [HasBinaryBiproducts C]
  [Preadditive D] [HasBinaryBiproducts D] (H : C ⥤ D) [H.Additive]
  {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂)

omit [HasBinaryBiproducts C] [HasBinaryBiproducts D] in
/-- The image of a commutative square of complexes under an additive functor. -/
theorem mapHomologicalComplex_map_comm (comm : φ₁ ≫ b = a ≫ φ₂) :
    (H.mapHomologicalComplex (ComplexShape.up ℤ)).map φ₁ ≫
        (H.mapHomologicalComplex (ComplexShape.up ℤ)).map b =
      (H.mapHomologicalComplex (ComplexShape.up ℤ)).map a ≫
        (H.mapHomologicalComplex (ComplexShape.up ℤ)).map φ₂ := by
  rw [← Functor.map_comp, ← Functor.map_comp, comm]

/-- The comparison between the image of a mapping cone and the mapping cone of the image is
natural in commutative squares. -/
theorem mapHomologicalComplexIso_inv_naturality (comm : φ₁ ≫ b = a ≫ φ₂) :
    (mappingCone.mapHomologicalComplexIso φ₁ H).inv ≫
        (H.mapHomologicalComplex (ComplexShape.up ℤ)).map (mappingCone.map φ₁ φ₂ a b comm) =
      mappingCone.map ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map φ₁)
          ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map φ₂)
          ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map a)
          ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map b) (mapHomologicalComplex_map_comm H φ₁ φ₂ a b comm) ≫
        (mappingCone.mapHomologicalComplexIso φ₂ H).inv := by
  ext n
  have hA : (mappingCone.inl φ₁).v (n + 1) n (by lia) ≫ (mappingCone.map φ₁ φ₂ a b comm).f n =
      a.f (n + 1) ≫ (mappingCone.inl φ₂).v (n + 1) n (by lia) := by
    simp [mappingCone.map]
  have hB : (mappingCone.inr φ₁).f n ≫ (mappingCone.map φ₁ φ₂ a b comm).f n =
      b.f n ≫ (mappingCone.inr φ₂).f n := by
    simp [mappingCone.map]
  have hA' := congrArg H.map hA
  have hB' := congrArg H.map hB
  rw [H.map_comp, H.map_comp] at hA' hB'
  dsimp [mappingCone.mapHomologicalComplexIso]
  rw [mappingCone.mapHomologicalComplexXIso_eq φ₁ H n (n + 1) rfl,
    mappingCone.mapHomologicalComplexXIso_eq φ₂ H n (n + 1) rfl,
    mappingCone.ext_from_iff _ (n + 1) n rfl]
  constructor
  · simpa [mappingCone.map] using hA'
  · simpa [mappingCone.map] using hB'

theorem mapHomologicalComplexIso_hom_naturality (comm : φ₁ ≫ b = a ≫ φ₂) :
    (H.mapHomologicalComplex (ComplexShape.up ℤ)).map (mappingCone.map φ₁ φ₂ a b comm) ≫
        (mappingCone.mapHomologicalComplexIso φ₂ H).hom =
      (mappingCone.mapHomologicalComplexIso φ₁ H).hom ≫
        mappingCone.map ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map φ₁)
          ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map φ₂)
          ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map a)
          ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map b) (mapHomologicalComplex_map_comm H φ₁ φ₂ a b comm) :=
  iso_comm_symm (mappingCone.mapHomologicalComplexIso φ₁ H).symm
    (mappingCone.mapHomologicalComplexIso φ₂ H).symm
    (mapHomologicalComplexIso_inv_naturality H φ₁ φ₂ a b comm).symm

/-- Mathlib's isomorphism between the image of a mapping cone triangle and the mapping cone
triangle of the image is natural in commutative squares. -/
theorem mapTriangleIso_hom_naturality (comm : φ₁ ≫ b = a ≫ φ₂) :
    (H.mapHomologicalComplex (ComplexShape.up ℤ)).mapTriangle.map
        (mappingCone.triangleMap φ₁ φ₂ a b comm) ≫ (mappingCone.mapTriangleIso φ₂ H).hom =
      (mappingCone.mapTriangleIso φ₁ H).hom ≫
        mappingCone.triangleMap ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map φ₁)
          ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map φ₂)
          ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map a)
          ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map b) (mapHomologicalComplex_map_comm H φ₁ φ₂ a b comm) := by
  refine Triangle.hom_ext _ _ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact mapHomologicalComplexIso_hom_naturality H φ₁ φ₂ a b comm

/-- `mappingCone.triangleMap` only depends on the two morphisms of the square. -/
theorem triangleMap_congr {a a' : K₁ ⟶ K₂} {b b' : L₁ ⟶ L₂} (ha : a = a') (hb : b = b')
    (comm : φ₁ ≫ b = a ≫ φ₂) (comm' : φ₁ ≫ b' = a' ≫ φ₂) :
    mappingCone.triangleMap φ₁ φ₂ a b comm = mappingCone.triangleMap φ₁ φ₂ a' b' comm' := by
  subst ha hb
  rfl

/-- Composition of `mappingCone.triangleMap`. -/
theorem triangleMap_comp {K₃ L₃ : CochainComplex C ℤ} (φ₃ : K₃ ⟶ L₃) (a' : K₂ ⟶ K₃)
    (b' : L₂ ⟶ L₃) (comm : φ₁ ≫ b = a ≫ φ₂) (comm' : φ₂ ≫ b' = a' ≫ φ₃)
    (comm'' : φ₁ ≫ b ≫ b' = (a ≫ a') ≫ φ₃) :
    mappingCone.triangleMap φ₁ φ₂ a b comm ≫ mappingCone.triangleMap φ₂ φ₃ a' b' comm' =
      mappingCone.triangleMap φ₁ φ₃ (a ≫ a') (b ≫ b') comm'' :=
  Triangle.hom_ext _ _ rfl rfl (mappingCone.map_comp φ₁ φ₂ φ₃ a b comm a' b' comm').symm

end MappingCone

section MappingConeFunctors

open CochainComplex

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Preadditive C]
  [HasBinaryBiproducts C] [Preadditive D] [HasBinaryBiproducts D] [Preadditive E]
  [HasBinaryBiproducts E] {K L : CochainComplex C ℤ} (φ : K ⟶ L)

theorem inl_v_mapHomologicalComplexIso_inv (H : C ⥤ D) [H.Additive] (n : ℤ) :
    (mappingCone.inl ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)).v (n + 1) n
        (by lia) ≫ (mappingCone.mapHomologicalComplexIso φ H).inv.f n =
      H.map ((mappingCone.inl φ).v (n + 1) n (by lia)) := by
  dsimp [mappingCone.mapHomologicalComplexIso]
  rw [mappingCone.mapHomologicalComplexXIso_eq φ H n (n + 1) rfl]
  simp

theorem inr_f_mapHomologicalComplexIso_inv (H : C ⥤ D) [H.Additive] (n : ℤ) :
    (mappingCone.inr ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)).f n ≫
        (mappingCone.mapHomologicalComplexIso φ H).inv.f n =
      H.map ((mappingCone.inr φ).f n) := by
  dsimp [mappingCone.mapHomologicalComplexIso]
  rw [mappingCone.mapHomologicalComplexXIso_eq φ H n (n + 1) rfl]
  simp

/-- The comparison isomorphism of mapping cones for a composite of functors is the composite of
the comparison isomorphisms. -/
theorem mapHomologicalComplexIso_inv_comp (H₁ : C ⥤ D) (H₂ : D ⥤ E) [H₁.Additive]
    [H₂.Additive] :
    (mappingCone.mapHomologicalComplexIso
        ((H₁.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) H₂).inv ≫
        (H₂.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (mappingCone.mapHomologicalComplexIso φ H₁).inv =
      (mappingCone.mapHomologicalComplexIso φ (H₁ ⋙ H₂)).inv := by
  ext n
  rw [mappingCone.ext_from_iff _ (n + 1) n rfl]
  constructor
  · rw [HomologicalComplex.comp_f, reassoc_of% (inl_v_mapHomologicalComplexIso_inv
      ((H₁.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) H₂ n),
      Functor.mapHomologicalComplex_map_f, ← H₂.map_comp,
      inl_v_mapHomologicalComplexIso_inv φ H₁ n]
    exact (inl_v_mapHomologicalComplexIso_inv φ (H₁ ⋙ H₂) n).symm
  · rw [HomologicalComplex.comp_f, reassoc_of% (inr_f_mapHomologicalComplexIso_inv
      ((H₁.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) H₂ n),
      Functor.mapHomologicalComplex_map_f, ← H₂.map_comp,
      inr_f_mapHomologicalComplexIso_inv φ H₁ n]
    exact (inr_f_mapHomologicalComplexIso_inv φ (H₁ ⋙ H₂) n).symm

theorem mapHomologicalComplexIso_hom_comp (H₁ : C ⥤ D) (H₂ : D ⥤ E) [H₁.Additive]
    [H₂.Additive] :
    (mappingCone.mapHomologicalComplexIso φ (H₁ ⋙ H₂)).hom =
      (H₂.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (mappingCone.mapHomologicalComplexIso φ H₁).hom ≫
        (mappingCone.mapHomologicalComplexIso
          ((H₁.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) H₂).hom :=
  ((Iso.inv_eq_inv (mappingCone.mapHomologicalComplexIso φ (H₁ ⋙ H₂))
    ((H₂.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
        (mappingCone.mapHomologicalComplexIso φ H₁) ≪≫
      mappingCone.mapHomologicalComplexIso
        ((H₁.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) H₂)).1
    (mapHomologicalComplexIso_inv_comp φ H₁ H₂).symm)

/-- The comparison isomorphism of mapping cones is natural in the functor. -/
theorem mapHomologicalComplexIso_inv_natTrans {H H' : C ⥤ D} [H.Additive] [H'.Additive]
    (u : H ⟶ H') :
    (mappingCone.mapHomologicalComplexIso φ H).inv ≫
        (NatTrans.mapHomologicalComplex u (ComplexShape.up ℤ)).app (mappingCone φ) =
      mappingCone.map ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)
          ((H'.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)
          ((NatTrans.mapHomologicalComplex u (ComplexShape.up ℤ)).app K)
          ((NatTrans.mapHomologicalComplex u (ComplexShape.up ℤ)).app L)
          ((NatTrans.mapHomologicalComplex u (ComplexShape.up ℤ)).naturality φ) ≫
        (mappingCone.mapHomologicalComplexIso φ H').inv := by
  ext n
  rw [mappingCone.ext_from_iff _ (n + 1) n rfl]
  constructor
  · rw [HomologicalComplex.comp_f, reassoc_of% (inl_v_mapHomologicalComplexIso_inv φ H n),
      HomologicalComplex.comp_f]
    have hA : (mappingCone.inl ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)).v
          (n + 1) n (by lia) ≫ (mappingCone.map ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)
          ((H'.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)
          ((NatTrans.mapHomologicalComplex u (ComplexShape.up ℤ)).app K)
          ((NatTrans.mapHomologicalComplex u (ComplexShape.up ℤ)).app L)
          ((NatTrans.mapHomologicalComplex u (ComplexShape.up ℤ)).naturality φ)).f n =
        u.app (K.X (n + 1)) ≫ (mappingCone.inl
          ((H'.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)).v (n + 1) n (by lia) := by
      simp [mappingCone.map]
    rw [reassoc_of% hA, inl_v_mapHomologicalComplexIso_inv φ H' n]
    exact u.naturality _
  · rw [HomologicalComplex.comp_f, reassoc_of% (inr_f_mapHomologicalComplexIso_inv φ H n),
      HomologicalComplex.comp_f]
    have hB : (mappingCone.inr ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)).f n ≫
        (mappingCone.map ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)
          ((H'.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)
          ((NatTrans.mapHomologicalComplex u (ComplexShape.up ℤ)).app K)
          ((NatTrans.mapHomologicalComplex u (ComplexShape.up ℤ)).app L)
          ((NatTrans.mapHomologicalComplex u (ComplexShape.up ℤ)).naturality φ)).f n =
        u.app (L.X n) ≫ (mappingCone.inr
          ((H'.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)).f n := by
      simp [mappingCone.map]
    rw [reassoc_of% hB, inr_f_mapHomologicalComplexIso_inv φ H' n]
    exact u.naturality _

theorem mapHomologicalComplexIso_hom_natTrans {H H' : C ⥤ D} [H.Additive] [H'.Additive]
    (u : H ⟶ H') :
    (NatTrans.mapHomologicalComplex u (ComplexShape.up ℤ)).app (mappingCone φ) ≫
        (mappingCone.mapHomologicalComplexIso φ H').hom =
      (mappingCone.mapHomologicalComplexIso φ H).hom ≫
        mappingCone.map ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)
          ((H'.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)
          ((NatTrans.mapHomologicalComplex u (ComplexShape.up ℤ)).app K)
          ((NatTrans.mapHomologicalComplex u (ComplexShape.up ℤ)).app L)
          ((NatTrans.mapHomologicalComplex u (ComplexShape.up ℤ)).naturality φ) :=
  iso_comm_symm (mappingCone.mapHomologicalComplexIso φ H).symm
    (mappingCone.mapHomologicalComplexIso φ H').symm
    (mapHomologicalComplexIso_inv_natTrans φ u).symm

end MappingConeFunctors

/-- `mappingCone.map` only depends on the two morphisms of the square. -/
theorem mappingCone_map_congr' {D : Type*} [Category* D] [Preadditive D]
    [HasBinaryBiproducts D] {K₁ L₁ K₂ L₂ : CochainComplex D ℤ} (φ₁ : K₁ ⟶ L₁)
    (φ₂ : K₂ ⟶ L₂) {a a' : K₁ ⟶ K₂} {b b' : L₁ ⟶ L₂} (ha : a = a') (hb : b = b')
    (comm : φ₁ ≫ b = a ≫ φ₂) (comm' : φ₁ ≫ b' = a' ≫ φ₂) :
    CochainComplex.mappingCone.map φ₁ φ₂ a b comm =
      CochainComplex.mappingCone.map φ₁ φ₂ a' b' comm' := by
  subst ha hb
  rfl

private lemma comp_comm {𝒞 : Type*} [Category* 𝒞] {X₁ Y₁ X₂ Y₂ X₃ Y₃ : 𝒞} {φ₁ : X₁ ⟶ Y₁}
    {φ₂ : X₂ ⟶ Y₂} {φ₃ : X₃ ⟶ Y₃} {a : X₁ ⟶ X₂} {b : Y₁ ⟶ Y₂} {a' : X₂ ⟶ X₃} {b' : Y₂ ⟶ Y₃}
    (h : φ₁ ≫ b = a ≫ φ₂) (h' : φ₂ ≫ b' = a' ≫ φ₃) : φ₁ ≫ b ≫ b' = (a ≫ a') ≫ φ₃ := by
  rw [reassoc_of% h, h', Category.assoc]

section Exchange

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [Abelian C] [Abelian D] [Abelian C'] [Abelian D']
  {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G)
  {F' G' : C' ⥤ D'} [F'.Additive] [G'.Additive] (τ' : F' ⟶ G')
  (t : C ⥤ C') [t.Additive] (s : D ⥤ D') [s.Additive]
  (a : F ⋙ s ⟶ t ⋙ F') (b : G ⋙ s ⟶ t ⋙ G')
  (comm : Functor.whiskerRight τ s ≫ b = a ≫ Functor.whiskerLeft t τ')

include comm in
/-- The square of morphisms of complexes of a compatible pair `(a, b)`. -/
theorem exchange_comm (K : CochainComplex C ℤ) :
    (s.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app K) ≫
        (NatTrans.mapHomologicalComplex b (ComplexShape.up ℤ)).app K =
      (NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)).app K ≫
        (NatTrans.mapHomologicalComplex τ' (ComplexShape.up ℤ)).app
          ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  HomologicalComplex.hom_ext _ _ fun n => congr_app comm (K.X n)

/-- The exchange of mapping cone triangles on complexes: for natural transformations
`a : F ⋙ s ⟶ t ⋙ F'` and `b : G ⋙ s ⟶ t ⋙ G'` compatible with `τ` and `τ'`, the morphism from
the image under `s` of the mapping cone triangle of `τ_K` to the mapping cone triangle of
`τ'_{t K}`, natural in the complex `K`. -/
def mappingConeTriangleExchange :
    mappingConeTriangleFunctor τ ⋙ (s.mapHomologicalComplex (ComplexShape.up ℤ)).mapTriangle ⟶
      t.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ mappingConeTriangleFunctor τ' where
  app K := (CochainComplex.mappingCone.mapTriangleIso
      ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app K) s).hom ≫
    CochainComplex.mappingCone.triangleMap _ _
      ((NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)).app K)
      ((NatTrans.mapHomologicalComplex b (ComplexShape.up ℤ)).app K)
      (exchange_comm τ τ' t s a b comm K)
  naturality K L f := by
    have h₁ := mapTriangleIso_hom_naturality s
      ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app K)
      ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app L)
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
      ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).naturality f).symm
    have ha := (NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)).naturality f
    have hb := (NatTrans.mapHomologicalComplex b (ComplexShape.up ℤ)).naturality f
    have h₂ : CochainComplex.mappingCone.triangleMap _ _
          ((s.mapHomologicalComplex (ComplexShape.up ℤ)).map
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f))
          ((s.mapHomologicalComplex (ComplexShape.up ℤ)).map
            ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f))
          (mapHomologicalComplex_map_comm s _ _ _ _
            ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).naturality f).symm) ≫
        CochainComplex.mappingCone.triangleMap _ _
          ((NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)).app L)
          ((NatTrans.mapHomologicalComplex b (ComplexShape.up ℤ)).app L)
          (exchange_comm τ τ' t s a b comm L) =
      CochainComplex.mappingCone.triangleMap _ _
          ((NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)).app K)
          ((NatTrans.mapHomologicalComplex b (ComplexShape.up ℤ)).app K)
          (exchange_comm τ τ' t s a b comm K) ≫
        (mappingConeTriangleFunctor τ').map
          ((t.mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
      refine (triangleMap_comp _ _ _ _ _ _ _ _ _ ?_).trans
        ((triangleMap_congr _ _ ha hb _ ?_).trans (triangleMap_comp _ _ _ _ _ _ _ _ _ ?_).symm)
      · exact comp_comm (mapHomologicalComplex_map_comm s _ _ _ _
          ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).naturality f).symm)
          (exchange_comm τ τ' t s a b comm L)
      · exact comp_comm (exchange_comm τ τ' t s a b comm K)
          ((NatTrans.mapHomologicalComplex τ' (ComplexShape.up ℤ)).naturality
            ((t.mapHomologicalComplex (ComplexShape.up ℤ)).map f)).symm
      · exact comp_comm (exchange_comm τ τ' t s a b comm K)
          ((NatTrans.mapHomologicalComplex τ' (ComplexShape.up ℤ)).naturality
            ((t.mapHomologicalComplex (ComplexShape.up ℤ)).map f)).symm
    exact paste₂ h₁ h₂

section Derived

variable [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory C']
  [HasDerivedCategory D'] [t.PreservesKInjectiveComplexes]
  {Lt : DerivedCategory C ⥤ DerivedCategory C'}
  (γt : DerivedCategory.Q ⋙ Lt ≅
    t.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  {Ls : DerivedCategory D ⥤ DerivedCategory D'} [Ls.CommShift ℤ]
  (γs : DerivedCategory.Q ⋙ Ls ≅
    s.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [NatTrans.CommShift γs.hom ℤ]

/-- The functor induced on K-injective complexes by a functor preserving them. -/
def kInjectivesMap : CochainComplex.KInjectives C ⥤ CochainComplex.KInjectives C' :=
  ObjectProperty.lift _
    (CochainComplex.KInjectives.ι ⋙ t.mapHomologicalComplex (ComplexShape.up ℤ)) (fun I =>
      haveI : I.obj.IsKInjective := I.property
      (inferInstance :
        CochainComplex.IsKInjective ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.obj)))

/-- A functor `Ls` computed levelwise by `s`, compatibly with the shifts, sends the image of a
triangle of complexes to the image of its image under `s`. -/
def mapTriangleExchangeIso :
    DerivedCategory.Q.mapTriangle ⋙ Ls.mapTriangle ≅
      (s.mapHomologicalComplex (ComplexShape.up ℤ)).mapTriangle ⋙ DerivedCategory.Q.mapTriangle :=
  (Functor.mapTriangleCompIso DerivedCategory.Q Ls).symm ≪≫ Functor.mapTriangleIso γs ≪≫
    Functor.mapTriangleCompIso (s.mapHomologicalComplex (ComplexShape.up ℤ)) DerivedCategory.Q

/-- The exchange of the cone triangles on K-injective complexes, in the derived category. -/
def kInjectiveConeTriangleExchange :
    kInjectiveConeTriangle τ ⋙ Ls.mapTriangle ⟶ kInjectivesMap t ⋙ kInjectiveConeTriangle τ' where
  app I := (mapTriangleExchangeIso s γs).hom.app ((mappingConeTriangleFunctor τ).obj I.obj) ≫
    DerivedCategory.Q.mapTriangle.map ((mappingConeTriangleExchange τ τ' t s a b comm).app I.obj)
  naturality {_ _} f :=
    paste₂ ((mapTriangleExchangeIso s γs).hom.naturality
        ((mappingConeTriangleFunctor τ).map f.hom))
      ((DerivedCategory.Q.mapTriangle.map_comp _ _).symm.trans
        ((congrArg DerivedCategory.Q.mapTriangle.map
          ((mappingConeTriangleExchange τ τ' t s a b comm).naturality f.hom)).trans
          (DerivedCategory.Q.mapTriangle.map_comp _ _)))

variable [HasKInjectiveResolutions C] [HasKInjectiveResolutions C']

/-- The functor `Lt ⋙ derivedConeTriangle τ'` on K-injective complexes. -/
def exchangeTargetIso :
    (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q) ⋙ Lt ⋙ derivedConeTriangle τ' ≅
      kInjectivesMap t ⋙ kInjectiveConeTriangle τ' :=
  NatIso.ofComponents
    (F := (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q) ⋙ Lt ⋙ derivedConeTriangle τ')
    (G := kInjectivesMap t ⋙ kInjectiveConeTriangle τ')
    (fun I => (derivedConeTriangle τ').mapIso (γt.app I.obj) ≪≫
      (derivedConeTriangleFac τ').app ((kInjectivesMap t).obj I))
    (fun {_ _} f =>
      paste₂ (((derivedConeTriangle τ').map_comp _ _).symm.trans
          ((congrArg (derivedConeTriangle τ').map (γt.hom.naturality f.hom)).trans
            ((derivedConeTriangle τ').map_comp _ _)))
        ((derivedConeTriangleFac τ').hom.naturality ((kInjectivesMap t).map f)))

/-- **The exchange of derived cone triangles.** -/
def derivedConeTriangleExchange :
    derivedConeTriangle τ ⋙ Ls.mapTriangle ⟶ Lt ⋙ derivedConeTriangle τ' :=
  letI : Localization.Lifting (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q)
      (CochainComplex.KInjectives.quasiIso C) (kInjectivesMap t ⋙ kInjectiveConeTriangle τ')
      (Lt ⋙ derivedConeTriangle τ') := ⟨exchangeTargetIso τ' t γt⟩
  Localization.liftNatTrans (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q)
    (CochainComplex.KInjectives.quasiIso C) (kInjectiveConeTriangle τ ⋙ Ls.mapTriangle)
    (kInjectivesMap t ⋙ kInjectiveConeTriangle τ') _ _
    (kInjectiveConeTriangleExchange τ τ' t s a b comm γs)

/-- The exchange of derived cone triangles on the image of a K-injective complex. -/
theorem derivedConeTriangleExchange_app (I : CochainComplex C ℤ) [I.IsKInjective] :
    (derivedConeTriangleExchange τ τ' t s a b comm γt γs).app (DerivedCategory.Q.obj I) =
      Ls.mapTriangle.map
          ((derivedConeTriangleFac τ).hom.app (CochainComplex.KInjectives.mk I)) ≫
        (kInjectiveConeTriangleExchange τ τ' t s a b comm γs).app
          (CochainComplex.KInjectives.mk I) ≫
        (exchangeTargetIso τ' t γt).inv.app (CochainComplex.KInjectives.mk I) := by
  let l : Localization.Lifting (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q)
      (CochainComplex.KInjectives.quasiIso C) (kInjectivesMap t ⋙ kInjectiveConeTriangle τ')
      (Lt ⋙ derivedConeTriangle τ') := ⟨exchangeTargetIso τ' t γt⟩
  exact Localization.liftNatTrans_app (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q)
    (CochainComplex.KInjectives.quasiIso C) _ _ _ _ _ (CochainComplex.KInjectives.mk I)

omit [HasDerivedCategory C] [HasDerivedCategory C'] [HasKInjectiveResolutions C]
  [HasKInjectiveResolutions C'] in
/-- The first component of the exchange on K-injective complexes is given by `a`. -/
theorem kInjectiveConeTriangleExchange_app_hom₁ (I : CochainComplex.KInjectives C) :
    ((kInjectiveConeTriangleExchange τ τ' t s a b comm γs).app I).hom₁ =
      γs.hom.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.obj) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)).app I.obj) := by
  change (𝟙 _ ≫ γs.hom.app _ ≫ 𝟙 _) ≫ DerivedCategory.Q.map (𝟙 _ ≫ _) = _
  exact (congrArg (· ≫ _) ((Category.id_comp _).trans (Category.comp_id _))).trans
    (congrArg (fun φ => γs.hom.app _ ≫ DerivedCategory.Q.map φ) (Category.id_comp _))

omit [HasDerivedCategory C] [HasDerivedCategory C'] [HasKInjectiveResolutions C]
  [HasKInjectiveResolutions C'] in
/-- The second component of the exchange on K-injective complexes is given by `b`. -/
theorem kInjectiveConeTriangleExchange_app_hom₂ (I : CochainComplex.KInjectives C) :
    ((kInjectiveConeTriangleExchange τ τ' t s a b comm γs).app I).hom₂ =
      γs.hom.app ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.obj) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex b (ComplexShape.up ℤ)).app I.obj) := by
  change (𝟙 _ ≫ γs.hom.app _ ≫ 𝟙 _) ≫ DerivedCategory.Q.map (𝟙 _ ≫ _) = _
  exact (congrArg (· ≫ _) ((Category.id_comp _).trans (Category.comp_id _))).trans
    (congrArg (fun φ => γs.hom.app _ ≫ DerivedCategory.Q.map φ) (Category.id_comp _))

omit [HasDerivedCategory C] [HasDerivedCategory C'] [HasKInjectiveResolutions C]
  [HasKInjectiveResolutions C'] in
/-- The third component of the exchange on K-injective complexes is the image of the morphism of
mapping cones given by `a` and `b`. -/
theorem kInjectiveConeTriangleExchange_app_hom₃ (I : CochainComplex.KInjectives C) :
    ((kInjectiveConeTriangleExchange τ τ' t s a b comm γs).app I).hom₃ =
      γs.hom.app (CochainComplex.mappingCone
          ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app I.obj)) ≫
        DerivedCategory.Q.map ((mappingConeTriangleExchange τ τ' t s a b comm).app I.obj).hom₃ := by
  change (𝟙 _ ≫ γs.hom.app _ ≫ 𝟙 _) ≫ DerivedCategory.Q.map _ = _
  exact congrArg (· ≫ _) ((Category.id_comp _).trans (Category.comp_id _))

/-- The exchange of derived cone triangles on the image of a K-injective complex, followed by the
identification of the target with the image of a mapping cone triangle. -/
theorem derivedConeTriangleExchange_app_comp (I : CochainComplex C ℤ) [I.IsKInjective] :
    (derivedConeTriangleExchange τ τ' t s a b comm γt γs).app (DerivedCategory.Q.obj I) ≫
        (derivedConeTriangle τ').map (γt.hom.app I) ≫
        (derivedConeTriangleFac τ').hom.app
          ((kInjectivesMap t).obj (CochainComplex.KInjectives.mk I)) =
      Ls.mapTriangle.map
          ((derivedConeTriangleFac τ).hom.app (CochainComplex.KInjectives.mk I)) ≫
        (kInjectiveConeTriangleExchange τ τ' t s a b comm γs).app
          (CochainComplex.KInjectives.mk I) := by
  have h : (derivedConeTriangle τ').map (γt.hom.app I) ≫
      (derivedConeTriangleFac τ').hom.app
        ((kInjectivesMap t).obj (CochainComplex.KInjectives.mk I)) =
      (exchangeTargetIso τ' t γt).hom.app (CochainComplex.KInjectives.mk I) := rfl
  rw [h, derivedConeTriangleExchange_app, Category.assoc, Category.assoc, Iso.inv_hom_id_app,
    Category.comp_id]

/-- The third component of the exchange of derived cone triangles on the image of a K-injective
complex. -/
theorem derivedConeTriangleExchange_app_hom₃ (I : CochainComplex C ℤ) [I.IsKInjective] :
    ((derivedConeTriangleExchange τ τ' t s a b comm γt γs).app (DerivedCategory.Q.obj I)).hom₃ ≫
        ((derivedConeTriangle τ').map (γt.hom.app I)).hom₃ ≫
        ((derivedConeTriangleFac τ').hom.app
          ((kInjectivesMap t).obj (CochainComplex.KInjectives.mk I))).hom₃ =
      Ls.map ((derivedConeTriangleFac τ).hom.app (CochainComplex.KInjectives.mk I)).hom₃ ≫
        γs.hom.app (CochainComplex.mappingCone
          ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app I)) ≫
        DerivedCategory.Q.map ((mappingConeTriangleExchange τ τ' t s a b comm).app I).hom₃ := by
  refine (congrArg TriangleMorphism.hom₃
    (derivedConeTriangleExchange_app_comp τ τ' t s a b comm γt γs I)).trans ?_
  exact congrArg (_ ≫ ·) (kInjectiveConeTriangleExchange_app_hom₃ τ τ' t s a b comm γs _)

end Derived

end Exchange

private lemma chain_assemble {𝒞 : Type*} [Category* 𝒞] {X₀ X₁ X₂ X₃ Y₁ Y₂ Y₃ Y₄ Z : 𝒞}
    {h₃ : X₀ ⟶ X₁} {m₃ : X₁ ⟶ X₂} {mu : X₂ ⟶ X₃} {u : X₀ ⟶ Y₁} {h₁₂ : Y₁ ⟶ Z}
    {s₁h₂ : Y₁ ⟶ Y₂} {s₁m₂ : Y₂ ⟶ Y₃} {h₁ : Y₃ ⟶ Y₄} {m₁ : Y₄ ⟶ X₃} {hs : Y₂ ⟶ Z}
    {mus : X₁ ⟶ Z} {ms : Z ⟶ Y₄}
    (i : m₃ ≫ mu = mus ≫ ms ≫ m₁) (ii : h₃ ≫ mus = u ≫ h₁₂) (iii : h₁₂ = s₁h₂ ≫ hs)
    (iv : s₁m₂ ≫ h₁ = hs ≫ ms) :
    (h₃ ≫ m₃) ≫ mu = u ≫ (s₁h₂ ≫ s₁m₂) ≫ h₁ ≫ m₁ := by
  rw [Category.assoc, i, reassoc_of% ii, iii]
  simp only [Category.assoc]
  rw [reassoc_of% iv]

private lemma comp_assemble {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (G : 𝒞 ⥤ 𝒟)
    {U₀ U₁ U₂ U₃ U₄ U₅ U₆ U₇ V₁ V₂ V₃ V₄ : 𝒟} {W₀ W₁ W₂ W₃ W₄ W₅ : 𝒞}
    {A₃ : U₀ ⟶ U₁} {C₃ : U₁ ⟶ U₂} {s₁ : U₂ ⟶ U₃} {s₂ : U₃ ⟶ U₄} {ρ : U₄ ⟶ U₅}
    {g₃ : U₁ ⟶ U₆} {gu : U₆ ⟶ U₄} {ρ₃ : U₆ ⟶ U₇} {q : U₇ ⟶ U₅}
    {L : U₀ ⟶ G.obj W₀} {A₂ : W₀ ⟶ W₁} {A₁ : G.obj W₁ ⟶ U₂} {c : W₁ ⟶ W₂}
    {B₁ : G.obj W₂ ⟶ U₃} {ρ₁ : W₂ ⟶ W₃} {γ₁ : G.obj W₃ ⟶ V₁} {Q₁ : V₁ ⟶ U₅}
    {x₀ : U₀ ⟶ V₂} {γ₃ : V₂ ⟶ V₃} {Q₃ : V₃ ⟶ U₇} {ρ₀ : W₀ ⟶ W₄} {γ₂ : W₄ ⟶ W₅}
    {Q₂ : W₅ ⟶ W₃} {cY : V₂ ⟶ G.obj W₄} {γ₁' : G.obj W₅ ⟶ V₄} {Qs : V₄ ⟶ V₁}
    {Qu : V₃ ⟶ V₄}
    (h1 : C₃ ≫ s₁ ≫ s₂ = g₃ ≫ gu) (h2 : gu ≫ ρ = ρ₃ ≫ q) (h3 : G.map c ≫ B₁ = A₁ ≫ s₁)
    (P₃ : A₃ ≫ g₃ ≫ ρ₃ = x₀ ≫ γ₃ ≫ Q₃) (P₂ : A₂ ≫ c ≫ ρ₁ = ρ₀ ≫ γ₂ ≫ Q₂)
    (P₁ : B₁ ≫ s₂ ≫ ρ = G.map ρ₁ ≫ γ₁ ≫ Q₁) (hn : L ≫ G.map ρ₀ = x₀ ≫ cY)
    (hγn : G.map Q₂ ≫ γ₁ = γ₁' ≫ Qs) (hγs : cY ≫ G.map γ₂ ≫ γ₁' = γ₃ ≫ Qu)
    (hc : Q₃ ≫ q = Qu ≫ Qs ≫ Q₁) :
    (A₃ ≫ C₃) ≫ s₁ ≫ s₂ ≫ ρ = (L ≫ G.map A₂ ≫ A₁) ≫ s₁ ≫ s₂ ≫ ρ := by
  have e₁ : (A₃ ≫ C₃) ≫ s₁ ≫ s₂ ≫ ρ = x₀ ≫ γ₃ ≫ Qu ≫ Qs ≫ Q₁ := by
    simp only [Category.assoc]
    rw [reassoc_of% h1, h2, reassoc_of% P₃, hc]
  have e₂ : (L ≫ G.map A₂ ≫ A₁) ≫ s₁ ≫ s₂ ≫ ρ = x₀ ≫ γ₃ ≫ Qu ≫ Qs ≫ Q₁ := by
    simp only [Category.assoc]
    rw [← reassoc_of% h3, P₁, ← G.map_comp_assoc, ← G.map_comp_assoc, Category.assoc, P₂,
      G.map_comp_assoc, reassoc_of% hn, G.map_comp_assoc, reassoc_of% hγn, reassoc_of% hγs]
  rw [e₁, e₂]

section Composition

variable {C₀ D₀ C₁ D₁ C₂ D₂ : Type*} [Category* C₀] [Category* D₀] [Category* C₁]
  [Category* D₁] [Category* C₂] [Category* D₂] [Abelian C₀] [Abelian D₀] [Abelian C₁]
  [Abelian D₁] [Abelian C₂] [Abelian D₂]
  {F₀ G₀ : C₀ ⥤ D₀} [F₀.Additive] [G₀.Additive] (τ₀ : F₀ ⟶ G₀)
  {F₁ G₁ : C₁ ⥤ D₁} [F₁.Additive] [G₁.Additive] (τ₁ : F₁ ⟶ G₁)
  {F₂ G₂ : C₂ ⥤ D₂} [F₂.Additive] [G₂.Additive] (τ₂ : F₂ ⟶ G₂)
  (t₂ : C₀ ⥤ C₁) [t₂.Additive] (s₂ : D₀ ⥤ D₁) [s₂.Additive]
  (a₂ : F₀ ⋙ s₂ ⟶ t₂ ⋙ F₁) (b₂ : G₀ ⋙ s₂ ⟶ t₂ ⋙ G₁)
  (comm₂ : Functor.whiskerRight τ₀ s₂ ≫ b₂ = a₂ ≫ Functor.whiskerLeft t₂ τ₁)
  (t₁ : C₁ ⥤ C₂) [t₁.Additive] (s₁ : D₁ ⥤ D₂) [s₁.Additive]
  (a₁ : F₁ ⋙ s₁ ⟶ t₁ ⋙ F₂) (b₁ : G₁ ⋙ s₁ ⟶ t₁ ⋙ G₂)
  (comm₁ : Functor.whiskerRight τ₁ s₁ ≫ b₁ = a₁ ≫ Functor.whiskerLeft t₁ τ₂)
  (t₃ : C₀ ⥤ C₂) [t₃.Additive] (s₃ : D₀ ⥤ D₂) [s₃.Additive]
  (a₃ : F₀ ⋙ s₃ ⟶ t₃ ⋙ F₂) (b₃ : G₀ ⋙ s₃ ⟶ t₃ ⋙ G₂)
  (comm₃ : Functor.whiskerRight τ₀ s₃ ≫ b₃ = a₃ ≫ Functor.whiskerLeft t₃ τ₂)
  (ut : t₃ ⟶ t₂ ⋙ t₁) (us : s₃ ⟶ s₂ ⋙ s₁)

/-- **Composition of exchanges of mapping cones**, third component: if the data `(a₃, b₃)` is
the composite of `(a₂, b₂)` and `(a₁, b₁)` through `ut : t₃ ⟶ t₂ ⋙ t₁` and
`us : s₃ ⟶ s₂ ⋙ s₁`, the morphisms of mapping cones compose accordingly. -/
theorem mappingConeTriangleExchange_comp_hom₃
    (ha : ∀ M, a₃.app M ≫ F₂.map (ut.app M) =
      us.app (F₀.obj M) ≫ s₁.map (a₂.app M) ≫ a₁.app (t₂.obj M))
    (hb : ∀ M, b₃.app M ≫ G₂.map (ut.app M) =
      us.app (G₀.obj M) ≫ s₁.map (b₂.app M) ≫ b₁.app (t₂.obj M))
    (K : CochainComplex C₀ ℤ) :
    ((mappingConeTriangleExchange τ₀ τ₂ t₃ s₃ a₃ b₃ comm₃).app K).hom₃ ≫
        ((mappingConeTriangleFunctor τ₂).map
          ((NatTrans.mapHomologicalComplex ut (ComplexShape.up ℤ)).app K)).hom₃ =
      (NatTrans.mapHomologicalComplex us (ComplexShape.up ℤ)).app
          (CochainComplex.mappingCone
            ((NatTrans.mapHomologicalComplex τ₀ (ComplexShape.up ℤ)).app K)) ≫
        (s₁.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((mappingConeTriangleExchange τ₀ τ₁ t₂ s₂ a₂ b₂ comm₂).app K).hom₃ ≫
        ((mappingConeTriangleExchange τ₁ τ₂ t₁ s₁ a₁ b₁ comm₁).app
          ((t₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).hom₃ := by
  have hA : (NatTrans.mapHomologicalComplex a₃ (ComplexShape.up ℤ)).app K ≫
      (F₂.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex ut (ComplexShape.up ℤ)).app K) =
      (NatTrans.mapHomologicalComplex us (ComplexShape.up ℤ)).app
          ((F₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        (s₁.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((NatTrans.mapHomologicalComplex a₂ (ComplexShape.up ℤ)).app K) ≫
        (NatTrans.mapHomologicalComplex a₁ (ComplexShape.up ℤ)).app
          ((t₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
    HomologicalComplex.hom_ext _ _ fun n => ha (K.X n)
  have hB : (NatTrans.mapHomologicalComplex b₃ (ComplexShape.up ℤ)).app K ≫
      (G₂.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex ut (ComplexShape.up ℤ)).app K) =
      (NatTrans.mapHomologicalComplex us (ComplexShape.up ℤ)).app
          ((G₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        (s₁.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((NatTrans.mapHomologicalComplex b₂ (ComplexShape.up ℤ)).app K) ≫
        (NatTrans.mapHomologicalComplex b₁ (ComplexShape.up ℤ)).app
          ((t₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
    HomologicalComplex.hom_ext _ _ fun n => hb (K.X n)
  have cus := (NatTrans.mapHomologicalComplex us (ComplexShape.up ℤ)).naturality
    ((NatTrans.mapHomologicalComplex τ₀ (ComplexShape.up ℤ)).app K)
  have cs := mapHomologicalComplex_map_comm s₁ _ _ _ _ (exchange_comm τ₀ τ₁ t₂ s₂ a₂ b₂ comm₂ K)
  have c₁ := exchange_comm τ₁ τ₂ t₁ s₁ a₁ b₁ comm₁
    ((t₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
  have i := (CochainComplex.mappingCone.map_comp _ _ _ _ _
      (exchange_comm τ₀ τ₂ t₃ s₃ a₃ b₃ comm₃ K) _ _
      ((NatTrans.mapHomologicalComplex τ₂ (ComplexShape.up ℤ)).naturality
        ((NatTrans.mapHomologicalComplex ut (ComplexShape.up ℤ)).app K)).symm).symm.trans
    ((mappingCone_map_congr' _ _ hA hB _ (comp_comm cus (comp_comm cs c₁))).trans
      ((CochainComplex.mappingCone.map_comp _ _ _ _ _ cus _ _ (comp_comm cs c₁)).trans
        (congrArg (_ ≫ ·) (CochainComplex.mappingCone.map_comp _ _ _ _ _ cs _ _ c₁))))
  refine (chain_assemble i
    (mapHomologicalComplexIso_hom_natTrans
      ((NatTrans.mapHomologicalComplex τ₀ (ComplexShape.up ℤ)).app K) us).symm
    (mapHomologicalComplexIso_hom_comp
      ((NatTrans.mapHomologicalComplex τ₀ (ComplexShape.up ℤ)).app K) s₂ s₁)
    (mapHomologicalComplexIso_hom_naturality s₁ _ _ _ _
      (exchange_comm τ₀ τ₁ t₂ s₂ a₂ b₂ comm₂ K))).trans ?_
  exact congrArg (fun x => _ ≫ x ≫ _)
    ((s₁.mapHomologicalComplex (ComplexShape.up ℤ)).map_comp _ _).symm

variable [HasDerivedCategory C₀] [HasDerivedCategory D₀] [HasDerivedCategory C₁]
  [HasDerivedCategory D₁] [HasDerivedCategory C₂] [HasDerivedCategory D₂]
  [HasKInjectiveResolutions C₀] [HasKInjectiveResolutions C₁] [HasKInjectiveResolutions C₂]
  [t₂.PreservesKInjectiveComplexes] [t₁.PreservesKInjectiveComplexes]
  [t₃.PreservesKInjectiveComplexes]
  {Lt₂ : DerivedCategory C₀ ⥤ DerivedCategory C₁}
  (γt₂ : DerivedCategory.Q ⋙ Lt₂ ≅
    t₂.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  {Ls₂ : DerivedCategory D₀ ⥤ DerivedCategory D₁} [Ls₂.CommShift ℤ]
  (γs₂ : DerivedCategory.Q ⋙ Ls₂ ≅
    s₂.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [NatTrans.CommShift γs₂.hom ℤ]
  {Lt₁ : DerivedCategory C₁ ⥤ DerivedCategory C₂}
  (γt₁ : DerivedCategory.Q ⋙ Lt₁ ≅
    t₁.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  {Ls₁ : DerivedCategory D₁ ⥤ DerivedCategory D₂} [Ls₁.CommShift ℤ]
  (γs₁ : DerivedCategory.Q ⋙ Ls₁ ≅
    s₁.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [NatTrans.CommShift γs₁.hom ℤ]
  {Lt₃ : DerivedCategory C₀ ⥤ DerivedCategory C₂}
  (γt₃ : DerivedCategory.Q ⋙ Lt₃ ≅
    t₃.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  {Ls₃ : DerivedCategory D₀ ⥤ DerivedCategory D₂} [Ls₃.CommShift ℤ]
  (γs₃ : DerivedCategory.Q ⋙ Ls₃ ≅
    s₃.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [NatTrans.CommShift γs₃.hom ℤ]
  (cLt : Lt₃ ⟶ Lt₂ ⋙ Lt₁) (cLs : Ls₃ ⟶ Ls₂ ⋙ Ls₁)

/-- **Composition of exchanges of derived cone triangles**, third component: if the chain-level
data of the third exchange is the composite of the data of the first two (`ha`, `hb`), and the
comparisons `cLt : Lt₃ ⟶ Lt₂ ⋙ Lt₁` and `cLs : Ls₃ ⟶ Ls₂ ⋙ Ls₁` are computed on complexes by
`ut` and `us` (`hγt`, `hγs`), then the third components of the exchanges compose accordingly. -/
theorem derivedConeTriangleExchange_comp_hom₃
    (ha : ∀ M, a₃.app M ≫ F₂.map (ut.app M) =
      us.app (F₀.obj M) ≫ s₁.map (a₂.app M) ≫ a₁.app (t₂.obj M))
    (hb : ∀ M, b₃.app M ≫ G₂.map (ut.app M) =
      us.app (G₀.obj M) ≫ s₁.map (b₂.app M) ≫ b₁.app (t₂.obj M))
    (hγt : ∀ K : CochainComplex C₀ ℤ, cLt.app (DerivedCategory.Q.obj K) ≫
        Lt₁.map (γt₂.hom.app K) ≫
          γt₁.hom.app ((t₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
      γt₃.hom.app K ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex ut (ComplexShape.up ℤ)).app K))
    (hγs : ∀ K : CochainComplex D₀ ℤ, cLs.app (DerivedCategory.Q.obj K) ≫
        Ls₁.map (γs₂.hom.app K) ≫
          γs₁.hom.app ((s₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
      γs₃.hom.app K ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex us (ComplexShape.up ℤ)).app K))
    (X : DerivedCategory C₀) :
    ((derivedConeTriangleExchange τ₀ τ₂ t₃ s₃ a₃ b₃ comm₃ γt₃ γs₃).app X).hom₃ ≫
        ((derivedConeTriangle τ₂).map (cLt.app X)).hom₃ =
      cLs.app ((derivedConeTriangle τ₀).obj X).obj₃ ≫
        Ls₁.map ((derivedConeTriangleExchange τ₀ τ₁ t₂ s₂ a₂ b₂ comm₂ γt₂ γs₂).app X).hom₃ ≫
        ((derivedConeTriangleExchange τ₁ τ₂ t₁ s₁ a₁ b₁ comm₁ γt₁ γs₁).app (Lt₂.obj X)).hom₃ := by
  let E₁ := derivedConeTriangleExchange τ₁ τ₂ t₁ s₁ a₁ b₁ comm₁ γt₁ γs₁
  let E₂ := derivedConeTriangleExchange τ₀ τ₁ t₂ s₂ a₂ b₂ comm₂ γt₂ γs₂
  let E₃ := derivedConeTriangleExchange τ₀ τ₂ t₃ s₃ a₃ b₃ comm₃ γt₃ γs₃
  have key : ∀ (I : CochainComplex C₀ ℤ) [I.IsKInjective],
      (E₃.app (DerivedCategory.Q.obj I)).hom₃ ≫
          ((derivedConeTriangle τ₂).map (cLt.app (DerivedCategory.Q.obj I))).hom₃ =
        cLs.app ((derivedConeTriangle τ₀).obj (DerivedCategory.Q.obj I)).obj₃ ≫
          Ls₁.map (E₂.app (DerivedCategory.Q.obj I)).hom₃ ≫
          (E₁.app (Lt₂.obj (DerivedCategory.Q.obj I))).hom₃ := by
    intro I _
    let I₂ := (t₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj I
    let e : (derivedConeTriangle τ₂).obj (Lt₁.obj (Lt₂.obj (DerivedCategory.Q.obj I))) ≅
        (kInjectiveConeTriangle τ₂).obj
          ((kInjectivesMap t₁).obj ((kInjectivesMap t₂).obj (CochainComplex.KInjectives.mk I))) :=
      (derivedConeTriangle τ₂).mapIso (Lt₁.mapIso (γt₂.app I)) ≪≫
        (derivedConeTriangle τ₂).mapIso (γt₁.app I₂) ≪≫
        (derivedConeTriangleFac τ₂).app
          ((kInjectivesMap t₁).obj ((kInjectivesMap t₂).obj (CochainComplex.KInjectives.mk I)))
    refine (cancel_mono (Triangle.π₃.mapIso e).hom).1 ?_
    have hS : (Triangle.π₃.mapIso e).hom =
        ((derivedConeTriangle τ₂).map (Lt₁.map (γt₂.hom.app I))).hom₃ ≫
          ((derivedConeTriangle τ₂).map (γt₁.hom.app I₂)).hom₃ ≫
          ((derivedConeTriangleFac τ₂).hom.app ((kInjectivesMap t₁).obj
            ((kInjectivesMap t₂).obj (CochainComplex.KInjectives.mk I)))).hom₃ := rfl
    -- the comparison of the total spaces on complexes
    have h1 : ((derivedConeTriangle τ₂).map (cLt.app (DerivedCategory.Q.obj I))).hom₃ ≫
        ((derivedConeTriangle τ₂).map (Lt₁.map (γt₂.hom.app I))).hom₃ ≫
        ((derivedConeTriangle τ₂).map (γt₁.hom.app I₂)).hom₃ =
        ((derivedConeTriangle τ₂).map (γt₃.hom.app I)).hom₃ ≫
          ((derivedConeTriangle τ₂).map (DerivedCategory.Q.map
            ((NatTrans.mapHomologicalComplex ut (ComplexShape.up ℤ)).app I))).hom₃ := by
      have h := congrArg (fun f => ((derivedConeTriangle τ₂).map f).hom₃) (hγt I)
      simpa only [Functor.map_comp, comp_hom₃] using h
    let fu : (kInjectivesMap t₃).obj (CochainComplex.KInjectives.mk I) ⟶
        (kInjectivesMap t₁).obj ((kInjectivesMap t₂).obj (CochainComplex.KInjectives.mk I)) :=
      ObjectProperty.homMk ((NatTrans.mapHomologicalComplex ut (ComplexShape.up ℤ)).app I)
    have h2 := congrArg TriangleMorphism.hom₃ ((derivedConeTriangleFac τ₂).hom.naturality fu)
    simp only [comp_hom₃] at h2
    have h3 := congrArg TriangleMorphism.hom₃ (E₁.naturality (γt₂.hom.app I))
    simp only [comp_hom₃] at h3
    have P₃ := derivedConeTriangleExchange_app_hom₃ τ₀ τ₂ t₃ s₃ a₃ b₃ comm₃ γt₃ γs₃ I
    have P₂ := derivedConeTriangleExchange_app_hom₃ τ₀ τ₁ t₂ s₂ a₂ b₂ comm₂ γt₂ γs₂ I
    have P₁ := derivedConeTriangleExchange_app_hom₃ τ₁ τ₂ t₁ s₁ a₁ b₁ comm₁ γt₁ γs₁ I₂
    have hn := (cLs.naturality
      ((derivedConeTriangleFac τ₀).hom.app (CochainComplex.KInjectives.mk I)).hom₃).symm
    have hγn := γs₁.hom.naturality
      ((mappingConeTriangleExchange τ₀ τ₁ t₂ s₂ a₂ b₂ comm₂).app I).hom₃
    have hc := mappingConeTriangleExchange_comp_hom₃ τ₀ τ₁ τ₂ t₂ s₂ a₂ b₂ comm₂ t₁ s₁ a₁ b₁ comm₁
      t₃ s₃ a₃ b₃ comm₃ ut us ha hb I
    have hcQ := (DerivedCategory.Q.map_comp _ _).symm.trans ((congrArg DerivedCategory.Q.map hc).trans
      ((DerivedCategory.Q.map_comp _ _).trans
        (congrArg (_ ≫ ·) (DerivedCategory.Q.map_comp _ _))))
    rw [hS]
    exact comp_assemble Ls₁ h1 h2 h3 P₃ P₂ P₁ hn hγn (hγs _) hcQ
  have hφψ := natTrans_ext_kInjective
    (φ := Functor.whiskerRight E₃ Triangle.π₃ ≫
      Functor.whiskerRight (Functor.whiskerRight cLt (derivedConeTriangle τ₂)) Triangle.π₃)
    (ψ := (Functor.whiskerLeft (derivedConeTriangle τ₀ ⋙ Triangle.π₃) cLs ≫
      Functor.whiskerRight (Functor.whiskerRight E₂ Triangle.π₃) Ls₁ ≫
      Functor.whiskerLeft Lt₂ (Functor.whiskerRight E₁ Triangle.π₃) :
        (derivedConeTriangle τ₀ ⋙ Ls₃.mapTriangle) ⋙ Triangle.π₃ ⟶
          ((Lt₂ ⋙ Lt₁) ⋙ derivedConeTriangle τ₂) ⋙ Triangle.π₃)) (fun I _ => key I)
  exact congr_app hφψ X

end Composition

end Langlands.DerivedCone
