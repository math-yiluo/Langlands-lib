import Langlands.CategoryTheory.DerivedConeExchange

/-!
# Shifts of derived cone triangles

For a natural transformation `τ : F ⟶ G` of additive functors between abelian categories, the
derived cone triangles `derivedConeTriangle τ` (module `Langlands.CategoryTheory.DerivedConeTriangle`)
commute with the shifts: `derivedConeTriangleShiftIso τ n` is a natural isomorphism
`shiftFunctor n ⋙ derivedConeTriangle τ ≅ derivedConeTriangle τ ⋙ Triangle.shiftFunctor n`.

On complexes, `mappingConeTriangleShiftIso τ n` composes the shift compatibilities of `F` and `G`
on complexes with the inverse of Mathlib's `CochainComplex.mappingCone.shiftTriangleIso`; its
naturality rests on `mappingCone_shiftIso_hom_naturality`. The derived isomorphism is descended
from it along K-injective complexes with `Localization.liftNatIso`.

* `derivedConeTriangleExchange_shift`: the isomorphism is compatible with the exchanges
  `derivedConeTriangleExchange` (module `Langlands.CategoryTheory.DerivedConeExchange`), when the
  comparison isomorphisms `γt` and `γs` of the derived functors commute with the shifts. The proof
  checks the identity on complexes (`mappingConeTriangleExchange_shift`) and on K-injective
  representatives, and extends it with `natTrans_ext_kInjective`.
* `derivedConeTriangleShiftIso_hom₁` and `derivedConeTriangleShiftIso_hom₂`: under
  identifications of the first two vertices with functors `LF`, given on K-injective complexes by
  maps compatible with the shifts, the first two components are the shift compatibilities of
  `LF`. For the second vertex the shift must satisfy `n.negOnePow = 1`, because Mathlib's shifted
  mapping cone triangle multiplies the second component by `(-1)^n`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Pretriangulated

namespace Langlands.DerivedCone

section MappingConeShift

open CochainComplex CochainComplex.HomComplex

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂)
  (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) (n : ℤ)

omit [HasBinaryBiproducts C] in
include comm in
/-- The shift of a commutative square of complexes commutes. -/
theorem shift_map_comm : φ₁⟦n⟧' ≫ b⟦n⟧' = a⟦n⟧' ≫ φ₂⟦n⟧' := by
  rw [← Functor.map_comp, comm, Functor.map_comp]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism `(mappingCone φ)⟦n⟧ ≅ mappingCone (φ⟦n⟧')` is natural in commutative
squares. -/
theorem mappingCone_shiftIso_hom_naturality :
    (mappingCone.shiftIso φ₁ n).hom ≫
        mappingCone.map (φ₁⟦n⟧') (φ₂⟦n⟧') (a⟦n⟧') (b⟦n⟧') (shift_map_comm φ₁ φ₂ a b comm n) =
      (mappingCone.map φ₁ φ₂ a b comm)⟦n⟧' ≫ (mappingCone.shiftIso φ₂ n).hom := by
  ext p
  dsimp
  simp only [mappingCone.ext_to_iff _ _ (p + 1) rfl, mappingCone.ext_from_iff _ (p + 1 + n) (p + n) (by lia),
    mappingCone.shiftIso, mappingCone.map, Category.assoc,
    mappingCone.desc_f _ _ _ _ p (p + 1) rfl]
  simp [Cochain.zero_cochain_comp_v, Cochain.shift_v', Cochain.units_smul_v]


/-- The morphism of mapping cone triangles given by identities is the identity. -/
theorem triangleMap_id {K L : CochainComplex C ℤ} (φ : K ⟶ L) (comm : φ ≫ 𝟙 L = 𝟙 K ≫ φ) :
    mappingCone.triangleMap φ φ (𝟙 K) (𝟙 L) comm = 𝟙 _ :=
  Triangle.hom_ext _ _ rfl rfl (mappingCone.map_id φ)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism `(triangle φ)⟦n⟧ ≅ triangle (φ⟦n⟧')` is natural in commutative squares. -/
theorem shiftTriangleIso_hom_naturality :
    (Triangle.shiftFunctor _ n).map (mappingCone.triangleMap φ₁ φ₂ a b comm) ≫
        (mappingCone.shiftTriangleIso φ₂ n).hom =
      (mappingCone.shiftTriangleIso φ₁ n).hom ≫
        mappingCone.triangleMap (φ₁⟦n⟧') (φ₂⟦n⟧') (a⟦n⟧') (b⟦n⟧')
          (shift_map_comm φ₁ φ₂ a b comm n) := by
  refine Triangle.hom_ext _ _ ?_ ?_ ?_
  · dsimp [mappingCone.shiftTriangleIso, mappingCone.triangleMap]
    simp
  · dsimp [mappingCone.shiftTriangleIso, mappingCone.triangleMap]
    simp
  · exact (mappingCone_shiftIso_hom_naturality φ₁ φ₂ a b comm n).symm

end MappingConeShift

section ChainShift

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G) (n : ℤ)

/-- The morphisms of complexes `τ_K : F K ⟶ G K` commute with the shifts. -/
theorem mapHomologicalComplex_shift_comm (K : CochainComplex C ℤ) :
    (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app (K⟦n⟧) ≫
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app K =
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app K ≫
        ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app K)⟦n⟧' :=
  (NatTrans.shift_app_comm (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)) n K).symm

/-- The inverse square of `mapHomologicalComplex_shift_comm`. -/
theorem mapHomologicalComplex_shift_comm_inv (K : CochainComplex C ℤ) :
    ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app K)⟦n⟧' ≫
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).inv.app K =
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).inv.app K ≫
        (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app (K⟦n⟧) :=
  iso_comm_symm (((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).app K)
    (((G.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).app K)
    (mapHomologicalComplex_shift_comm τ n K)

/-- The mapping cone triangle of `τ_{K[n]}` is isomorphic to the mapping cone triangle of
`τ_K⟦n⟧`, by the shift compatibilities of `F` and `G` on complexes. -/
def mappingConeTriangleShiftCompIso (K : CochainComplex C ℤ) :
    (mappingConeTriangleFunctor τ).obj (K⟦n⟧) ≅
      CochainComplex.mappingCone.triangle
        (((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app K)⟦n⟧') where
  hom := CochainComplex.mappingCone.triangleMap _ _
    (((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app K)
    (((G.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app K)
    (mapHomologicalComplex_shift_comm τ n K)
  inv := CochainComplex.mappingCone.triangleMap _ _
    (((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).inv.app K)
    (((G.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).inv.app K)
    (mapHomologicalComplex_shift_comm_inv τ n K)
  hom_inv_id := (triangleMap_comp _ _ _ _ _ _ _ _ _
      (paste₂ (mapHomologicalComplex_shift_comm τ n K) (mapHomologicalComplex_shift_comm_inv τ n K))).trans
    ((triangleMap_congr _ _ (Iso.hom_inv_id_app _ _) (Iso.hom_inv_id_app _ _) _
      (by simp)).trans (triangleMap_id _ _))
  inv_hom_id := (triangleMap_comp _ _ _ _ _ _ _ _ _
      (paste₂ (mapHomologicalComplex_shift_comm_inv τ n K) (mapHomologicalComplex_shift_comm τ n K))).trans
    ((triangleMap_congr _ _ (Iso.inv_hom_id_app _ _) (Iso.inv_hom_id_app _ _) _
      (by simp)).trans (triangleMap_id _ _))

/-- The comparison `mappingConeTriangleShiftCompIso` is natural in the complex. -/
theorem mappingConeTriangleShiftCompIso_hom_naturality {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    (mappingConeTriangleFunctor τ).map (f⟦n⟧') ≫ (mappingConeTriangleShiftCompIso τ n L).hom =
      (mappingConeTriangleShiftCompIso τ n K).hom ≫
        CochainComplex.mappingCone.triangleMap _ _
          (((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f)⟦n⟧')
          (((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f)⟦n⟧')
          (shift_map_comm _ _ _ _
            ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).naturality f).symm n) := by
  have hF := ((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.naturality f
  have hG := ((G.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.naturality f
  refine (triangleMap_comp _ _ _ _ _ _ _ _ _ ?_).trans
    ((triangleMap_congr _ _ hF hG _ ?_).trans (triangleMap_comp _ _ _ _ _ _ _ _ _ ?_).symm)
  · exact paste₂ ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).naturality
      (f⟦n⟧')).symm (mapHomologicalComplex_shift_comm τ n L)
  · exact paste₂ (mapHomologicalComplex_shift_comm τ n K)
      (shift_map_comm _ _ _ _
        ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).naturality f).symm n)
  · exact paste₂ (mapHomologicalComplex_shift_comm τ n K)
      (shift_map_comm _ _ _ _
        ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).naturality f).symm n)

/-- **The mapping cone triangles of `τ` commute with the shifts**, on complexes: the composite of
`mappingConeTriangleShiftCompIso` and the inverse of Mathlib's `mappingCone.shiftTriangleIso`. -/
def mappingConeTriangleShiftIso :
    shiftFunctor (CochainComplex C ℤ) n ⋙ mappingConeTriangleFunctor τ ≅
      mappingConeTriangleFunctor τ ⋙ Triangle.shiftFunctor (CochainComplex D ℤ) n :=
  NatIso.ofComponents
    (fun K => mappingConeTriangleShiftCompIso τ n K ≪≫
      (CochainComplex.mappingCone.shiftTriangleIso _ n).symm)
    (fun f => paste₂ (mappingConeTriangleShiftCompIso_hom_naturality τ n f)
      (iso_comm_symm _ _ (shiftTriangleIso_hom_naturality _ _ _ _ _ n)))

end ChainShift

section ExchangeShift

open CochainComplex

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [Abelian C] [Abelian D] [Abelian C'] [Abelian D']
  {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G)
  {F' G' : C' ⥤ D'} [F'.Additive] [G'.Additive] (τ' : F' ⟶ G')
  (t : C ⥤ C') [t.Additive] (s : D ⥤ D') [s.Additive]
  (a : F ⋙ s ⟶ t ⋙ F') (b : G ⋙ s ⟶ t ⋙ G')
  (comm : Functor.whiskerRight τ s ≫ b = a ≫ Functor.whiskerLeft t τ') (n : ℤ)

attribute [reassoc] inl_v_mapHomologicalComplexIso_inv inr_f_mapHomologicalComplexIso_inv

omit [Abelian C] in
/-- The image under `s` of the left inclusion of a mapping cone, followed by Mathlib's comparison
`mappingCone.mapHomologicalComplexIso`, is the left inclusion of the mapping cone of the image. -/
@[reassoc]
theorem map_inl_v_mapHomologicalComplexIso_hom {K L : CochainComplex D ℤ} (φ : K ⟶ L)
    (p q : ℤ) (hpq : p + (-1) = q) :
    s.map ((mappingCone.inl φ).v p q hpq) ≫ (mappingCone.mapHomologicalComplexIso φ s).hom.f q =
      (mappingCone.inl ((s.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)).v p q hpq := by
  dsimp [mappingCone.mapHomologicalComplexIso]
  rw [mappingCone.mapHomologicalComplexXIso_eq φ s q p (by lia),
    mappingCone.mapHomologicalComplexXIso'_hom]
  simp [← CategoryTheory.Functor.map_comp_assoc]

omit [Abelian C] in
/-- The image under `s` of the right inclusion of a mapping cone, followed by Mathlib's comparison
`mappingCone.mapHomologicalComplexIso`, is the right inclusion of the mapping cone of the image. -/
@[reassoc]
theorem map_inr_f_mapHomologicalComplexIso_hom {K L : CochainComplex D ℤ} (φ : K ⟶ L) (q : ℤ) :
    s.map ((mappingCone.inr φ).f q) ≫ (mappingCone.mapHomologicalComplexIso φ s).hom.f q =
      (mappingCone.inr ((s.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)).f q := by
  dsimp [mappingCone.mapHomologicalComplexIso]
  rw [mappingCone.mapHomologicalComplexXIso_eq φ s q (q + 1) rfl,
    mappingCone.mapHomologicalComplexXIso'_hom]
  simp [← CategoryTheory.Functor.map_comp_assoc]

omit [Abelian C] [Abelian D'] [s.Additive] in
/-- The image under `s` of `mappingCone.inl_v_desc_f`. -/
@[reassoc]
theorem map_inl_v_desc_f {K L M : CochainComplex D ℤ} (φ : K ⟶ L)
    (α : HomComplex.Cochain K M (-1)) (β : L ⟶ M)
    (eq : HomComplex.δ (-1) 0 α = HomComplex.Cochain.ofHom (φ ≫ β)) (p q : ℤ)
    (h : p + (-1) = q) :
    s.map ((mappingCone.inl φ).v p q h) ≫ s.map ((mappingCone.desc φ α β eq).f q) =
      s.map (α.v p q h) := by
  rw [← CategoryTheory.Functor.map_comp, mappingCone.inl_v_desc_f]

omit [Abelian C] [Abelian D'] [s.Additive] in
/-- The image under `s` of `mappingCone.inr_f_desc_f`. -/
@[reassoc]
theorem map_inr_f_desc_f {K L M : CochainComplex D ℤ} (φ : K ⟶ L)
    (α : HomComplex.Cochain K M (-1)) (β : L ⟶ M)
    (eq : HomComplex.δ (-1) 0 α = HomComplex.Cochain.ofHom (φ ≫ β)) (p : ℤ) :
    s.map ((mappingCone.inr φ).f p) ≫ s.map ((mappingCone.desc φ α β eq).f p) =
      s.map (β.f p) := by
  rw [← CategoryTheory.Functor.map_comp, mappingCone.inr_f_desc_f]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The first component of `mappingConeTriangleExchange_shift`. -/
theorem mappingConeTriangleExchange_shift_hom₁ (I : CochainComplex C ℤ) :
    ((s.mapHomologicalComplex (ComplexShape.up ℤ)).mapTriangle.map
          ((mappingConeTriangleShiftIso τ n).hom.app I) ≫
        ((s.mapHomologicalComplex (ComplexShape.up ℤ)).mapTriangleCommShiftIso n).hom.app
          ((mappingConeTriangleFunctor τ).obj I) ≫
        (Triangle.shiftFunctor (CochainComplex D' ℤ) n).map
          ((mappingConeTriangleExchange τ τ' t s a b comm).app I)).hom₁ =
      ((mappingConeTriangleExchange τ τ' t s a b comm).app (I⟦n⟧) ≫
        (mappingConeTriangleFunctor τ').map
          (((t.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app I) ≫
        (mappingConeTriangleShiftIso τ' n).hom.app
          ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).hom₁ := by
  ext p
  simp [mappingConeTriangleShiftIso, mappingConeTriangleShiftCompIso, mappingConeTriangleExchange,
    mappingConeTriangleFunctor, mappingCone.triangleMap, mappingCone.shiftTriangleIso,
    mappingCone.mapTriangleIso]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The second component of `mappingConeTriangleExchange_shift`. -/
theorem mappingConeTriangleExchange_shift_hom₂ (I : CochainComplex C ℤ) :
    ((s.mapHomologicalComplex (ComplexShape.up ℤ)).mapTriangle.map
          ((mappingConeTriangleShiftIso τ n).hom.app I) ≫
        ((s.mapHomologicalComplex (ComplexShape.up ℤ)).mapTriangleCommShiftIso n).hom.app
          ((mappingConeTriangleFunctor τ).obj I) ≫
        (Triangle.shiftFunctor (CochainComplex D' ℤ) n).map
          ((mappingConeTriangleExchange τ τ' t s a b comm).app I)).hom₂ =
      ((mappingConeTriangleExchange τ τ' t s a b comm).app (I⟦n⟧) ≫
        (mappingConeTriangleFunctor τ').map
          (((t.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app I) ≫
        (mappingConeTriangleShiftIso τ' n).hom.app
          ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).hom₂ := by
  ext p
  simp [mappingConeTriangleShiftIso, mappingConeTriangleShiftCompIso, mappingConeTriangleExchange,
    mappingConeTriangleFunctor, mappingCone.triangleMap, mappingCone.shiftTriangleIso,
    mappingCone.mapTriangleIso]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The third component of `mappingConeTriangleExchange_shift`, checked on the summands of the
mapping cone. -/
theorem mappingConeTriangleExchange_shift_hom₃ (I : CochainComplex C ℤ) :
    ((s.mapHomologicalComplex (ComplexShape.up ℤ)).mapTriangle.map
          ((mappingConeTriangleShiftIso τ n).hom.app I) ≫
        ((s.mapHomologicalComplex (ComplexShape.up ℤ)).mapTriangleCommShiftIso n).hom.app
          ((mappingConeTriangleFunctor τ).obj I) ≫
        (Triangle.shiftFunctor (CochainComplex D' ℤ) n).map
          ((mappingConeTriangleExchange τ τ' t s a b comm).app I)).hom₃ =
      ((mappingConeTriangleExchange τ τ' t s a b comm).app (I⟦n⟧) ≫
        (mappingConeTriangleFunctor τ').map
          (((t.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app I) ≫
        (mappingConeTriangleShiftIso τ' n).hom.app
          ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).hom₃ := by
  rw [← cancel_epi (mappingCone.mapHomologicalComplexIso
    ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app (I⟦n⟧)) s).inv]
  ext p
  rw [mappingCone.ext_from_iff _ (p + 1) p rfl]
  dsimp [mappingConeTriangleShiftIso, mappingConeTriangleShiftCompIso, mappingConeTriangleExchange,
    mappingConeTriangleFunctor, mappingCone.triangleMap, mappingCone.shiftTriangleIso,
    mappingCone.mapTriangleIso]
  simp only [Category.assoc, inl_v_mapHomologicalComplexIso_inv_assoc,
    inr_f_mapHomologicalComplexIso_inv_assoc]
  simp only [mappingCone.map, mappingCone.shiftIso]
  constructor
  · simp [map_inl_v_desc_f_assoc, map_inl_v_mapHomologicalComplexIso_hom_assoc,
      HomComplex.Cochain.shift_v', HomComplex.Cochain.units_smul_v]
  · simp [map_inr_f_desc_f_assoc, map_inr_f_mapHomologicalComplexIso_hom_assoc]

/-- **The exchange of mapping cone triangles commutes with the shifts**, on complexes. -/
theorem mappingConeTriangleExchange_shift (I : CochainComplex C ℤ) :
    (s.mapHomologicalComplex (ComplexShape.up ℤ)).mapTriangle.map
          ((mappingConeTriangleShiftIso τ n).hom.app I) ≫
        ((s.mapHomologicalComplex (ComplexShape.up ℤ)).mapTriangleCommShiftIso n).hom.app
          ((mappingConeTriangleFunctor τ).obj I) ≫
        (Triangle.shiftFunctor (CochainComplex D' ℤ) n).map
          ((mappingConeTriangleExchange τ τ' t s a b comm).app I) =
      (mappingConeTriangleExchange τ τ' t s a b comm).app (I⟦n⟧) ≫
        (mappingConeTriangleFunctor τ').map
          (((t.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app I) ≫
        (mappingConeTriangleShiftIso τ' n).hom.app
          ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
  Triangle.hom_ext _ _ (mappingConeTriangleExchange_shift_hom₁ τ τ' t s a b comm n I)
    (mappingConeTriangleExchange_shift_hom₂ τ τ' t s a b comm n I)
    (mappingConeTriangleExchange_shift_hom₃ τ τ' t s a b comm n I)

end ExchangeShift

section MapTriangleExchangeShift

variable {D D' : Type*} [Category* D] [Category* D'] [Abelian D] [Abelian D']
  (s : D ⥤ D') [s.Additive] (n : ℤ) [HasDerivedCategory D] [HasDerivedCategory D']
  {Ls : DerivedCategory D ⥤ DerivedCategory D'} [Ls.CommShift ℤ]
  (γs : DerivedCategory.Q ⋙ Ls ≅ s.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [NatTrans.CommShift γs.hom ℤ]

/-- The shift compatibility of `γs`, written with the shift compatibilities of the factors. -/
theorem shift_comm_of_commShift (Y : CochainComplex D ℤ) :
    Ls.map ((DerivedCategory.Q.commShiftIso n).hom.app Y) ≫
        (Ls.commShiftIso n).hom.app (DerivedCategory.Q.obj Y) ≫ (γs.hom.app Y)⟦n⟧' =
      γs.hom.app (Y⟦n⟧) ≫
        DerivedCategory.Q.map
          (((s.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app Y) ≫
        (DerivedCategory.Q.commShiftIso n).hom.app
          ((s.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y) := by
  have h := NatTrans.shift_app_comm γs.hom n Y
  rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app] at h
  simpa only [Category.assoc] using h

variable [Ls.Additive]

/-- The comparison `mapTriangleExchangeIso` of images of triangles commutes with the shifts. -/
theorem mapTriangleExchangeIso_commShift (X : Triangle (CochainComplex D ℤ)) :
    Ls.mapTriangle.map ((DerivedCategory.Q.mapTriangleCommShiftIso n).hom.app X) ≫
        (Ls.mapTriangleCommShiftIso n).hom.app (DerivedCategory.Q.mapTriangle.obj X) ≫
        (Triangle.shiftFunctor (DerivedCategory D') n).map
          ((mapTriangleExchangeIso s γs).hom.app X) =
      (mapTriangleExchangeIso s γs).hom.app ((Triangle.shiftFunctor _ n).obj X) ≫
        DerivedCategory.Q.mapTriangle.map
          (((s.mapHomologicalComplex (ComplexShape.up ℤ)).mapTriangleCommShiftIso n).hom.app X) ≫
        (DerivedCategory.Q.mapTriangleCommShiftIso n).hom.app
          ((s.mapHomologicalComplex (ComplexShape.up ℤ)).mapTriangle.obj X) := by
  refine Triangle.hom_ext _ _ ?_ ?_ ?_
  · simp [mapTriangleExchangeIso, Functor.mapTriangleCompIso]
    exact shift_comm_of_commShift s n γs X.obj₁
  · simp [mapTriangleExchangeIso, Functor.mapTriangleCompIso]
    exact shift_comm_of_commShift s n γs X.obj₂
  · simp [mapTriangleExchangeIso, Functor.mapTriangleCompIso]
    exact shift_comm_of_commShift s n γs X.obj₃

end MapTriangleExchangeShift

section DerivedShift

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G) (n : ℤ)
  [HasDerivedCategory C] [HasDerivedCategory D]

variable (C) in
/-- The shift of K-injective complexes. -/
def kInjectivesShift : CochainComplex.KInjectives C ⥤ CochainComplex.KInjectives C :=
  ObjectProperty.lift _ (CochainComplex.KInjectives.ι ⋙ shiftFunctor (CochainComplex C ℤ) n)
    (fun I =>
      haveI : I.obj.IsKInjective := I.property
      (inferInstance : CochainComplex.IsKInjective (I.obj⟦n⟧)))

omit [HasDerivedCategory C] in
/-- The images of the mapping cone triangles of `τ` on K-injective complexes commute with the
shifts. -/
def kInjectiveConeTriangleShiftIso :
    kInjectivesShift C n ⋙ kInjectiveConeTriangle τ ≅
      kInjectiveConeTriangle τ ⋙ Triangle.shiftFunctor (DerivedCategory D) n :=
  NatIso.ofComponents
    (F := kInjectivesShift C n ⋙ kInjectiveConeTriangle τ)
    (G := kInjectiveConeTriangle τ ⋙ Triangle.shiftFunctor (DerivedCategory D) n)
    (fun I => DerivedCategory.Q.mapTriangle.mapIso ((mappingConeTriangleShiftIso τ n).app I.obj) ≪≫
      (DerivedCategory.Q.mapTriangleCommShiftIso n).app ((mappingConeTriangleFunctor τ).obj I.obj))
    (fun f =>
      paste₂ ((DerivedCategory.Q.mapTriangle.map_comp _ _).symm.trans
          ((congrArg DerivedCategory.Q.mapTriangle.map
            ((mappingConeTriangleShiftIso τ n).hom.naturality f.hom)).trans
            (DerivedCategory.Q.mapTriangle.map_comp _ _)))
        ((DerivedCategory.Q.mapTriangleCommShiftIso n).hom.naturality
          ((mappingConeTriangleFunctor τ).map f.hom)))

omit [HasDerivedCategory C] in
/-- The components of `kInjectiveConeTriangleShiftIso`. -/
theorem kInjectiveConeTriangleShiftIso_hom_app (I : CochainComplex.KInjectives C) :
    (kInjectiveConeTriangleShiftIso τ n).hom.app I =
      DerivedCategory.Q.mapTriangle.map ((mappingConeTriangleShiftIso τ n).hom.app I.obj) ≫
        (DerivedCategory.Q.mapTriangleCommShiftIso n).hom.app
          ((mappingConeTriangleFunctor τ).obj I.obj) :=
  rfl

variable [HasKInjectiveResolutions C]

/-- On the K-injective complexes, the derived cone triangle of a shift is the image of the mapping
cone triangle of the shifted complex. -/
def derivedConeTriangleShiftLiftingIso :
    (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q) ⋙
        shiftFunctor (DerivedCategory C) n ⋙ derivedConeTriangle τ ≅
      kInjectivesShift C n ⋙ kInjectiveConeTriangle τ :=
  NatIso.ofComponents
    (F := (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q) ⋙
        shiftFunctor (DerivedCategory C) n ⋙ derivedConeTriangle τ)
    (G := kInjectivesShift C n ⋙ kInjectiveConeTriangle τ)
    (fun I => (derivedConeTriangle τ).mapIso ((DerivedCategory.Q.commShiftIso n).symm.app I.obj) ≪≫
      (derivedConeTriangleFac τ).app ((kInjectivesShift C n).obj I))
    (fun f =>
      paste₂ (((derivedConeTriangle τ).map_comp _ _).symm.trans
          ((congrArg (derivedConeTriangle τ).map
            ((DerivedCategory.Q.commShiftIso n).inv.naturality f.hom)).trans
            ((derivedConeTriangle τ).map_comp _ _)))
        ((derivedConeTriangleFac τ).hom.naturality ((kInjectivesShift C n).map f)))

/-- **The derived cone triangles of `τ` commute with the shifts**: the isomorphism descended from
the shift isomorphism `mappingConeTriangleShiftIso` of the mapping cone triangles. -/
def derivedConeTriangleShiftIso :
    shiftFunctor (DerivedCategory C) n ⋙ derivedConeTriangle τ ≅
      derivedConeTriangle τ ⋙ Triangle.shiftFunctor (DerivedCategory D) n :=
  letI : Localization.Lifting (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q)
      (CochainComplex.KInjectives.quasiIso C) (kInjectivesShift C n ⋙ kInjectiveConeTriangle τ)
      (shiftFunctor (DerivedCategory C) n ⋙ derivedConeTriangle τ) :=
    ⟨derivedConeTriangleShiftLiftingIso τ n⟩
  Localization.liftNatIso (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q)
    (CochainComplex.KInjectives.quasiIso C) (kInjectivesShift C n ⋙ kInjectiveConeTriangle τ)
    (kInjectiveConeTriangle τ ⋙ Triangle.shiftFunctor (DerivedCategory D) n) _ _
    (kInjectiveConeTriangleShiftIso τ n)

/-- The shift isomorphism of derived cone triangles on the image of a K-injective complex. -/
theorem derivedConeTriangleShiftIso_hom_app (I : CochainComplex C ℤ) [I.IsKInjective] :
    (derivedConeTriangleShiftIso τ n).hom.app (DerivedCategory.Q.obj I) =
      (derivedConeTriangleShiftLiftingIso τ n).hom.app (CochainComplex.KInjectives.mk I) ≫
        (kInjectiveConeTriangleShiftIso τ n).hom.app (CochainComplex.KInjectives.mk I) ≫
        (Triangle.shiftFunctor (DerivedCategory D) n).map
          ((derivedConeTriangleFac τ).inv.app (CochainComplex.KInjectives.mk I)) := by
  let l : Localization.Lifting (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q)
      (CochainComplex.KInjectives.quasiIso C) (kInjectivesShift C n ⋙ kInjectiveConeTriangle τ)
      (shiftFunctor (DerivedCategory C) n ⋙ derivedConeTriangle τ) :=
    ⟨derivedConeTriangleShiftLiftingIso τ n⟩
  exact Localization.liftNatTrans_app (CochainComplex.KInjectives.ι ⋙ DerivedCategory.Q)
    (CochainComplex.KInjectives.quasiIso C) _ _ _ _ _ (CochainComplex.KInjectives.mk I)

/-- The shift isomorphism of derived cone triangles on the image of a K-injective complex `I`,
preceded by the shift compatibility of `Q`: it is the image of the shift isomorphism of the
mapping cone triangle of `τ_I`. -/
theorem derivedConeTriangleShiftIso_hom_app_comp (I : CochainComplex C ℤ) [I.IsKInjective] :
    (derivedConeTriangle τ).map ((DerivedCategory.Q.commShiftIso n).hom.app I) ≫
        (derivedConeTriangleShiftIso τ n).hom.app (DerivedCategory.Q.obj I) =
      (derivedConeTriangleFac τ).hom.app (CochainComplex.KInjectives.mk (I⟦n⟧)) ≫
        DerivedCategory.Q.mapTriangle.map ((mappingConeTriangleShiftIso τ n).hom.app I) ≫
        (DerivedCategory.Q.mapTriangleCommShiftIso n).hom.app
          ((mappingConeTriangleFunctor τ).obj I) ≫
        (Triangle.shiftFunctor (DerivedCategory D) n).map
          ((derivedConeTriangleFac τ).inv.app (CochainComplex.KInjectives.mk I)) := by
  rw [derivedConeTriangleShiftIso_hom_app]
  have h : (derivedConeTriangle τ).map ((DerivedCategory.Q.commShiftIso n).hom.app I) ≫
      (derivedConeTriangleShiftLiftingIso τ n).hom.app (CochainComplex.KInjectives.mk I) =
      (derivedConeTriangleFac τ).hom.app (CochainComplex.KInjectives.mk (I⟦n⟧)) := by
    change (derivedConeTriangle τ).map ((DerivedCategory.Q.commShiftIso n).hom.app I) ≫
      (derivedConeTriangle τ).map ((DerivedCategory.Q.commShiftIso n).inv.app I) ≫
        (derivedConeTriangleFac τ).hom.app (CochainComplex.KInjectives.mk (I⟦n⟧)) = _
    rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp]
  rw [reassoc_of% h, kInjectiveConeTriangleShiftIso_hom_app]
  exact congrArg (_ ≫ ·) (Category.assoc _ _ _)

end DerivedShift

section Chase

/-- A functor preserves a composite of three morphisms. -/
theorem map_comp₃ {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] (Φ : 𝒜 ⥤ ℬ) {X Y Z W : 𝒜}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    Φ.map (f ≫ g ≫ h) = Φ.map f ≫ Φ.map g ≫ Φ.map h := by
  simp

/-- A functor preserves a composite of four morphisms. -/
theorem map_comp₄ {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] (Φ : 𝒜 ⥤ ℬ) {X Y Z W V : 𝒜}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) (k : W ⟶ V) :
    Φ.map (f ≫ g ≫ h ≫ k) = Φ.map f ≫ Φ.map g ≫ Φ.map h ≫ Φ.map k := by
  simp

/-- The diagram chase behind `derivedConeTriangleExchange_shift`. -/
theorem exchange_shift_chase {𝒯 : Type*} [Category* 𝒯]
    {P P₁ P₂ P₃ P₄ R₀ R₁ R₂ R₅ R₆ R₇ R₈ S₁ S₂ S₃ S₄ S₅ S₆ S₇ S₈ S₉ S₁₀ S₁₁ S₁₂ : 𝒯}
    {c : P ⟶ P₁} [Epi c] {x : P₁ ⟶ P₂} {l : P₂ ⟶ P₃} {e : P₃ ⟶ P₄} {e' : P₁ ⟶ R₁}
    {y : R₁ ⟶ R₂} {z : R₂ ⟶ P₄}
    {f₁ : P ⟶ S₁} {f₂ : S₁ ⟶ S₂} {f₃ : S₂ ⟶ S₃} {f₄ : S₃ ⟶ P₂}
    {l₀ : S₃ ⟶ S₄} {g₄ : S₄ ⟶ P₃} {n₁ : S₄ ⟶ S₅} {q₁ : S₅ ⟶ S₆} {w : S₆ ⟶ P₄}
    {ν₂ : S₂ ⟶ S₇} {σ : S₇ ⟶ S₈} {μ₂ : S₈ ⟶ S₅} {q₂ : S₈ ⟶ S₉} {μ₃ : S₉ ⟶ S₆}
    {ν₁ : S₁ ⟶ S₁₀} {k₁ : S₁₀ ⟶ S₇} {r₁ : S₁₀ ⟶ S₁₁} {r₂ : S₁₁ ⟶ S₁₂} {r₃ : S₁₂ ⟶ S₉}
    {E₁ : P ⟶ R₀} {u : R₀ ⟶ R₁} {v : S₁₁ ⟶ R₀}
    {p₁ : R₀ ⟶ R₅} {p₂ : R₅ ⟶ R₆} {p₃ : R₆ ⟶ R₇} {p₄ : R₇ ⟶ R₂}
    {z₁ : R₇ ⟶ R₈} {p₅ : R₈ ⟶ P₄} {a₁ : R₆ ⟶ S₁₂} {p₆ : S₆ ⟶ R₈} {a₀ : S₁₁ ⟶ R₅}
    (h₁ : c ≫ x = f₁ ≫ f₂ ≫ f₃ ≫ f₄) (h₂ : f₄ ≫ l = l₀ ≫ g₄) (h₃ : g₄ ≫ e = n₁ ≫ q₁ ≫ w)
    (h₄ : f₃ ≫ l₀ ≫ n₁ = ν₂ ≫ σ ≫ μ₂) (h₅ : μ₂ ≫ q₁ = q₂ ≫ μ₃) (h₆ : f₂ ≫ ν₂ = ν₁ ≫ k₁)
    (h₇ : k₁ ≫ σ ≫ q₂ = r₁ ≫ r₂ ≫ r₃) (h₈ : c ≫ e' = E₁ ≫ u) (h₉ : E₁ = f₁ ≫ ν₁ ≫ r₁ ≫ v)
    (h₁₀ : u ≫ y = p₁ ≫ p₂ ≫ p₃ ≫ p₄) (h₁₁ : p₄ ≫ z = z₁ ≫ p₅)
    (h₁₂ : p₃ ≫ z₁ = a₁ ≫ r₃ ≫ μ₃ ≫ p₆) (h₁₃ : p₆ ≫ p₅ = w) (h₁₄ : v ≫ p₁ = a₀)
    (h₁₅ : a₀ ≫ p₂ ≫ a₁ = r₂) :
    x ≫ l ≫ e = e' ≫ y ≫ z := by
  rw [← cancel_epi c, reassoc_of% h₁, reassoc_of% h₂, h₃, reassoc_of% h₄, reassoc_of% h₅,
    reassoc_of% h₆, reassoc_of% h₇, reassoc_of% h₈, h₉]
  simp only [Category.assoc]
  rw [reassoc_of% h₁₀, reassoc_of% h₁₄, h₁₁, reassoc_of% h₁₂, h₁₃, reassoc_of% h₁₅]

end Chase

section DerivedExchangeShift

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [Abelian C] [Abelian D] [Abelian C'] [Abelian D']
  {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G)
  {F' G' : C' ⥤ D'} [F'.Additive] [G'.Additive] (τ' : F' ⟶ G')
  (t : C ⥤ C') [t.Additive] (s : D ⥤ D') [s.Additive]
  (a : F ⋙ s ⟶ t ⋙ F') (b : G ⋙ s ⟶ t ⋙ G')
  (comm : Functor.whiskerRight τ s ≫ b = a ≫ Functor.whiskerLeft t τ') (n : ℤ)
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory C']
  [HasDerivedCategory D'] [t.PreservesKInjectiveComplexes]
  [HasKInjectiveResolutions C] [HasKInjectiveResolutions C']
  {Lt : DerivedCategory C ⥤ DerivedCategory C'} [Lt.CommShift ℤ]
  (γt : DerivedCategory.Q ⋙ Lt ≅
    t.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [NatTrans.CommShift γt.hom ℤ]
  {Ls : DerivedCategory D ⥤ DerivedCategory D'} [Ls.CommShift ℤ] [Ls.Additive]
  (γs : DerivedCategory.Q ⋙ Ls ≅
    s.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [NatTrans.CommShift γs.hom ℤ]

/-- The exchange of derived cone triangles commutes with the shifts, on the image of a
K-injective complex. -/
theorem derivedConeTriangleExchange_shift_app (I : CochainComplex C ℤ) [I.IsKInjective] :
    Ls.mapTriangle.map ((derivedConeTriangleShiftIso τ n).hom.app (DerivedCategory.Q.obj I)) ≫
        (Ls.mapTriangleCommShiftIso n).hom.app
          ((derivedConeTriangle τ).obj (DerivedCategory.Q.obj I)) ≫
        (Triangle.shiftFunctor (DerivedCategory D') n).map
          ((derivedConeTriangleExchange τ τ' t s a b comm γt γs).app (DerivedCategory.Q.obj I)) =
      (derivedConeTriangleExchange τ τ' t s a b comm γt γs).app ((DerivedCategory.Q.obj I)⟦n⟧) ≫
        (derivedConeTriangle τ').map ((Lt.commShiftIso n).hom.app (DerivedCategory.Q.obj I)) ≫
        (derivedConeTriangleShiftIso τ' n).hom.app (Lt.obj (DerivedCategory.Q.obj I)) := by
  have h₁ := ((Ls.mapTriangle.map_comp _ _).symm.trans
    (congrArg Ls.mapTriangle.map (derivedConeTriangleShiftIso_hom_app_comp τ n I))).trans
      (map_comp₄ Ls.mapTriangle _ _ _ _)
  have h₂ := (Ls.mapTriangleCommShiftIso n).hom.naturality
    ((derivedConeTriangleFac τ).inv.app (CochainComplex.KInjectives.mk I))
  have e₁ : Ls.mapTriangle.map ((derivedConeTriangleFac τ).inv.app
        (CochainComplex.KInjectives.mk I)) ≫
      Ls.mapTriangle.map ((derivedConeTriangleFac τ).hom.app (CochainComplex.KInjectives.mk I)) =
      𝟙 _ :=
    (Ls.mapTriangle.map_comp _ _).symm.trans ((congrArg Ls.mapTriangle.map
      (Iso.inv_hom_id_app (derivedConeTriangleFac τ) (CochainComplex.KInjectives.mk I))).trans
        (Ls.mapTriangle.map_id _))
  have h₃' : Ls.mapTriangle.map ((derivedConeTriangleFac τ).inv.app
        (CochainComplex.KInjectives.mk I)) ≫
      (derivedConeTriangleExchange τ τ' t s a b comm γt γs).app (DerivedCategory.Q.obj I) =
      (mapTriangleExchangeIso s γs).hom.app ((mappingConeTriangleFunctor τ).obj I) ≫
        DerivedCategory.Q.mapTriangle.map ((mappingConeTriangleExchange τ τ' t s a b comm).app I) ≫
        (exchangeTargetIso τ' t γt).inv.app (CochainComplex.KInjectives.mk I) := by
    rw [derivedConeTriangleExchange_app, reassoc_of% e₁]
    exact Category.assoc _ _ _
  have h₃ := ((Triangle.shiftFunctor (DerivedCategory D') n).map_comp _ _).symm.trans
    ((congrArg (Triangle.shiftFunctor (DerivedCategory D') n).map h₃').trans
      (map_comp₃ _ _ _ _))
  have h₄ := mapTriangleExchangeIso_commShift s n γs ((mappingConeTriangleFunctor τ).obj I)
  have h₅ := ((DerivedCategory.Q.mapTriangleCommShiftIso n).hom.naturality
    ((mappingConeTriangleExchange τ τ' t s a b comm).app I)).symm
  have h₆ := (mapTriangleExchangeIso s γs).hom.naturality
    ((mappingConeTriangleShiftIso τ n).hom.app I)
  have h₇ := (map_comp₃ DerivedCategory.Q.mapTriangle _ _ _).symm.trans
    ((congrArg DerivedCategory.Q.mapTriangle.map
      (mappingConeTriangleExchange_shift τ τ' t s a b comm n I)).trans
        (map_comp₃ DerivedCategory.Q.mapTriangle _ _ _))
  have h₈ := (derivedConeTriangleExchange τ τ' t s a b comm γt γs).naturality
    ((DerivedCategory.Q.commShiftIso n).hom.app I)
  have h₉ : (derivedConeTriangleExchange τ τ' t s a b comm γt γs).app
        (DerivedCategory.Q.obj (I⟦n⟧)) =
      Ls.mapTriangle.map ((derivedConeTriangleFac τ).hom.app
          (CochainComplex.KInjectives.mk (I⟦n⟧))) ≫
        (mapTriangleExchangeIso s γs).hom.app ((mappingConeTriangleFunctor τ).obj (I⟦n⟧)) ≫
        DerivedCategory.Q.mapTriangle.map
          ((mappingConeTriangleExchange τ τ' t s a b comm).app (I⟦n⟧)) ≫
        (exchangeTargetIso τ' t γt).inv.app (CochainComplex.KInjectives.mk (I⟦n⟧)) := by
    rw [derivedConeTriangleExchange_app]
    exact congrArg (_ ≫ ·) (Category.assoc _ _ _)
  have k := shift_comm_of_commShift t n γt I
  have k' : Lt.map ((DerivedCategory.Q.commShiftIso n).hom.app I) ≫
      (Lt.commShiftIso n).hom.app (DerivedCategory.Q.obj I) =
      γt.hom.app (I⟦n⟧) ≫ DerivedCategory.Q.map
          (((t.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app I) ≫
        (DerivedCategory.Q.commShiftIso n).hom.app
          ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≫ (γt.inv.app I)⟦n⟧' := by
    have := (Iso.eq_comp_inv
      ((shiftFunctor (DerivedCategory C') n).mapIso (γt.app I))).2 ((Category.assoc _ _ _).trans k)
    simp only [Category.assoc] at this
    exact this
  have h₁₀ := ((derivedConeTriangle τ').map_comp _ _).symm.trans
    ((congrArg (derivedConeTriangle τ').map k').trans (map_comp₄ _ _ _ _ _))
  have h₁₁ := (derivedConeTriangleShiftIso τ' n).hom.naturality (γt.inv.app I)
  have h₁₂ := derivedConeTriangleShiftIso_hom_app_comp τ' n
    ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
  have h₁₃' : (exchangeTargetIso τ' t γt).inv.app (CochainComplex.KInjectives.mk I) =
      (derivedConeTriangleFac τ').inv.app ((kInjectivesMap t).obj (CochainComplex.KInjectives.mk I)) ≫
        (derivedConeTriangle τ').map (γt.inv.app I) := rfl
  have h₁₃ := ((Triangle.shiftFunctor (DerivedCategory D') n).map_comp _ _).symm.trans
    (congrArg (Triangle.shiftFunctor (DerivedCategory D') n).map h₁₃'.symm)
  have h₁₄ : (exchangeTargetIso τ' t γt).inv.app (CochainComplex.KInjectives.mk (I⟦n⟧)) ≫
      (derivedConeTriangle τ').map (γt.hom.app (I⟦n⟧)) =
      (derivedConeTriangleFac τ').inv.app
        ((kInjectivesMap t).obj (CochainComplex.KInjectives.mk (I⟦n⟧))) := by
    have h₁₄' : (exchangeTargetIso τ' t γt).inv.app (CochainComplex.KInjectives.mk (I⟦n⟧)) =
        (derivedConeTriangleFac τ').inv.app
          ((kInjectivesMap t).obj (CochainComplex.KInjectives.mk (I⟦n⟧))) ≫
          (derivedConeTriangle τ').map (γt.inv.app (I⟦n⟧)) := rfl
    exact (congrArg (· ≫ (derivedConeTriangle τ').map (γt.hom.app (I⟦n⟧))) h₁₄').trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (((derivedConeTriangle τ').map_comp _ _).symm.trans
          ((congrArg (derivedConeTriangle τ').map (Iso.inv_hom_id_app γt (I⟦n⟧))).trans
            ((derivedConeTriangle τ').map_id _)))).trans (Category.comp_id _)))
  have h₁₅ : (derivedConeTriangleFac τ').inv.app
        ((kInjectivesMap t).obj (CochainComplex.KInjectives.mk (I⟦n⟧))) ≫
      (derivedConeTriangle τ').map (DerivedCategory.Q.map
          (((t.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app I)) ≫
      (derivedConeTriangleFac τ').hom.app (CochainComplex.KInjectives.mk
          (((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)⟦n⟧)) =
      DerivedCategory.Q.mapTriangle.map ((mappingConeTriangleFunctor τ').map
        (((t.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app I)) :=
    (Iso.inv_comp_eq ((derivedConeTriangleFac τ').app _)).2
      ((derivedConeTriangleFac τ').hom.naturality
        (ObjectProperty.homMk (X := (kInjectivesMap t).obj (CochainComplex.KInjectives.mk (I⟦n⟧)))
          (Y := CochainComplex.KInjectives.mk
            (((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)⟦n⟧))
          (((t.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app I)))
  exact exchange_shift_chase
    (c := Ls.mapTriangle.map ((derivedConeTriangle τ).map
      ((DerivedCategory.Q.commShiftIso n).hom.app I)))
    h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅

/-- **The exchange of derived cone triangles commutes with the shifts.** -/
theorem derivedConeTriangleExchange_shift (K : DerivedCategory C) :
    Ls.mapTriangle.map ((derivedConeTriangleShiftIso τ n).hom.app K) ≫
        (Ls.mapTriangleCommShiftIso n).hom.app ((derivedConeTriangle τ).obj K) ≫
        (Triangle.shiftFunctor (DerivedCategory D') n).map
          ((derivedConeTriangleExchange τ τ' t s a b comm γt γs).app K) =
      (derivedConeTriangleExchange τ τ' t s a b comm γt γs).app (K⟦n⟧) ≫
        (derivedConeTriangle τ').map ((Lt.commShiftIso n).hom.app K) ≫
        (derivedConeTriangleShiftIso τ' n).hom.app (Lt.obj K) := by
  let φ : shiftFunctor (DerivedCategory C) n ⋙ derivedConeTriangle τ ⋙ Ls.mapTriangle ⟶
      Lt ⋙ derivedConeTriangle τ' ⋙ Triangle.shiftFunctor (DerivedCategory D') n :=
    Functor.whiskerRight (derivedConeTriangleShiftIso τ n).hom Ls.mapTriangle ≫
      Functor.whiskerLeft (derivedConeTriangle τ) (Ls.mapTriangleCommShiftIso n).hom ≫
      Functor.whiskerRight (derivedConeTriangleExchange τ τ' t s a b comm γt γs)
        (Triangle.shiftFunctor (DerivedCategory D') n)
  let ψ : shiftFunctor (DerivedCategory C) n ⋙ derivedConeTriangle τ ⋙ Ls.mapTriangle ⟶
      Lt ⋙ derivedConeTriangle τ' ⋙ Triangle.shiftFunctor (DerivedCategory D') n :=
    Functor.whiskerLeft (shiftFunctor (DerivedCategory C) n)
        (derivedConeTriangleExchange τ τ' t s a b comm γt γs) ≫
      Functor.whiskerRight (Lt.commShiftIso n).hom (derivedConeTriangle τ') ≫
      Functor.whiskerLeft Lt (derivedConeTriangleShiftIso τ' n).hom
  have h : φ = ψ := natTrans_ext_kInjective (by
    intro I _
    exact derivedConeTriangleExchange_shift_app τ τ' t s a b comm n γt γs I)
  exact congr_app h K

/-- The third component of `derivedConeTriangleExchange_shift`. -/
theorem derivedConeTriangleExchange_shift_hom₃ (K : DerivedCategory C) :
    Ls.map ((derivedConeTriangleShiftIso τ n).hom.app K).hom₃ ≫
        (Ls.commShiftIso n).hom.app ((derivedConeTriangle τ).obj K).obj₃ ≫
        (((derivedConeTriangleExchange τ τ' t s a b comm γt γs).app K).hom₃)⟦n⟧' =
      ((derivedConeTriangleExchange τ τ' t s a b comm γt γs).app (K⟦n⟧)).hom₃ ≫
        ((derivedConeTriangle τ').map ((Lt.commShiftIso n).hom.app K)).hom₃ ≫
        ((derivedConeTriangleShiftIso τ' n).hom.app (Lt.obj K)).hom₃ :=
  congrArg TriangleMorphism.hom₃ (derivedConeTriangleExchange_shift τ τ' t s a b comm n γt γs K)

end DerivedExchangeShift

section VertexShift

open CochainComplex

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G) (n : ℤ)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The first component of the shift isomorphism of mapping cone triangles is the shift
compatibility of `F` on complexes. -/
theorem mappingConeTriangleShiftIso_hom_app_hom₁ (I : CochainComplex C ℤ) :
    ((mappingConeTriangleShiftIso τ n).hom.app I).hom₁ =
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app I := by
  ext p
  simp [mappingConeTriangleShiftIso, mappingConeTriangleShiftCompIso, mappingCone.triangleMap,
    mappingCone.shiftTriangleIso]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The second component of the shift isomorphism of mapping cone triangles is the shift
compatibility of `G` on complexes, multiplied by the sign `(-1)^n`. -/
theorem mappingConeTriangleShiftIso_hom_app_hom₂ (I : CochainComplex C ℤ) :
    ((mappingConeTriangleShiftIso τ n).hom.app I).hom₂ =
      n.negOnePow • ((G.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app I := by
  ext p
  simp [mappingConeTriangleShiftIso, mappingConeTriangleShiftCompIso, mappingCone.triangleMap,
    mappingCone.shiftTriangleIso]

/-- The diagram chase behind the vertex lemmas `derivedConeTriangleShiftIso_hom₁` and
`derivedConeTriangleShiftIso_hom₂`. -/
theorem vertex_shift_chase {𝒯 : Type*} [Category* 𝒯]
    {P₀ P₁ P₂ P₃ R₀ R₁ R₂ R₃ R₄ : 𝒯} {c : P₀ ⟶ P₁} {x : P₁ ⟶ P₂} {y : P₂ ⟶ P₃}
    {e' : P₁ ⟶ R₀} {z : R₀ ⟶ P₃} {f : P₀ ⟶ R₁} {q : R₁ ⟶ R₂} {s : R₂ ⟶ R₃} {g : R₃ ⟶ P₂}
    {g' : P₂ ⟶ R₃} {N' : R₃ ⟶ P₃} {N₁ : R₁ ⟶ R₄} {l : R₄ ⟶ R₀} {e₁ : P₀ ⟶ R₄}
    (h₁ : c ≫ x = f ≫ q ≫ s ≫ g) (h₂ : y = g' ≫ N') (h₃ : g ≫ g' = 𝟙 R₃)
    (h₄ : c ≫ e' = e₁ ≫ l) (h₅ : e₁ = f ≫ N₁) (h₆ : q ≫ s ≫ N' = N₁ ≫ l ≫ z) (hc : IsIso c) :
    x ≫ y = e' ≫ z := by
  rw [← cancel_epi c, reassoc_of% h₁, h₂, reassoc_of% h₃, h₆,
    reassoc_of% h₄, h₅, Category.assoc]

/-- The diagram chase behind the naturality of the composites in the vertex lemmas. -/
theorem shift_naturality_chase {𝒯 𝒮 : Type*} [Category* 𝒯] [Category* 𝒮] (S : 𝒯 ⥤ 𝒮)
    {X₀ X₁ : 𝒮} {Y₀ Y₁ Y₂ Y₃ : 𝒯} {a : X₀ ⟶ X₁} {b : X₁ ⟶ S.obj Y₀} {b' : X₀ ⟶ S.obj Y₁}
    {t : Y₁ ⟶ Y₀} {u : Y₀ ⟶ Y₃} {u' : Y₁ ⟶ Y₂} {v : Y₂ ⟶ Y₃}
    (h₁ : a ≫ b = b' ≫ S.map t) (h₂ : t ≫ u = u' ≫ v) :
    a ≫ b ≫ S.map u = (b' ≫ S.map u') ≫ S.map v := by
  rw [reassoc_of% h₁, ← S.map_comp, h₂, S.map_comp, Category.assoc]

variable [HasDerivedCategory C] [HasDerivedCategory D] [HasKInjectiveResolutions C]

/-- The first component of the shift isomorphism of derived cone triangles on the image of a
K-injective complex, preceded by the shift compatibility of `Q`. -/
theorem derivedConeTriangleShiftIso_hom_app_comp_hom₁ (I : CochainComplex C ℤ) [I.IsKInjective] :
    ((derivedConeTriangle τ).map ((DerivedCategory.Q.commShiftIso n).hom.app I)).hom₁ ≫
        ((derivedConeTriangleShiftIso τ n).hom.app (DerivedCategory.Q.obj I)).hom₁ =
      ((derivedConeTriangleFac τ).hom.app (CochainComplex.KInjectives.mk (I⟦n⟧))).hom₁ ≫
        DerivedCategory.Q.map (((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app I) ≫
        (DerivedCategory.Q.commShiftIso n).hom.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≫
        (((derivedConeTriangleFac τ).inv.app (CochainComplex.KInjectives.mk I)).hom₁)⟦n⟧' := by
  have h := congrArg (fun φ => φ.hom₁) (derivedConeTriangleShiftIso_hom_app_comp τ n I)
  rw [← mappingConeTriangleShiftIso_hom_app_hom₁ τ n I]
  exact h

/-- The second component of the shift isomorphism of derived cone triangles on the image of a
K-injective complex, preceded by the shift compatibility of `Q`, for an even shift. -/
theorem derivedConeTriangleShiftIso_hom_app_comp_hom₂ (hn : n.negOnePow = 1)
    (I : CochainComplex C ℤ) [I.IsKInjective] :
    ((derivedConeTriangle τ).map ((DerivedCategory.Q.commShiftIso n).hom.app I)).hom₂ ≫
        ((derivedConeTriangleShiftIso τ n).hom.app (DerivedCategory.Q.obj I)).hom₂ =
      ((derivedConeTriangleFac τ).hom.app (CochainComplex.KInjectives.mk (I⟦n⟧))).hom₂ ≫
        DerivedCategory.Q.map (((G.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app I) ≫
        (DerivedCategory.Q.commShiftIso n).hom.app ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≫
        (((derivedConeTriangleFac τ).inv.app (CochainComplex.KInjectives.mk I)).hom₂)⟦n⟧' := by
  have h := congrArg (fun φ => φ.hom₂) (derivedConeTriangleShiftIso_hom_app_comp τ n I)
  have h' := mappingConeTriangleShiftIso_hom_app_hom₂ τ n I
  rw [hn, one_smul] at h'
  rw [← h']
  exact h

variable {LF : DerivedCategory C ⥤ DerivedCategory D} [LF.CommShift ℤ]

/-- **The first vertex of the shift isomorphism of derived cone triangles.** If the first vertex
of the derived cone triangle is identified with a functor `LF` by `e`, given on K-injective
complexes by maps `N I : Q (F I) ⟶ LF (Q I)` compatible with the shifts, then the first component
of `derivedConeTriangleShiftIso` corresponds to the shift compatibility of `LF`. -/
theorem derivedConeTriangleShiftIso_hom₁ (e : derivedConeTriangle τ ⋙ Triangle.π₁ ≅ LF)
    (N : ∀ (I : CochainComplex C ℤ) [I.IsKInjective],
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ⟶
        LF.obj (DerivedCategory.Q.obj I))
    (he : ∀ (I : CochainComplex C ℤ) [I.IsKInjective],
      e.hom.app (DerivedCategory.Q.obj I) =
        ((derivedConeTriangleFac τ).hom.app (CochainComplex.KInjectives.mk I)).hom₁ ≫ N I)
    (hN : ∀ (I : CochainComplex C ℤ) [I.IsKInjective],
      DerivedCategory.Q.map (((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app I) ≫
          (DerivedCategory.Q.commShiftIso n).hom.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≫
          (N I)⟦n⟧' =
        N (I⟦n⟧) ≫ LF.map ((DerivedCategory.Q.commShiftIso n).hom.app I) ≫
          (LF.commShiftIso n).hom.app (DerivedCategory.Q.obj I))
    (K : DerivedCategory C) :
    ((derivedConeTriangleShiftIso τ n).hom.app K).hom₁ ≫ (e.hom.app K)⟦n⟧' =
      e.hom.app (K⟦n⟧) ≫ (LF.commShiftIso n).hom.app K := by
  let φ : CategoryTheory.shiftFunctor (DerivedCategory C) n ⋙ derivedConeTriangle τ ⋙ Triangle.π₁ ⟶
      LF ⋙ CategoryTheory.shiftFunctor (DerivedCategory D) n :=
    { app := fun K => ((derivedConeTriangleShiftIso τ n).hom.app K).hom₁ ≫ (e.hom.app K)⟦n⟧'
      naturality := fun K K' f => by
        have h₁ := congrArg (fun φ => φ.hom₁) ((derivedConeTriangleShiftIso τ n).hom.naturality f)
        simp only [Functor.comp_map, Pretriangulated.comp_hom₁,
          Triangle.shiftFunctor_map_hom₁] at h₁
        exact shift_naturality_chase (CategoryTheory.shiftFunctor (DerivedCategory D) n)
          h₁ (e.hom.naturality f) }
  let ψ : CategoryTheory.shiftFunctor (DerivedCategory C) n ⋙ derivedConeTriangle τ ⋙ Triangle.π₁ ⟶
      LF ⋙ CategoryTheory.shiftFunctor (DerivedCategory D) n :=
    Functor.whiskerLeft (CategoryTheory.shiftFunctor (DerivedCategory C) n) e.hom ≫ (LF.commShiftIso n).hom
  have h : φ = ψ := natTrans_ext_kInjective (by
    intro I _
    have c_iso : IsIso ((derivedConeTriangle τ).map
        ((DerivedCategory.Q.commShiftIso n).hom.app I)).hom₁ :=
      inferInstanceAs (IsIso ((derivedConeTriangle τ ⋙ Triangle.π₁).map
        ((DerivedCategory.Q.commShiftIso n).hom.app I)))
    have h₂ : (e.hom.app (DerivedCategory.Q.obj I))⟦n⟧' =
        (((derivedConeTriangleFac τ).hom.app (CochainComplex.KInjectives.mk I)).hom₁)⟦n⟧' ≫
          (N I)⟦n⟧' := by
      rw [he I]
      exact Functor.map_comp _ _ _
    have h₃ : (((derivedConeTriangleFac τ).inv.app (CochainComplex.KInjectives.mk I)).hom₁)⟦n⟧' ≫
        (((derivedConeTriangleFac τ).hom.app (CochainComplex.KInjectives.mk I)).hom₁)⟦n⟧' = 𝟙 _ := by
      rw [← Functor.map_comp, ← Pretriangulated.comp_hom₁, Iso.inv_hom_id_app]
      exact (CategoryTheory.shiftFunctor (DerivedCategory D) n).map_id _
    exact vertex_shift_chase (derivedConeTriangleShiftIso_hom_app_comp_hom₁ τ n I) h₂ h₃
      (e.hom.naturality ((DerivedCategory.Q.commShiftIso n).hom.app I)) (he (I⟦n⟧)) (hN I) c_iso)
  exact congr_app h K

/-- **The second vertex of the shift isomorphism of derived cone triangles**, for an even shift:
the analogue of `derivedConeTriangleShiftIso_hom₁` for the second vertex. -/
theorem derivedConeTriangleShiftIso_hom₂ (hn : n.negOnePow = 1)
    (e : derivedConeTriangle τ ⋙ Triangle.π₂ ≅ LF)
    (N : ∀ (I : CochainComplex C ℤ) [I.IsKInjective],
      DerivedCategory.Q.obj ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ⟶
        LF.obj (DerivedCategory.Q.obj I))
    (he : ∀ (I : CochainComplex C ℤ) [I.IsKInjective],
      e.hom.app (DerivedCategory.Q.obj I) =
        ((derivedConeTriangleFac τ).hom.app (CochainComplex.KInjectives.mk I)).hom₂ ≫ N I)
    (hN : ∀ (I : CochainComplex C ℤ) [I.IsKInjective],
      DerivedCategory.Q.map (((G.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app I) ≫
          (DerivedCategory.Q.commShiftIso n).hom.app ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≫
          (N I)⟦n⟧' =
        N (I⟦n⟧) ≫ LF.map ((DerivedCategory.Q.commShiftIso n).hom.app I) ≫
          (LF.commShiftIso n).hom.app (DerivedCategory.Q.obj I))
    (K : DerivedCategory C) :
    ((derivedConeTriangleShiftIso τ n).hom.app K).hom₂ ≫ (e.hom.app K)⟦n⟧' =
      e.hom.app (K⟦n⟧) ≫ (LF.commShiftIso n).hom.app K := by
  let φ : CategoryTheory.shiftFunctor (DerivedCategory C) n ⋙ derivedConeTriangle τ ⋙ Triangle.π₂ ⟶
      LF ⋙ CategoryTheory.shiftFunctor (DerivedCategory D) n :=
    { app := fun K => ((derivedConeTriangleShiftIso τ n).hom.app K).hom₂ ≫ (e.hom.app K)⟦n⟧'
      naturality := fun K K' f => by
        have h₁ := congrArg (fun φ => φ.hom₂) ((derivedConeTriangleShiftIso τ n).hom.naturality f)
        simp only [Functor.comp_map, Pretriangulated.comp_hom₂,
          Triangle.shiftFunctor_map_hom₂] at h₁
        exact shift_naturality_chase (CategoryTheory.shiftFunctor (DerivedCategory D) n)
          h₁ (e.hom.naturality f) }
  let ψ : CategoryTheory.shiftFunctor (DerivedCategory C) n ⋙ derivedConeTriangle τ ⋙ Triangle.π₂ ⟶
      LF ⋙ CategoryTheory.shiftFunctor (DerivedCategory D) n :=
    Functor.whiskerLeft (CategoryTheory.shiftFunctor (DerivedCategory C) n) e.hom ≫ (LF.commShiftIso n).hom
  have h : φ = ψ := natTrans_ext_kInjective (by
    intro I _
    have c_iso : IsIso ((derivedConeTriangle τ).map
        ((DerivedCategory.Q.commShiftIso n).hom.app I)).hom₂ :=
      inferInstanceAs (IsIso ((derivedConeTriangle τ ⋙ Triangle.π₂).map
        ((DerivedCategory.Q.commShiftIso n).hom.app I)))
    have h₂ : (e.hom.app (DerivedCategory.Q.obj I))⟦n⟧' =
        (((derivedConeTriangleFac τ).hom.app (CochainComplex.KInjectives.mk I)).hom₂)⟦n⟧' ≫
          (N I)⟦n⟧' := by
      rw [he I]
      exact Functor.map_comp _ _ _
    have h₃ : (((derivedConeTriangleFac τ).inv.app (CochainComplex.KInjectives.mk I)).hom₂)⟦n⟧' ≫
        (((derivedConeTriangleFac τ).hom.app (CochainComplex.KInjectives.mk I)).hom₂)⟦n⟧' = 𝟙 _ := by
      rw [← Functor.map_comp, ← Pretriangulated.comp_hom₂, Iso.inv_hom_id_app]
      exact (CategoryTheory.shiftFunctor (DerivedCategory D) n).map_id _
    exact vertex_shift_chase (derivedConeTriangleShiftIso_hom_app_comp_hom₂ τ n hn I) h₂ h₃
      (e.hom.naturality ((DerivedCategory.Q.commShiftIso n).hom.app I)) (he (I⟦n⟧)) (hN I) c_iso)
  exact congr_app h K

end VertexShift

end Langlands.DerivedCone
