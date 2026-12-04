import Langlands.CategoryTheory.DerivedConeTriangle
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.ShortExact

/-!
# The derived cone triangle on the second morphism of a distinguished triangle

Let `τ : F ⟶ G` be a natural transformation of additive functors between abelian categories, the
source with K-injective resolutions, and let `Φ` be the third vertex of its derived cone triangle
`derivedConeTriangle τ` (`derivedConeThird τ`). For a distinguished triangle
`X ⟶ Y ⟶ Z ⟶ X[1]` in the derived category of the source, if `Φ(X[1])` vanishes then
`Φ(Y) ⟶ Φ(Z)` is an isomorphism (`isIso_derivedConeTriangle_map_mor₂`).

The proof replaces the triangle by the mapping cone triangle of a morphism `u : I ⟶ J` of
K-injective complexes. The sequence `J ⟶ cone u ⟶ I[1]` is degreewise split, so are its images
under `F` and `G`, and degreewise split rows give a degreewise split short exact sequence of the
mapping cones of `τ` (`mappingConeShortComplexSplitting`). Its triangle in the derived category is
distinguished, so the first map of mapping cones is an isomorphism when the third mapping cone
vanishes there.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Pretriangulated

namespace Langlands.DerivedCone

open CochainComplex

section ChainLevel

variable {D : Type*} [Category* D] [Abelian D]
  {K₁ L₁ K₂ L₂ K₃ L₃ : CochainComplex D ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (φ₃ : K₃ ⟶ L₃)
  (a₁ : K₁ ⟶ K₂) (b₁ : L₁ ⟶ L₂) (a₂ : K₂ ⟶ K₃) (b₂ : L₂ ⟶ L₃)
  (comm₁ : φ₁ ≫ b₁ = a₁ ≫ φ₂) (comm₂ : φ₂ ≫ b₂ = a₂ ≫ φ₃)

theorem mappingCone_map_eq_zero (ha : a₁ ≫ a₂ = 0) (hb : b₁ ≫ b₂ = 0) :
    mappingCone.map φ₁ φ₂ a₁ b₁ comm₁ ≫ mappingCone.map φ₂ φ₃ a₂ b₂ comm₂ = 0 := by
  rw [← mappingCone.map_comp]
  ext n
  simp [mappingCone.ext_from_iff _ (n + 1) n rfl, mappingCone.map, ha, hb]

/-- The sequence of mapping cones induced by two composable commutative squares whose composites
vanish. -/
@[simps]
def mappingConeShortComplex (ha : a₁ ≫ a₂ = 0) (hb : b₁ ≫ b₂ = 0) :
    ShortComplex (CochainComplex D ℤ) :=
  ShortComplex.mk (mappingCone.map φ₁ φ₂ a₁ b₁ comm₁) (mappingCone.map φ₂ φ₃ a₂ b₂ comm₂)
    (mappingCone_map_eq_zero φ₁ φ₂ φ₃ a₁ b₁ a₂ b₂ comm₁ comm₂ ha hb)

variable (ha : a₁ ≫ a₂ = 0) (hb : b₁ ≫ b₂ = 0)
  (rK : ∀ n, K₂.X n ⟶ K₁.X n) (sK : ∀ n, K₃.X n ⟶ K₂.X n)
  (rL : ∀ n, L₂.X n ⟶ L₁.X n) (sL : ∀ n, L₃.X n ⟶ L₂.X n)
  (hrK : ∀ n, a₁.f n ≫ rK n = 𝟙 _) (hsK : ∀ n, sK n ≫ a₂.f n = 𝟙 _)
  (hK : ∀ n, rK n ≫ a₁.f n + a₂.f n ≫ sK n = 𝟙 _)
  (hrL : ∀ n, b₁.f n ≫ rL n = 𝟙 _) (hsL : ∀ n, sL n ≫ b₂.f n = 𝟙 _)
  (hL : ∀ n, rL n ≫ b₁.f n + b₂.f n ≫ sL n = 𝟙 _)

/-- The degreewise retraction of the first map of mapping cones. -/
def mappingConeRetraction (n : ℤ) : (mappingCone φ₂).X n ⟶ (mappingCone φ₁).X n :=
  (mappingCone.fst φ₂).1.v n (n + 1) rfl ≫ rK (n + 1) ≫
      (mappingCone.inl φ₁).v (n + 1) n (by omega) +
    (mappingCone.snd φ₂).v n n (add_zero n) ≫ rL n ≫ (mappingCone.inr φ₁).f n

/-- The degreewise section of the second map of mapping cones. -/
def mappingConeSection (n : ℤ) : (mappingCone φ₃).X n ⟶ (mappingCone φ₂).X n :=
  (mappingCone.fst φ₃).1.v n (n + 1) rfl ≫ sK (n + 1) ≫
      (mappingCone.inl φ₂).v (n + 1) n (by omega) +
    (mappingCone.snd φ₃).v n n (add_zero n) ≫ sL n ≫ (mappingCone.inr φ₂).f n

include hrK hrL in
theorem mappingCone_map_f_comp_retraction (n : ℤ) :
    (mappingCone.map φ₁ φ₂ a₁ b₁ comm₁).f n ≫ mappingConeRetraction φ₁ φ₂ rK rL n = 𝟙 _ := by
  have hrK' : ∀ {Z} (g : K₁.X (n + 1) ⟶ Z), a₁.f (n + 1) ≫ rK (n + 1) ≫ g = g := fun g => by
    rw [reassoc_of% (hrK (n + 1))]
  have hrL' : ∀ {Z} (g : L₁.X n ⟶ Z), b₁.f n ≫ rL n ≫ g = g := fun g => by
    rw [reassoc_of% (hrL n)]
  refine mappingCone.ext_from _ (n + 1) n rfl ?_ ?_
  · simp [mappingCone.map, mappingConeRetraction, hrK']
  · simp [mappingCone.map, mappingConeRetraction, hrL']

include hsK hsL in
theorem mappingConeSection_comp_map_f (n : ℤ) :
    mappingConeSection φ₂ φ₃ sK sL n ≫ (mappingCone.map φ₂ φ₃ a₂ b₂ comm₂).f n = 𝟙 _ := by
  have hsK' : ∀ {Z} (g : K₃.X (n + 1) ⟶ Z), sK (n + 1) ≫ a₂.f (n + 1) ≫ g = g := fun g => by
    rw [reassoc_of% (hsK (n + 1))]
  have hsL' : ∀ {Z} (g : L₃.X n ⟶ Z), sL n ≫ b₂.f n ≫ g = g := fun g => by
    rw [reassoc_of% (hsL n)]
  refine mappingCone.ext_from _ (n + 1) n rfl ?_ ?_
  · simp [mappingCone.map, mappingConeSection, hsK']
  · simp [mappingCone.map, mappingConeSection, hsL']

include hK hL in
theorem mappingConeRetraction_add_section (n : ℤ) :
    mappingConeRetraction φ₁ φ₂ rK rL n ≫ (mappingCone.map φ₁ φ₂ a₁ b₁ comm₁).f n +
      (mappingCone.map φ₂ φ₃ a₂ b₂ comm₂).f n ≫ mappingConeSection φ₂ φ₃ sK sL n = 𝟙 _ := by
  have hK' : ∀ {Z} (g : K₂.X (n + 1) ⟶ Z),
      rK (n + 1) ≫ a₁.f (n + 1) ≫ g + a₂.f (n + 1) ≫ sK (n + 1) ≫ g = g := fun g => by
    rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, hK, Category.id_comp]
  have hL' : ∀ {Z} (g : L₂.X n ⟶ Z), rL n ≫ b₁.f n ≫ g + b₂.f n ≫ sL n ≫ g = g := fun g => by
    rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, hL, Category.id_comp]
  refine mappingCone.ext_from _ (n + 1) n rfl ?_ ?_
  · simp [mappingCone.map, mappingConeRetraction, mappingConeSection, hK']
  · simp [mappingCone.map, mappingConeRetraction, mappingConeSection, hL']

include hrK hsK hK hrL hsL hL in
/-- Degreewise splittings of the rows give degreewise splittings of the sequence of mapping
cones. -/
def mappingConeShortComplexSplitting (n : ℤ) :
    ((mappingConeShortComplex φ₁ φ₂ φ₃ a₁ b₁ a₂ b₂ comm₁ comm₂ ha hb).map
      (HomologicalComplex.eval _ _ n)).Splitting where
  r := mappingConeRetraction φ₁ φ₂ rK rL n
  s := mappingConeSection φ₂ φ₃ sK sL n
  f_r := mappingCone_map_f_comp_retraction φ₁ φ₂ a₁ b₁ comm₁ rK rL hrK hrL n
  s_g := mappingConeSection_comp_map_f φ₂ φ₃ a₂ b₂ comm₂ sK sL hsK hsL n
  id := mappingConeRetraction_add_section φ₁ φ₂ φ₃ a₁ b₁ a₂ b₂ comm₁ comm₂ rK sK rL sL hK hL n

include hrK hsK hK hrL hsL hL in
/-- Degreewise split rows give a short exact sequence of mapping cones. -/
theorem mappingConeShortComplex_shortExact :
    (mappingConeShortComplex φ₁ φ₂ φ₃ a₁ b₁ a₂ b₂ comm₁ comm₂ ha hb).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n =>
    (mappingConeShortComplexSplitting φ₁ φ₂ φ₃ a₁ b₁ a₂ b₂ comm₁ comm₂ ha hb rK sK rL sL
      hrK hsK hK hrL hsL hL n).shortExact

include comm₂ ha hb hrK hsK hK hrL hsL hL in
/-- If the third mapping cone vanishes in the derived category, the first map of mapping cones
becomes an isomorphism there. -/
theorem isIso_Q_map_mappingCone_map [HasDerivedCategory D]
    (h : IsZero (DerivedCategory.Q.obj (mappingCone φ₃))) :
    IsIso (DerivedCategory.Q.map (mappingCone.map φ₁ φ₂ a₁ b₁ comm₁)) :=
  (Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.triangleOfSES_distinguished
    (mappingConeShortComplex_shortExact φ₁ φ₂ φ₃ a₁ b₁ a₂ b₂ comm₁ comm₂ ha hb rK sK rL sL
      hrK hsK hK hrL hsL hL))).1 h

end ChainLevel

section Functorial

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G)

set_option backward.defeqAttrib.useBackward true in
/-- The mapping cone of a morphism of K-injective complexes is K-injective. -/
theorem isKInjective_mappingCone {I J : CochainComplex C ℤ} (u : I ⟶ J) [I.IsKInjective]
    [J.IsKInjective] : (mappingCone u).IsKInjective := by
  rw [CochainComplex.isKInjective_iff_rightOrthogonal]
  refine ObjectProperty.ext_of_isTriangulatedClosed₃ _ _
    (HomotopyCategory.mappingCone_triangleh_distinguished u) ?_ ?_
  · dsimp
    rwa [← CochainComplex.isKInjective_iff_rightOrthogonal]
  · dsimp
    rwa [← CochainComplex.isKInjective_iff_rightOrthogonal]

/-- For a morphism `u : I ⟶ J` of complexes, the map of mapping cones of `τ` along
`J ⟶ cone u` becomes an isomorphism in the derived category when the mapping cone of `τ` at
`I[1]` vanishes there. -/
theorem isIso_Q_map_mappingConeTriangleFunctor_map_inr [HasDerivedCategory D]
    {I J : CochainComplex C ℤ} (u : I ⟶ J)
    (h : IsZero (DerivedCategory.Q.obj ((mappingConeTriangleFunctor τ).obj (I⟦(1 : ℤ)⟧)).obj₃)) :
    IsIso (DerivedCategory.Q.map
      ((mappingConeTriangleFunctor τ).map (mappingCone.inr u)).hom₃) := by
  obtain ⟨δ, hδ, r, s, hr, hs, hid⟩ : ∃ (δ : mappingCone u ⟶ I⟦(1 : ℤ)⟧),
      mappingCone.inr u ≫ δ = 0 ∧ ∃ (r : ∀ n, (mappingCone u).X n ⟶ J.X n)
        (s : ∀ n, (I⟦(1 : ℤ)⟧).X n ⟶ (mappingCone u).X n),
        (∀ n, (mappingCone.inr u).f n ≫ r n = 𝟙 _) ∧ (∀ n, s n ≫ δ.f n = 𝟙 _) ∧
        (∀ n, r n ≫ (mappingCone.inr u).f n + δ.f n ≫ s n = 𝟙 _) :=
    ⟨(mappingCone.triangle u).mor₃, mappingCone.inr_triangleδ u,
      fun n => (mappingCone.triangleRotateShortComplexSplitting u n).r,
      fun n => (mappingCone.triangleRotateShortComplexSplitting u n).s,
      fun n => (mappingCone.triangleRotateShortComplexSplitting u n).f_r,
      fun n => (mappingCone.triangleRotateShortComplexSplitting u n).s_g,
      fun n => (mappingCone.triangleRotateShortComplexSplitting u n).id⟩
  have hF : (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (mappingCone.inr u) ≫
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map δ = 0 := by
    rw [← Functor.map_comp, hδ, Functor.map_zero]
  have hG : (G.mapHomologicalComplex (ComplexShape.up ℤ)).map (mappingCone.inr u) ≫
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).map δ = 0 := by
    rw [← Functor.map_comp, hδ, Functor.map_zero]
  have idF : ∀ n, F.map (r n) ≫ F.map ((mappingCone.inr u).f n) +
      F.map (δ.f n) ≫ F.map (s n) = 𝟙 _ := fun n => by
    rw [← F.map_comp, ← F.map_comp, ← F.map_add, hid, F.map_id]
  have idG : ∀ n, G.map (r n) ≫ G.map ((mappingCone.inr u).f n) +
      G.map (δ.f n) ≫ G.map (s n) = 𝟙 _ := fun n => by
    rw [← G.map_comp, ← G.map_comp, ← G.map_add, hid, G.map_id]
  exact isIso_Q_map_mappingCone_map
    ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app J)
    ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app (mappingCone u))
    ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app (I⟦(1 : ℤ)⟧))
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (mappingCone.inr u))
    ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map (mappingCone.inr u))
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map δ)
    ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map δ)
    ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).naturality _).symm
    ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).naturality _).symm hF hG
    (fun n => F.map (r n)) (fun n => F.map (s n)) (fun n => G.map (r n)) (fun n => G.map (s n))
    (fun n => (F.map_comp _ _).symm.trans ((congrArg F.map (hr n)).trans (F.map_id _)))
    (fun n => (F.map_comp _ _).symm.trans ((congrArg F.map (hs n)).trans (F.map_id _)))
    idF
    (fun n => (G.map_comp _ _).symm.trans ((congrArg G.map (hr n)).trans (G.map_id _)))
    (fun n => (G.map_comp _ _).symm.trans ((congrArg G.map (hs n)).trans (G.map_id _)))
    idG h

section Derived

variable [HasDerivedCategory C] [HasDerivedCategory D] [HasKInjectiveResolutions C]

/-- The third vertex of the derived cone triangle of `τ`, as a functor. -/
abbrev derivedConeThird : DerivedCategory C ⥤ DerivedCategory D :=
  derivedConeTriangle τ ⋙ Triangle.π₃

/-- On the image of a K-injective complex `I`, the third vertex of the derived cone triangle is
the image of the mapping cone of `τ_I`. -/
def derivedConeThirdIso (I : CochainComplex C ℤ) [I.IsKInjective] :
    (derivedConeThird τ).obj (DerivedCategory.Q.obj I) ≅
      DerivedCategory.Q.obj ((mappingConeTriangleFunctor τ).obj I).obj₃ :=
  Triangle.π₃.mapIso ((derivedConeTriangleFac τ).app (CochainComplex.KInjectives.mk I))

/-- If `T` is a distinguished triangle in the derived category of `C` and the third vertex of the
derived cone triangle of `τ` vanishes at `T₁[1]`, then the map of third vertices induced by the
second morphism `T₂ ⟶ T₃` of `T` is an isomorphism. -/
theorem isIso_derivedConeTriangle_map_mor₂ (T : Triangle (DerivedCategory C))
    (hT : T ∈ distTriang (DerivedCategory C))
    (h : IsZero ((derivedConeTriangle τ).obj (T.obj₁⟦(1 : ℤ)⟧)).obj₃) :
    IsIso ((derivedConeTriangle τ).map T.mor₂).hom₃ := by
  obtain ⟨I, _, ⟨e₁⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isKInjective T.obj₁
  obtain ⟨J, _, ⟨e₂⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isKInjective T.obj₂
  obtain ⟨u, hu⟩ := CochainComplex.IsKInjective.exists_Q_map_eq I J (e₁.inv ≫ T.mor₁ ≫ e₂.hom)
  have : (mappingCone u).IsKInjective := isKInjective_mappingCone u
  obtain ⟨E, -, -⟩ := Pretriangulated.exists_iso_of_arrow_iso T
    (DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle u)) hT
    (DerivedCategory.mappingCone_triangle_distinguished u)
    (Arrow.isoMk e₁ e₂
      ((congrArg (fun x => e₁.hom ≫ x) hu).trans (e₁.hom_inv_id_assoc _)))
  -- the hypothesis, transported to the mapping cone of `τ` at `I[1]`
  have h' : IsZero (DerivedCategory.Q.obj
      ((mappingConeTriangleFunctor τ).obj (I⟦(1 : ℤ)⟧)).obj₃) :=
    h.of_iso ((derivedConeThirdIso τ (I⟦(1 : ℤ)⟧)).symm ≪≫ (derivedConeThird τ).mapIso
      (((DerivedCategory.Q.commShiftIso (1 : ℤ)).app I) ≪≫
        (CategoryTheory.shiftFunctor (DerivedCategory C) (1 : ℤ)).mapIso e₁.symm))
  have h₃ : IsIso ((derivedConeThird τ).map (DerivedCategory.Q.map (mappingCone.inr u))) := by
    have key := isIso_Q_map_mappingConeTriangleFunctor_map_inr τ u h'
    have hfac := (NatIso.isIso_map_iff (Functor.isoWhiskerRight (derivedConeTriangleFac τ) Triangle.π₃)
      (ObjectProperty.homMk (mappingCone.inr u) :
        CochainComplex.KInjectives.mk J ⟶ CochainComplex.KInjectives.mk (mappingCone u))).2 key
    exact hfac
  have hArr : Arrow.mk ((derivedConeThird τ).map T.mor₂) ≅
      Arrow.mk ((derivedConeThird τ).map (DerivedCategory.Q.map (mappingCone.inr u))) :=
    (derivedConeThird τ).mapArrow.mapIso
      (show Arrow.mk T.mor₂ ≅ Arrow.mk (DerivedCategory.Q.map (mappingCone.inr u)) from
        Arrow.isoMk (Triangle.π₂.mapIso E) (Triangle.π₃.mapIso E) E.hom.comm₂.symm)
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff hArr).2 h₃

end Derived

end Functorial


end Langlands.DerivedCone
