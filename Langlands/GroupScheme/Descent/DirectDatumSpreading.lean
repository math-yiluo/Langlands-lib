import Langlands.GroupScheme.Descent.LimitHomSpreading
import Langlands.GroupScheme.Descent.SolutionRefinement

/-! # Descent data on pulled-back groups spread out from cofiltered affine limits -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

namespace Langlands.GroupScheme.Descent.DirectDatum

section Direct

variable {B Y Z : Scheme.{u}} (ρ : Y ⟶ B) (τ : Y ⟶ Z) {𝒢 : GroupScheme Z}

/-- The composite of the direct overlap maps on coordinates `1, 2` and `2, 3` of the triple
overlap. -/
def cocycleLeft (ε : (baseChange (fst ρ ≫ τ)).obj 𝒢 ⟶ (baseChange (snd ρ ≫ τ)).obj 𝒢) :
    (baseChange (p1 ρ ≫ τ)).obj 𝒢 ⟶ (baseChange (p3 ρ ≫ τ)).obj 𝒢 :=
  pullHom (p12 ρ) (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm ε ≫
    pullHom (p23 ρ) (by rw [← Category.assoc, p23_fst]) (Category.assoc _ _ _).symm ε

/-- The direct overlap map on coordinates `1, 3` of the triple overlap. -/
def cocycleRight (ε : (baseChange (fst ρ ≫ τ)).obj 𝒢 ⟶ (baseChange (snd ρ ≫ τ)).obj 𝒢) :
    (baseChange (p1 ρ ≫ τ)).obj 𝒢 ⟶ (baseChange (p3 ρ ≫ τ)).obj 𝒢 :=
  pullHom (p13 ρ) (by rw [← Category.assoc, p13_fst]) (by rw [← Category.assoc, p13_snd]) ε

/-- The cocycle condition for an overlap map between direct pullbacks of a group over `Z`. -/
def DirectCocycle (ε : (baseChange (fst ρ ≫ τ)).obj 𝒢 ⟶ (baseChange (snd ρ ≫ τ)).obj 𝒢) :
    Prop :=
  cocycleLeft ρ τ ε = cocycleRight ρ τ ε

/-- Changing the coordinate base is injective. -/
theorem reindexHom_injective {S T V : Scheme.{u}} (q : V ⟶ S) (f g : T ⟶ V)
    {G H : GroupScheme S}
    {a b : (baseChange (f ≫ q)).obj G ⟶ (baseChange (g ≫ q)).obj H}
    (h : reindexHom q f g a = reindexHom q f g b) : a = b := by
  unfold reindexHom at h
  rwa [cancel_epi, cancel_mono] at h

/-- The cocycle condition of a reindexed overlap is the direct cocycle condition. -/
theorem cocycle_reindexIso_iff
    (ε : (baseChange (fst ρ ≫ τ)).obj 𝒢 ≅ (baseChange (snd ρ ≫ τ)).obj 𝒢) :
    Cocycle (reindexIso τ (fst ρ) (snd ρ) ε) ↔ DirectCocycle ρ τ ε.hom := by
  change pullHom (p12 ρ) rfl rfl (reindexHom τ (fst ρ) (snd ρ) ε.hom) ≫
      pullHom (p23 ρ) (p23_fst ρ) rfl (reindexHom τ (fst ρ) (snd ρ) ε.hom) =
    pullHom (p13 ρ) (p13_fst ρ) (p13_snd ρ) (reindexHom τ (fst ρ) (snd ρ) ε.hom) ↔ _
  rw [pullHom_reindexHom, pullHom_reindexHom, pullHom_reindexHom, ← reindexHom_comp]
  exact ⟨fun h => reindexHom_injective τ _ _ h, fun h => congrArg _ h⟩

/-- The descent datum on a pulled-back group given by a direct overlap isomorphism. -/
def directDatum (ε : (baseChange (fst ρ ≫ τ)).obj 𝒢 ≅ (baseChange (snd ρ ≫ τ)).obj 𝒢)
    (h : DirectCocycle ρ τ ε.hom) : Datum ρ ((baseChange τ).obj 𝒢) where
  overlap := reindexIso τ (fst ρ) (snd ρ) ε
  cocycle := (cocycle_reindexIso_iff ρ τ ε).mpr h

/-- The direct overlap isomorphism of a descent datum on a pulled-back group. -/
def directOverlap (E : Datum ρ ((baseChange τ).obj 𝒢)) :
    (baseChange (fst ρ ≫ τ)).obj 𝒢 ≅ (baseChange (snd ρ ≫ τ)).obj 𝒢 :=
  (pullbackComparison τ (fst ρ) (fst ρ ≫ τ) rfl 𝒢).symm ≪≫ E.overlap ≪≫
    pullbackComparison τ (snd ρ) (snd ρ ≫ τ) rfl 𝒢

theorem reindexIso_directOverlap (E : Datum ρ ((baseChange τ).obj 𝒢)) :
    reindexIso τ (fst ρ) (snd ρ) (directOverlap ρ τ E) = E.overlap := by
  apply Iso.ext
  simp [reindexIso, directOverlap]

theorem directCocycle_directOverlap (E : Datum ρ ((baseChange τ).obj 𝒢)) :
    DirectCocycle ρ τ (directOverlap ρ τ E).hom :=
  (cocycle_reindexIso_iff ρ τ _).mp (by rw [reindexIso_directOverlap]; exact E.cocycle)

/-- Every descent datum on a pulled-back group is direct. -/
theorem directDatum_directOverlap (E : Datum ρ ((baseChange τ).obj 𝒢)) :
    directDatum ρ τ (directOverlap ρ τ E) (directCocycle_directOverlap ρ τ E) = E :=
  Datum.ext (reindexIso_directOverlap ρ τ E)

end Direct

section Transfer

variable {B Y Y' Z : Scheme.{u}} {ρ : Y ⟶ B} {ρ' : Y' ⟶ B} (τ : Y ⟶ Z) (τ' : Y' ⟶ Z)
  {𝒢 : GroupScheme Z}

/-- A map of triple overlaps over a map of overlaps also respects coordinates `1, 3`. -/
theorem tripleMap_p13 (u : Y' ⟶ Y) (q : Overlap ρ' ⟶ Overlap ρ)
    (hq₁ : q ≫ fst ρ = fst ρ' ≫ u) (hq₂ : q ≫ snd ρ = snd ρ' ≫ u)
    (r : Triple ρ' ⟶ Triple ρ) (hr₁ : r ≫ p12 ρ = p12 ρ' ≫ q)
    (hr₂ : r ≫ p23 ρ = p23 ρ' ≫ q) :
    r ≫ p13 ρ = p13 ρ' ≫ q := by
  apply pullback.hom_ext
  · rw [Category.assoc, p13_fst, Category.assoc, hq₁, p13_fst_assoc]
    change r ≫ p12 ρ ≫ fst ρ = (p12 ρ' ≫ fst ρ') ≫ u
    rw [reassoc_of% hr₁, hq₁, Category.assoc]
  · rw [Category.assoc, p13_snd, Category.assoc, hq₂, p13_snd_assoc]
    change r ≫ p23 ρ ≫ snd ρ = (p23 ρ' ≫ snd ρ') ≫ u
    rw [reassoc_of% hr₂, hq₂, Category.assoc]

variable {τ τ'}

/-- Pulling back the left side of the direct cocycle along a map of triple overlaps. -/
theorem pullHom_cocycleLeft (q : Overlap ρ' ⟶ Overlap ρ) (r : Triple ρ' ⟶ Triple ρ)
    (hr₁ : r ≫ p12 ρ = p12 ρ' ≫ q) (hr₂ : r ≫ p23 ρ = p23 ρ' ≫ q)
    (hf : q ≫ fst ρ ≫ τ = fst ρ' ≫ τ') (hg : q ≫ snd ρ ≫ τ = snd ρ' ≫ τ')
    (h₁ : r ≫ p1 ρ ≫ τ = p1 ρ' ≫ τ') (h₃ : r ≫ p3 ρ ≫ τ = p3 ρ' ≫ τ')
    (ε : (baseChange (fst ρ ≫ τ)).obj 𝒢 ⟶ (baseChange (snd ρ ≫ τ)).obj 𝒢) :
    pullHom r h₁ h₃ (cocycleLeft ρ τ ε) = cocycleLeft ρ' τ' (pullHom q hf hg ε) := by
  have h₂ : r ≫ p2 ρ ≫ τ = p2 ρ' ≫ τ' := by
    change r ≫ (p12 ρ ≫ snd ρ) ≫ τ = (p12 ρ' ≫ snd ρ') ≫ τ'
    rw [Category.assoc, reassoc_of% hr₁, hg, Category.assoc]
  rw [cocycleLeft, cocycleLeft, pullHom_comp r h₁ h₂ h₃, pullHom_pullHom, pullHom_pullHom,
    pullHom_pullHom, pullHom_pullHom]
  congr 1
  · exact LimitSpreading.pullHom_congr hr₁ _ _ _ _ ε
  · exact LimitSpreading.pullHom_congr hr₂ _ _ _ _ ε

/-- Pulling back the right side of the direct cocycle along a map of triple overlaps. -/
theorem pullHom_cocycleRight (q : Overlap ρ' ⟶ Overlap ρ) (r : Triple ρ' ⟶ Triple ρ)
    (hr : r ≫ p13 ρ = p13 ρ' ≫ q)
    (hf : q ≫ fst ρ ≫ τ = fst ρ' ≫ τ') (hg : q ≫ snd ρ ≫ τ = snd ρ' ≫ τ')
    (h₁ : r ≫ p1 ρ ≫ τ = p1 ρ' ≫ τ') (h₃ : r ≫ p3 ρ ≫ τ = p3 ρ' ≫ τ')
    (ε : (baseChange (fst ρ ≫ τ)).obj 𝒢 ⟶ (baseChange (snd ρ ≫ τ)).obj 𝒢) :
    pullHom r h₁ h₃ (cocycleRight ρ τ ε) = cocycleRight ρ' τ' (pullHom q hf hg ε) := by
  rw [cocycleRight, cocycleRight, pullHom_pullHom, pullHom_pullHom]
  exact LimitSpreading.pullHom_congr hr _ _ _ _ ε

end Transfer

section Compatibility

variable {B C V Y Z : Scheme.{u}} (ρ : Y ⟶ B) (τ : Y ⟶ Z) {𝒢 : GroupScheme Z}

@[reassoc] private theorem map_left_fst {W T : Scheme.{u}} (a : W ⟶ T)
    {G H : GroupScheme T} (f : G ⟶ H) :
    ((baseChange a).map f).hom.hom.left ≫ pullback.fst H.X.hom a =
      pullback.fst G.X.hom a ≫ f.hom.hom.left :=
  pullback.lift_fst _ _ _

@[reassoc] private theorem left_snd {W T T' : Scheme.{u}} {a : W ⟶ T} {b : W ⟶ T'}
    {G : GroupScheme T} {H : GroupScheme T'} (f : (baseChange a).obj G ⟶ (baseChange b).obj H) :
    f.hom.hom.left ≫ pullback.snd H.X.hom b = pullback.snd G.X.hom a :=
  Over.w f.hom.hom

/-- Restricting a direct datum along a square over the identity of the base gives the direct
datum of the pulled-back overlap, up to the comparison of iterated pullbacks. -/
theorem compatible_reindex_directDatum (t : V ⟶ C) (q : V ⟶ Y) (b : C ⟶ B)
    (w : q ≫ ρ = t ≫ b) (τ'' : V ⟶ Z) (hτ : q ≫ τ = τ'')
    (ε : (baseChange (fst ρ ≫ τ)).obj 𝒢 ≅ (baseChange (snd ρ ≫ τ)).obj 𝒢)
    (h : DirectCocycle ρ τ ε.hom)
    (hl : (fst t ≫ q) ≫ ρ = (snd t ≫ q) ≫ ρ)
    (hf : pullback.lift (fst t ≫ q) (snd t ≫ q) hl ≫ fst ρ ≫ τ = fst t ≫ τ'')
    (hg : pullback.lift (fst t ≫ q) (snd t ≫ q) hl ≫ snd ρ ≫ τ = snd t ≫ τ'')
    (F : Datum t ((baseChange τ'').obj 𝒢))
    (hF : F.overlap.hom = reindexHom τ'' (fst t) (snd t)
      (pullHom (pullback.lift (fst t ≫ q) (snd t ≫ q) hl) hf hg ε.hom)) :
    Compatible ((directDatum ρ τ ε h).reindex t q b w) F
      (pullbackComparison τ q τ'' hτ 𝒢).hom := by
  subst hτ
  let ℓ := pullback.lift (fst t ≫ q) (snd t ≫ q) hl
  have hX : ((directDatum ρ τ ε h).reindexOverlap t q b w).hom =
      reindexHom q (fst t) (snd t) (reindexHom τ (fst t ≫ q) (snd t ≫ q)
        (pullHom ℓ (by simp [ℓ]) (by simp [ℓ]) ε.hom)) := by
    rw [Datum.reindexOverlap, reindexIso_hom]
    congr 1
    change pullHom ℓ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
      (reindexHom τ (fst ρ) (snd ρ) ε.hom) = _
    rw [pullHom_reindexHom]
  change (baseChange (fst t)).map _ ≫ F.overlap.hom =
    ((directDatum ρ τ ε h).reindexOverlap t q b w).hom ≫ (baseChange (snd t)).map _
  rw [hF, hX]
  apply hom_ext_pullback_tower (q ≫ τ) (snd t) 𝒢
  simp only [reindexHom, Grp.comp_hom_hom, Over.comp_left, Category.assoc,
    pullbackComparison_inv_fst, pullbackComparison_hom_fst, map_left_fst_assoc,
    pullbackComparison_inv_fst_assoc]
  have key : ∀ {r s : Overlap t ⟶ Z} (h₁ : ℓ ≫ fst ρ ≫ τ = r) (h₂ : ℓ ≫ snd ρ ≫ τ = s),
      (pullHom ℓ h₁ h₂ ε.hom).hom.hom.left ≫ pullback.fst 𝒢.X.hom s =
        pullback.lift (pullback.fst 𝒢.X.hom r) (pullback.snd 𝒢.X.hom r ≫ ℓ)
          (by rw [pullback.condition, Category.assoc, h₁]) ≫ LimitSpreading.core ε.hom :=
    fun h₁ h₂ => LimitSpreading.core_pullHom ℓ h₁ h₂ ε.hom
  rw [key, key]
  simp only [← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, pullbackComparison_hom_fst,
      map_left_fst_assoc, pullbackComparison_hom_fst_assoc]
  · simp only [Category.assoc, pullback.lift_snd]
    rw [left_snd_assoc (pullbackComparison τ (fst t ≫ q) ((fst t ≫ q) ≫ τ) rfl 𝒢).hom,
      left_snd_assoc (pullbackComparison q (fst t) (fst t ≫ q) rfl ((baseChange τ).obj 𝒢)).hom,
      left_snd_assoc (pullbackComparison (q ≫ τ) (fst t) (fst t ≫ q ≫ τ) rfl 𝒢).hom,
      left_snd_assoc ((baseChange (fst t)).map (pullbackComparison τ q (q ≫ τ) rfl 𝒢).hom)]

end Compatibility

section Spreading

open LimitSpreading

attribute [local instance] IsCofiltered.isConnected

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {Y : I ⥤ Scheme.{u}} {B Z : Scheme.{u}}
  [∀ i, IsAffine (Y.obj i)] [IsAffine B]
  (ρ : Y ⟶ (Functor.const I).obj B) (τ : Y ⟶ (Functor.const I).obj Z)
  {c : Cone Y} (hc : IsLimit c) (p : c.pt ⟶ B) (lam : c.pt ⟶ Z)
  (hp : ∀ i, c.π.app i ≫ ρ.app i = p) (hlam : ∀ i, c.π.app i ≫ τ.app i = lam)

include hc hp in
/-- A descent datum on a pulled-back group over a cofiltered limit of affine schemes is, at
some level, the restriction of a descent datum at that level. -/
theorem exists_level_datum (𝒢 : GroupScheme Z) [QuasiCompact 𝒢.X.hom]
    [QuasiSeparated 𝒢.X.hom] [LocallyOfFinitePresentation 𝒢.X.hom]
    (E : Datum p ((baseChange lam).obj 𝒢)) :
    ∃ (j : I) (Ej : Datum (ρ.app j) ((baseChange (τ.app j)).obj 𝒢)),
      Compatible (Ej.reindex p (c.π.app j) (𝟙 B) (by rw [hp j, Category.comp_id])) E
        (pullbackComparison (τ.app j) (c.π.app j) lam (hlam j) 𝒢).hom := by
  -- The overlaps of the levels and of the limit.
  let O := levelPullback ρ ρ
  have hO : ∀ i, c.π.app i ≫ ρ.app i = p ≫ (constCone I B).π.app i := fun i => by
    simp [hp i]
  let cO := levelPullbackCone (c₀ := constCone I B) (c₁ := c) (c₂ := c) ρ ρ p p hO hO
  have hcO : IsLimit cO := levelPullbackConeIsLimit (c₀ := constCone I B) (c₁ := c) (c₂ := c)
    ρ ρ p p hO hO (isLimitConstCone I B) hc hc
  have : ∀ i, IsAffine (O.obj i) := fun i => by
    have : IsAffine (((Functor.const I).obj B).obj i) := ‹IsAffine B›
    exact inferInstanceAs (IsAffine (pullback (ρ.app i) (ρ.app i)))
  let τ₁ : O ⟶ (Functor.const I).obj Z := levelPullbackFst ρ ρ ≫ τ
  let τ₂ : O ⟶ (Functor.const I).obj Z := levelPullbackSnd ρ ρ ≫ τ
  have hT₂ : ∀ i, cO.π.app i ≫ fst (ρ.app i) = fst p ≫ c.π.app i := fun i => by
    simp [cO]
  have hT₁ : ∀ i, cO.π.app i ≫ snd (ρ.app i) = snd p ≫ c.π.app i := fun i => by
    simp [cO]
  have hσ₁ : ∀ i, cO.π.app i ≫ τ₁.app i = fst p ≫ lam := fun i => by
    change cO.π.app i ≫ fst (ρ.app i) ≫ τ.app i = _
    rw [reassoc_of% hT₂ i, hlam]
  have hσ₂ : ∀ i, cO.π.app i ≫ τ₂.app i = snd p ≫ lam := fun i => by
    change cO.π.app i ≫ snd (ρ.app i) ≫ τ.app i = _
    rw [reassoc_of% hT₁ i, hlam]
  obtain ⟨i, a, ha⟩ := exists_level_liftIso O τ₁ τ₂ cO hcO (fst p ≫ lam) (snd p ≫ lam)
    hσ₁ hσ₂ 𝒢 𝒢 (directOverlap p lam E)
  let A : (baseChange (fst (ρ.app i) ≫ τ.app i)).obj 𝒢 ≅
      (baseChange (snd (ρ.app i) ≫ τ.app i)).obj 𝒢 := a
  have hf : cO.π.app i ≫ fst (ρ.app i) ≫ τ.app i = fst p ≫ lam := hσ₁ i
  have hg : cO.π.app i ≫ snd (ρ.app i) ≫ τ.app i = snd p ≫ lam := hσ₂ i
  have hA : pullHom (cO.π.app i) hf hg A.hom = (directOverlap p lam E).hom := ha
  -- The triple overlaps of the levels and of the limit.
  let T := levelPullback (levelPullbackSnd ρ ρ) (levelPullbackFst ρ ρ)
  let cT := levelPullbackCone (c₀ := c) (c₁ := cO) (c₂ := cO) (levelPullbackSnd ρ ρ)
    (levelPullbackFst ρ ρ) (snd p) (fst p) hT₁ hT₂
  have hcT : IsLimit cT := levelPullbackConeIsLimit (c₀ := c) (c₁ := cO) (c₂ := cO) _ _ _ _
    hT₁ hT₂ hc hcO hcO
  have : ∀ i, IsAffine (T.obj i) := fun i =>
    inferInstanceAs
      (IsAffine (pullback ((levelPullbackSnd ρ ρ).app i) ((levelPullbackFst ρ ρ).app i)))
  let τT₁ : T ⟶ (Functor.const I).obj Z :=
    (levelPullbackFst _ _ ≫ levelPullbackFst ρ ρ) ≫ τ
  let τT₃ : T ⟶ (Functor.const I).obj Z :=
    (levelPullbackSnd _ _ ≫ levelPullbackSnd ρ ρ) ≫ τ
  have hr₁ : ∀ i, cT.π.app i ≫ p12 (ρ.app i) = p12 p ≫ cO.π.app i := fun i => by
    simp [cT]
  have hr₂ : ∀ i, cT.π.app i ≫ p23 (ρ.app i) = p23 p ≫ cO.π.app i := fun i => by
    simp [cT]
  have hσT₁ : ∀ i, cT.π.app i ≫ τT₁.app i = p1 p ≫ lam := fun i => by
    change cT.π.app i ≫ (p12 (ρ.app i) ≫ fst (ρ.app i)) ≫ τ.app i = (p12 p ≫ fst p) ≫ lam
    rw [Category.assoc, reassoc_of% hr₁ i, reassoc_of% hT₂ i, hlam, Category.assoc]
  have hσT₃ : ∀ i, cT.π.app i ≫ τT₃.app i = p3 p ≫ lam := fun i => by
    change cT.π.app i ≫ (p23 (ρ.app i) ≫ snd (ρ.app i)) ≫ τ.app i = (p23 p ≫ snd p) ≫ lam
    rw [Category.assoc, reassoc_of% hr₂ i, reassoc_of% hT₁ i, hlam, Category.assoc]
  have h₁ : cT.π.app i ≫ p1 (ρ.app i) ≫ τ.app i = p1 p ≫ lam := hσT₁ i
  have h₃ : cT.π.app i ≫ p3 (ρ.app i) ≫ τ.app i = p3 p ≫ lam := hσT₃ i
  -- The cocycle condition holds after pulling back to the limit.
  have hEq : pullHom (cT.π.app i) h₁ h₃ (cocycleLeft (ρ.app i) (τ.app i) A.hom) =
      pullHom (cT.π.app i) h₁ h₃ (cocycleRight (ρ.app i) (τ.app i) A.hom) := by
    rw [pullHom_cocycleLeft (cO.π.app i) (cT.π.app i) (hr₁ i) (hr₂ i) hf hg h₁ h₃,
      pullHom_cocycleRight (cO.π.app i) (cT.π.app i)
        (tripleMap_p13 (c.π.app i) (cO.π.app i) (hT₂ i) (hT₁ i) (cT.π.app i) (hr₁ i) (hr₂ i))
        hf hg h₁ h₃, hA]
    exact directCocycle_directOverlap p lam E
  obtain ⟨j, f, hj⟩ := exists_level_eq T τT₁ τT₃ cT hcT (p1 p ≫ lam) (p3 p ≫ lam) hσT₁ hσT₃
    𝒢 𝒢 (cocycleLeft (ρ.app i) (τ.app i) A.hom) (cocycleRight (ρ.app i) (τ.app i) A.hom) hEq
  -- Hence it holds at a later level.
  have hf' : O.map f ≫ fst (ρ.app i) ≫ τ.app i = fst (ρ.app j) ≫ τ.app j :=
    app_naturality O τ₁ f
  have hg' : O.map f ≫ snd (ρ.app i) ≫ τ.app i = snd (ρ.app j) ≫ τ.app j :=
    app_naturality O τ₂ f
  have hm₁ : O.map f ≫ fst (ρ.app i) = fst (ρ.app j) ≫ Y.map f :=
    (levelPullbackFst ρ ρ).naturality f
  have hm₂ : O.map f ≫ snd (ρ.app i) = snd (ρ.app j) ≫ Y.map f :=
    (levelPullbackSnd ρ ρ).naturality f
  have hs₁ : T.map f ≫ p12 (ρ.app i) = p12 (ρ.app j) ≫ O.map f :=
    (levelPullbackFst (levelPullbackSnd ρ ρ) (levelPullbackFst ρ ρ)).naturality f
  have hs₂ : T.map f ≫ p23 (ρ.app i) = p23 (ρ.app j) ≫ O.map f :=
    (levelPullbackSnd (levelPullbackSnd ρ ρ) (levelPullbackFst ρ ρ)).naturality f
  have k₁ : T.map f ≫ p1 (ρ.app i) ≫ τ.app i = p1 (ρ.app j) ≫ τ.app j :=
    app_naturality T τT₁ f
  have k₃ : T.map f ≫ p3 (ρ.app i) ≫ τ.app i = p3 (ρ.app j) ≫ τ.app j :=
    app_naturality T τT₃ f
  let εj := pullIso (O.map f) hf' hg' A
  have e₁ : pullHom (T.map f) k₁ k₃ (cocycleLeft (ρ.app i) (τ.app i) A.hom) =
      cocycleLeft (ρ.app j) (τ.app j) (pullHom (O.map f) hf' hg' A.hom) :=
    pullHom_cocycleLeft (B := B) (Y := Y.obj i) (Y' := Y.obj j) (Z := Z) (ρ := ρ.app i)
      (ρ' := ρ.app j) (τ := τ.app i) (τ' := τ.app j) (𝒢 := 𝒢)
      (O.map f) (T.map f) hs₁ hs₂ hf' hg' k₁ k₃ A.hom
  have hs₁₃ : T.map f ≫ p13 (ρ.app i) = p13 (ρ.app j) ≫ O.map f :=
    tripleMap_p13 (B := B) (Y := Y.obj i) (Y' := Y.obj j) (ρ := ρ.app i) (ρ' := ρ.app j)
      (Y.map f) (O.map f) hm₁ hm₂ (T.map f) hs₁ hs₂
  have e₂ : pullHom (T.map f) k₁ k₃ (cocycleRight (ρ.app i) (τ.app i) A.hom) =
      cocycleRight (ρ.app j) (τ.app j) (pullHom (O.map f) hf' hg' A.hom) :=
    pullHom_cocycleRight (B := B) (Y := Y.obj i) (Y' := Y.obj j) (Z := Z) (ρ := ρ.app i)
      (ρ' := ρ.app j) (τ := τ.app i) (τ' := τ.app j) (𝒢 := 𝒢)
      (O.map f) (T.map f) hs₁₃ hf' hg' k₁ k₃ A.hom
  have hj' : pullHom (T.map f) k₁ k₃ (cocycleLeft (ρ.app i) (τ.app i) A.hom) =
      pullHom (T.map f) k₁ k₃ (cocycleRight (ρ.app i) (τ.app i) A.hom) := hj
  have hcoc : DirectCocycle (ρ.app j) (τ.app j) εj.hom := e₁.symm.trans (hj'.trans e₂)
  -- The datum at that level restricts to the given datum.
  refine ⟨j, directDatum (ρ.app j) (τ.app j) εj hcoc, ?_⟩
  have hl : (fst p ≫ c.π.app j) ≫ ρ.app j = (snd p ≫ c.π.app j) ≫ ρ.app j := by
    rw [Category.assoc, Category.assoc, hp j, pullback.condition]
  let ℓ := pullback.lift (fst p ≫ c.π.app j) (snd p ≫ c.π.app j) hl
  have hℓ : ℓ ≫ O.map f = cO.π.app i := by
    apply pullback.hom_ext
    · rw [Category.assoc, hm₁, hT₂ i, pullback.lift_fst_assoc, Category.assoc, c.w f]
    · rw [Category.assoc, hm₂, hT₁ i, pullback.lift_snd_assoc, Category.assoc, c.w f]
  have hF₁ : ℓ ≫ fst (ρ.app j) ≫ τ.app j = fst p ≫ lam := by
    rw [pullback.lift_fst_assoc, Category.assoc, hlam]
  have hF₂ : ℓ ≫ snd (ρ.app j) ≫ τ.app j = snd p ≫ lam := by
    rw [pullback.lift_snd_assoc, Category.assoc, hlam]
  refine compatible_reindex_directDatum (C := B) (V := c.pt) (Y := Y.obj j) (Z := Z) (𝒢 := 𝒢)
    (ρ.app j) (τ.app j) p (c.π.app j) (𝟙 B) _ lam (hlam j) εj hcoc hl hF₁ hF₂ E ?_
  have hε : pullHom ℓ hF₁ hF₂ εj.hom = (directOverlap p lam E).hom :=
    (pullHom_pullHom (O.map f) ℓ hf' hg' hF₁ hF₂ A.hom).trans
      ((LimitSpreading.pullHom_congr hℓ _ _ hf hg A.hom).trans hA)
  rw [hε, ← reindexIso_hom, reindexIso_directOverlap]

end Spreading

end Langlands.GroupScheme.Descent.DirectDatum
