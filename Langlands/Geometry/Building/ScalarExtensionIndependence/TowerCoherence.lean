import Langlands.GroupScheme.Reductive.GaloisPinningBaseChange

/-! # Coherence of the tower comparisons of base changes -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme

/-- The tower comparison `T_{bK} ≅ (T_{bL})_j` followed by the two projections is the
projection of `T_{bK}` to `T`. -/
theorem towerIsoOf_hom_fst_fst {B SL SK : Scheme.{u}} (bL : SL ⟶ B) (j : SK ⟶ SL)
    (T : CommGroupScheme B) (bK : SK ⟶ B) (hc : j ≫ bL = bK) :
    (CommGroupScheme.groupHom (StarActionFiniteStage.towerIsoOf bL j T bK hc).hom).hom.hom.left ≫
        pullback.fst ((CommGroupScheme.baseChange bL).obj T).X.hom j ≫ pullback.fst T.X.hom bL =
      pullback.fst T.X.hom bK := by
  subst hc
  have h1 := baseChangeCompIso_inv_fst bL j T.toGrp
  have h2 : (baseChangeCompIso bL j T.toGrp).hom.hom.hom.left ≫
      (baseChangeCompIso bL j T.toGrp).inv.hom.hom.left = 𝟙 _ :=
    congrArg (fun f => f.hom.hom.left) (baseChangeCompIso bL j T.toGrp).hom_inv_id
  simp only [StarActionFiniteStage.towerIsoOf, eqToIso_refl, Iso.refl_trans]
  change (baseChangeCompIso bL j T.toGrp).hom.hom.hom.left ≫
      pullback.fst (pullback.snd T.X.hom bL) j ≫ pullback.fst T.X.hom bL = _
  rw [← h1, ← Category.assoc, h2]
  exact Category.id_comp _

/-- The base change of a homomorphism commutes with the first projections. -/
theorem baseChange_map_left_fst {B S : Scheme.{u}} (b : S ⟶ B) {T U : CommGroupScheme B}
    (f : T ⟶ U) :
    (CommGroupScheme.groupHom ((CommGroupScheme.baseChange b).map f)).hom.hom.left ≫
        pullback.fst U.X.hom b =
      pullback.fst T.X.hom b ≫ (CommGroupScheme.groupHom f).hom.hom.left := by
  change ((Over.pullback b).map (CommGroupScheme.groupHom f).hom.hom).left ≫ _ = _
  simp

/-- **Coherence of tower comparisons.** For base maps `S₃ → S₂ → S₁ → B`, the two ways of
identifying `T_{S₃}` with `((T_{S₁})_{S₂})_{S₃}` through tower comparisons agree. -/
theorem towerIsoOf_coherence {B S₁ S₂ S₃ : Scheme.{u}} (b₁ : S₁ ⟶ B) (j₁₂ : S₂ ⟶ S₁)
    (j₂₃ : S₃ ⟶ S₂) (b₂ : S₂ ⟶ B) (b₃ : S₃ ⟶ B) (j₁₃ : S₃ ⟶ S₁) (T : CommGroupScheme B)
    (h₁₂ : j₁₂ ≫ b₁ = b₂) (h₂₃ : j₂₃ ≫ b₂ = b₃) (h₁₃ : j₁₃ ≫ b₁ = b₃) (h₁₃' : j₂₃ ≫ j₁₂ = j₁₃) :
    (StarActionFiniteStage.towerIsoOf b₁ j₁₃ T b₃ h₁₃).hom ≫
        (StarActionFiniteStage.towerIsoOf j₁₂ j₂₃ ((CommGroupScheme.baseChange b₁).obj T) j₁₃
          h₁₃').hom =
      (StarActionFiniteStage.towerIsoOf b₂ j₂₃ T b₃ h₂₃).hom ≫
        (CommGroupScheme.baseChange j₂₃).map
          (StarActionFiniteStage.towerIsoOf b₁ j₁₂ T b₂ h₁₂).hom := by
  have F1 := towerIsoOf_hom_fst_fst j₁₂ j₂₃ ((CommGroupScheme.baseChange b₁).obj T) j₁₃ h₁₃'
  have F2 := towerIsoOf_hom_fst_fst b₁ j₁₃ T b₃ h₁₃
  have F3 := towerIsoOf_hom_fst_fst b₂ j₂₃ T b₃ h₂₃
  have F4 := towerIsoOf_hom_fst_fst b₁ j₁₂ T b₂ h₁₂
  have F5 := baseChange_map_left_fst j₂₃ (StarActionFiniteStage.towerIsoOf b₁ j₁₂ T b₂ h₁₂).hom
  have W13 : (CommGroupScheme.groupHom
        (StarActionFiniteStage.towerIsoOf b₁ j₁₃ T b₃ h₁₃).hom).hom.hom.left ≫
      pullback.snd ((CommGroupScheme.baseChange b₁).obj T).X.hom j₁₃ = pullback.snd T.X.hom b₃ :=
    Over.w (CommGroupScheme.groupHom (StarActionFiniteStage.towerIsoOf b₁ j₁₃ T b₃ h₁₃).hom).hom.hom
  have W' : (CommGroupScheme.groupHom (StarActionFiniteStage.towerIsoOf j₁₂ j₂₃
        ((CommGroupScheme.baseChange b₁).obj T) j₁₃ h₁₃').hom).hom.hom.left ≫
      pullback.snd ((CommGroupScheme.baseChange j₁₂).obj
        ((CommGroupScheme.baseChange b₁).obj T)).X.hom j₂₃ =
      pullback.snd ((CommGroupScheme.baseChange b₁).obj T).X.hom j₁₃ :=
    Over.w (CommGroupScheme.groupHom (StarActionFiniteStage.towerIsoOf j₁₂ j₂₃
        ((CommGroupScheme.baseChange b₁).obj T) j₁₃ h₁₃').hom).hom.hom
  have W23 : (CommGroupScheme.groupHom
        (StarActionFiniteStage.towerIsoOf b₂ j₂₃ T b₃ h₂₃).hom).hom.hom.left ≫
      pullback.snd ((CommGroupScheme.baseChange b₂).obj T).X.hom j₂₃ = pullback.snd T.X.hom b₃ :=
    Over.w (CommGroupScheme.groupHom (StarActionFiniteStage.towerIsoOf b₂ j₂₃ T b₃ h₂₃).hom).hom.hom
  have Wm : (CommGroupScheme.groupHom ((CommGroupScheme.baseChange j₂₃).map
        (StarActionFiniteStage.towerIsoOf b₁ j₁₂ T b₂ h₁₂).hom)).hom.hom.left ≫
      pullback.snd ((CommGroupScheme.baseChange j₁₂).obj
        ((CommGroupScheme.baseChange b₁).obj T)).X.hom j₂₃ =
      pullback.snd ((CommGroupScheme.baseChange b₂).obj T).X.hom j₂₃ :=
    Over.w (CommGroupScheme.groupHom ((CommGroupScheme.baseChange j₂₃).map
        (StarActionFiniteStage.towerIsoOf b₁ j₁₂ T b₂ h₁₂).hom)).hom.hom
  have C3 : pullback.fst ((CommGroupScheme.baseChange j₁₂).obj
        ((CommGroupScheme.baseChange b₁).obj T)).X.hom j₂₃ ≫
      pullback.snd ((CommGroupScheme.baseChange b₁).obj T).X.hom j₁₂ =
      pullback.snd ((CommGroupScheme.baseChange j₁₂).obj
        ((CommGroupScheme.baseChange b₁).obj T)).X.hom j₂₃ ≫ j₂₃ :=
    pullback.condition
  have C2 : pullback.fst ((CommGroupScheme.baseChange b₁).obj T).X.hom j₁₂ ≫
      pullback.snd T.X.hom b₁ =
      pullback.snd ((CommGroupScheme.baseChange b₁).obj T).X.hom j₁₂ ≫ j₁₂ :=
    pullback.condition
  apply congrArg Additive.ofMul
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  change (CommGroupScheme.groupHom
        (StarActionFiniteStage.towerIsoOf b₁ j₁₃ T b₃ h₁₃).hom).hom.hom.left ≫
      (CommGroupScheme.groupHom (StarActionFiniteStage.towerIsoOf j₁₂ j₂₃
        ((CommGroupScheme.baseChange b₁).obj T) j₁₃ h₁₃').hom).hom.hom.left =
    (CommGroupScheme.groupHom (StarActionFiniteStage.towerIsoOf b₂ j₂₃ T b₃ h₂₃).hom).hom.hom.left ≫
      (CommGroupScheme.groupHom ((CommGroupScheme.baseChange j₂₃).map
        (StarActionFiniteStage.towerIsoOf b₁ j₁₂ T b₂ h₁₂).hom)).hom.hom.left
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [Category.assoc]
        rw [reassoc_of% F1, F2, reassoc_of% F5, F4, F3]
      · simp only [Category.assoc]
        rw [C2]
        simp only [← Category.assoc]
        simp only [Category.assoc]
        rw [reassoc_of% C3, reassoc_of% W', reassoc_of% W13, reassoc_of% Wm, reassoc_of% W23]
    · simp only [Category.assoc]
      rw [C3, reassoc_of% W', reassoc_of% W13, reassoc_of% Wm, reassoc_of% W23]
  · simp only [Category.assoc]
    rw [W', W13, Wm, W23]

/-- **Coherence of the field tower comparisons.** For fields `k ⊆ ℓ ⊆ K ⊆ L`, the two ways of
identifying `T_L` with `((T_ℓ)_K)_L` through the tower comparisons agree. -/
theorem torusTowerIso_coherence (k ℓ K L : Type u) [Field k] [Field ℓ] [Field K] [Field L]
    [Algebra k ℓ] [Algebra k K] [Algebra k L] [Algebra ℓ K] [Algebra ℓ L] [Algebra K L]
    [IsScalarTower k ℓ K] [IsScalarTower k ℓ L] [IsScalarTower k K L] [IsScalarTower ℓ K L]
    (T : CommGroupScheme (Spec (CommRingCat.of k))) :
    (torusTowerIso k ℓ L T).hom ≫
        (torusTowerIso ℓ K L ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T)).hom =
      (torusTowerIso k K L T).hom ≫
        (CommGroupScheme.baseChange (algebraBaseMap K L)).map (torusTowerIso k ℓ K T).hom :=
  towerIsoOf_coherence (algebraBaseMap k ℓ) (algebraBaseMap ℓ K) (algebraBaseMap K L)
    (algebraBaseMap k K) (algebraBaseMap k L) (algebraBaseMap ℓ L) T
    (algebraBaseMap_comp_algebraBaseMap k ℓ K) (algebraBaseMap_comp_algebraBaseMap k K L)
    (algebraBaseMap_comp_algebraBaseMap k ℓ L) (algebraBaseMap_comp_algebraBaseMap ℓ K L)

end Langlands.GroupScheme
