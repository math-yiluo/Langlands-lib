import Langlands.Cohomology.ArtinComparison.FreeModuleMatrices
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! # Transport of matrices and cokernel presentations of free sheaves of modules -/

universe v₁ u₁ v₂ u₂ u

open CategoryTheory CategoryTheory.Limits Opposite SheafOfModules

noncomputable section

namespace Langlands.Cohomology.ArtinComparison

/-- A left adjoint functor between preadditive categories with binary coproducts is additive. -/
theorem additive_of_isLeftAdjoint {C D : Type*} [Category C] [Category D] [Preadditive C]
    [Preadditive D] [HasBinaryCoproducts C] (F : C ⥤ D) [F.IsLeftAdjoint] : F.Additive := by
  have : HasBinaryBiproducts C := HasBinaryBiproducts.of_hasBinaryCoproducts
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  exact Functor.additive_of_preservesBinaryBiproducts F

/-- Direct image of sheaves of modules along a continuous functor is additive. -/
theorem additive_pushforward {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
    {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}} [Functor.IsContinuous F J K]
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R) :
    (pushforward.{u} φ).Additive where
  map_add {_ _ f g} := by
    ext X x
    rfl

section Cokernel

variable {C : Type*} [Category C] [HasZeroMorphisms C]

/-- A cokernel cofork isomorphic, through isomorphisms of the three objects, to a colimit
cokernel cofork is a colimit. -/
def isColimitCokernelCoforkOfIsos {A B D A' B' D' : C} {f : A ⟶ B} {π : B ⟶ D}
    {hπ : f ≫ π = 0} (h : IsColimit (CokernelCofork.ofπ π hπ)) (eA : A' ≅ A) (eB : B' ≅ B)
    (eD : D' ≅ D) {f' : A' ⟶ B'} {π' : B' ⟶ D'} (hf : f' ≫ eB.hom = eA.hom ≫ f)
    (hπ' : π' ≫ eD.hom = eB.hom ≫ π) (hπ'0 : f' ≫ π' = 0) :
    IsColimit (CokernelCofork.ofπ π' hπ'0) := by
  have hf' : f' = eA.hom ≫ f ≫ eB.inv := by rw [← Category.assoc, ← hf, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]
  have hπ'' : π = eB.inv ≫ π' ≫ eD.hom := by rw [hπ', Iso.inv_hom_id_assoc]
  have key : ∀ {Z : C} (g : B' ⟶ Z), f' ≫ g = 0 → f ≫ eB.inv ≫ g = 0 := fun g hg => by
    rw [← cancel_epi eA.hom, comp_zero, ← Category.assoc, ← Category.assoc, Category.assoc eA.hom,
      ← hf', hg]
  refine CokernelCofork.IsColimit.ofπ _ _
    (fun g hg => eD.hom ≫ (CokernelCofork.IsColimit.desc' h (eB.inv ≫ g) (key g hg)).1)
    (fun g hg => ?_) (fun g hg m hm => ?_)
  · have hl : π ≫ (CokernelCofork.IsColimit.desc' h (eB.inv ≫ g) (key g hg)).1 = eB.inv ≫ g :=
      (CokernelCofork.IsColimit.desc' h (eB.inv ≫ g) (key g hg)).2
    rw [← Category.assoc, hπ', Category.assoc, hl, Iso.hom_inv_id_assoc]
  · have hl : π ≫ (CokernelCofork.IsColimit.desc' h (eB.inv ≫ g) (key g hg)).1 = eB.inv ≫ g :=
      (CokernelCofork.IsColimit.desc' h (eB.inv ≫ g) (key g hg)).2
    rw [← Iso.inv_comp_eq]
    refine Cofork.IsColimit.hom_ext h ?_
    change π ≫ eD.inv ≫ m = π ≫ (CokernelCofork.IsColimit.desc' h (eB.inv ≫ g) (key g hg)).1
    rw [hl, hπ'', Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, hm]

end Cokernel

section Functor

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {S : Sheaf J RingCat.{u}}
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {C' : Type u₂} [Category.{v₂} C'] {J' : GrothendieckTopology C'}
  {S' : Sheaf J' RingCat.{u}} [HasSheafify J' AddCommGrpCat.{u}]
  [J'.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- **Transport of a cokernel presentation.** An additive functor preserving the relevant
colimits sends a cokernel presentation `free K ⟶ free I ⟶ M` with matrix `Φ` to a cokernel
presentation of any module isomorphic to the image of `M`, with matrix
`Φ.map (transportEnd G η)`. -/
theorem exists_isColimit_freeMat_map (G : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S')
    [G.Additive] (η : unit S' ≅ G.obj (unit S)) {I K : Type u} [Fintype I]
    [PreservesColimitsOfShape (Discrete I) G] [PreservesColimitsOfShape (Discrete K) G]
    [PreservesColimitsOfShape WalkingParallelPair G]
    (Φ : Matrix I K (End (unit S))) {M : SheafOfModules.{u} S} (q : free I ⟶ M)
    (hq : freeMat Φ ≫ q = 0) (h : IsColimit (CokernelCofork.ofπ q hq))
    {M' : SheafOfModules.{u} S'} (e : M' ≅ G.obj M) :
    ∃ (q' : free I ⟶ M') (hq' : freeMat (Φ.map (transportEnd G η)) ≫ q' = 0),
      Nonempty (IsColimit (CokernelCofork.ofπ q' hq')) := by
  have hG := CokernelCofork.mapIsColimit _ h G
  have hf : freeMat (Φ.map (transportEnd G η)) ≫ (mapFreeIso G I η).hom =
      (mapFreeIso G K η).hom ≫ G.map (freeMat Φ) := by
    rw [← mapFreeIso_freeMat, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hπ : ((mapFreeIso G I η).hom ≫ G.map q ≫ e.inv) ≫ e.hom =
      (mapFreeIso G I η).hom ≫ G.map q := by
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h0 : freeMat (Φ.map (transportEnd G η)) ≫ (mapFreeIso G I η).hom ≫ G.map q ≫ e.inv = 0 := by
    rw [← Category.assoc, hf, Category.assoc, ← G.map_comp_assoc, hq, G.map_zero, zero_comp,
      comp_zero]
  exact ⟨_, h0, ⟨isColimitCokernelCoforkOfIsos (hπ := (CokernelCofork.ofπ q hq).map_condition G)
    hG (mapFreeIso G K η) (mapFreeIso G I η) e hf hπ h0⟩⟩

end Functor

section Pullback

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}} [Functor.IsContinuous F J K]
  (ψ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
  [(pushforward.{u} ψ).IsRightAdjoint] [F.Final]

/-- Pullback of sheaves of modules sends multiplication by a section `a` of `S` over a terminal
object to multiplication by its image `b` in `R`. -/
theorem transportEnd_pullback_scalarEnd [(pullback.{u} ψ).Additive] {T : Cᵒᵖ} (hT : IsInitial T)
    {T' : Dᵒᵖ} (hT' : IsInitial T') (a : S.obj.obj T) (b : R.obj.obj T')
    (hab : ∀ Y : Cᵒᵖ, R.obj.map (hT'.to (op (F.obj Y.unop))) b =
      ψ.hom.app Y (S.obj.map (hT.to Y) a)) :
    transportEnd (pullback.{u} ψ) (asIso (pullbackObjUnitToUnit ψ)).symm (scalarEnd hT a) =
      scalarEnd hT' b := by
  ext1
  rw [transportEnd_asHom]
  simp only [Iso.symm_hom, Iso.symm_inv, asIso_hom, asIso_inv, IsIso.inv_comp_eq]
  apply ((pullbackPushforwardAdjunction.{u} ψ).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit]
  apply ((pushforward.{u} ψ).obj (unit R)).unitHomEquiv.injective
  ext Y
  change ψ.hom.app Y ((1 : S.obj.obj Y) * S.obj.map (hT.to Y) a) =
    @HMul.hMul (R.obj.obj (op (F.obj Y.unop))) (R.obj.obj (op (F.obj Y.unop))) _ _
      (ψ.hom.app Y (1 : S.obj.obj Y)) (R.obj.map (hT'.to (op (F.obj Y.unop))) b)
  rw [one_mul, ← hab]
  exact (one_mul _).symm.trans (congrArg (· * R.obj.map (hT'.to (op (F.obj Y.unop))) b)
    (map_one (ψ.hom.app Y).hom).symm)

end Pullback

section OverMap

variable {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D} (R : Sheaf K RingCat.{u})

/-- Restriction along `Over.map f` sends multiplication by a section `a` over the terminal object
of `Over Y` to multiplication by a section `b` over the terminal object of `Over X` that agrees
with `a` on every object of `Over X`. -/
theorem transportEnd_overMap_scalarEnd {X Y : D} (f : X ⟶ Y) [(overMap R f).Additive]
    {T : (Over Y)ᵒᵖ} (hT : IsInitial T) {T' : (Over X)ᵒᵖ} (hT' : IsInitial T')
    (a : (R.over Y).obj.obj T) (b : (R.over X).obj.obj T')
    (hab : ∀ W : (Over X)ᵒᵖ, (R.over X).obj.map (hT'.to W) b =
      (R.over Y).obj.map (hT.to (op ((Over.map f).obj W.unop))) a) :
    transportEnd (overMap R f) (overMapUnitIso f).symm (scalarEnd hT a) = scalarEnd hT' b := by
  ext1
  rw [transportEnd_asHom]
  apply (unit (R.over X)).unitHomEquiv.injective
  ext W
  change (1 : (R.over Y).obj.obj (op ((Over.map f).obj W.unop))) *
      (R.over Y).obj.map (hT.to (op ((Over.map f).obj W.unop))) a =
    (1 : (R.over X).obj.obj W) * (R.over X).obj.map (hT'.to W) b
  rw [hab]
  rfl

end OverMap

end Langlands.Cohomology.ArtinComparison
