import Langlands.Correspondence.Laumon.CondensedCharacterImages
import WeilConjectures.AlgebraicGeometry.ArtinSchreierTrace.ArtinSchreierCoefficientPull
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.CoefficientLinear
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.CondensedModulePushforwardMonoidal
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.UnitCoherence

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory
open AlgebraicGeometry.ProEtale
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ArtinSchreierTrace

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
  [MonObj Λ] [IsCommMonObj Λ]

private abbrev CoeffModules (X : Scheme.{u}) :=
  Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)

attribute [local instance] coefficientLinear

private abbrev CoeffPushforward {X : Scheme.{u}} (Y : Over X) :=
  (CondensedRing.lowerStar Λ Y.hom).obj (condensedUnit Λ Y.left)

attribute [local irreducible] CondensedRing.upperStar
  CondensedRing.upperStarLowerStarAdjunction

private theorem scalarOnPushforward_eq_smul {X : Scheme.{u}} (Y : Over X)
    (a : MonObj.Γ Λ) :
    (CondensedRing.lowerStar Λ Y.hom).map
        (Mod.regularEndRingHom (MonObj.Γ.mapFunctorMonoidHom (upperStarFromPoint Y.left) a)).asHom =
      a • 𝟙 (CoeffPushforward Λ Y) := by
  let R := CondensedRing.lowerStar Λ Y.hom
  let N := condensedUnit Λ Y.left
  let : R.Linear (MonObj.Γ Λ) :=
    CondensedRing.linear_lowerStar Λ (RingHom.id (MonObj.Γ Λ)) Y.hom
  have h : (Mod.regularEndRingHom
      (MonObj.Γ.mapFunctorMonoidHom (upperStarFromPoint Y.left) a)).asHom = a • 𝟙 N :=
    Mod.regularEndRingHom_eq_smul
      (MonObj.Γ.mapFunctor (upperStarFromPoint Y.left) (R := Λ)) a
  calc
    _ = R.map (a • 𝟙 N) := congrArg R.map h
    _ = a • R.map (𝟙 N) := R.map_smul a _
    _ = _ := congrArg (fun t : R.obj N ⟶ R.obj N ↦ a • t) (R.map_id N)

/-- An eigenrelation stated using scalar multiplication gives the coefficient endomorphism
relation in `CondensedEigenmap`. -/
theorem condensedEigenmap_of_smul {X : Scheme.{u}} (Y : Over X)
    (G : Type u) [AddCommGroup G] [Fintype G] (σ : Multiplicative G →* Aut Y)
    (χ : AddChar G (MonObj.Γ Λ)) {M : CoeffModules Λ X} (i : M ⟶ CoeffPushforward Λ Y)
    (eigen : ∀ a, i ≫ condensedPull Λ (σ (Multiplicative.ofAdd a)).asIso.hom = χ a • i)
    (adjoint : IsIso ((CondensedRing.upperStar Λ Y.hom).map i ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ Y.hom).counit.app (condensedUnit Λ Y.left))) :
    CondensedEigenmap Λ Y G σ χ i := by
  refine ⟨fun a ↦ ?_, adjoint⟩
  let P := CoeffPushforward Λ Y
  calc
    _ = χ a • i := eigen a
    _ = i ≫ (χ a • 𝟙 P) := by rw [Linear.comp_smul, Category.comp_id]
    _ = _ := congrArg (fun t : P ⟶ P ↦ i ≫ t) (scalarOnPushforward_eq_smul Λ Y (χ a)).symm

private theorem pull_comp_eigen_of_equivariant {X : Scheme.{u}} {Y Z : Over X}
    (h : Z ⟶ Y) (a : Z ⟶ Z) (b : Y ⟶ Y) (w : a ≫ h = h ≫ b)
    {M : CoeffModules Λ X} (i : M ⟶ CoeffPushforward Λ Y)
    (r : MonObj.Γ Λ) (hi : i ≫ condensedPull Λ b = r • i) :
    (i ≫ condensedPull Λ h) ≫ condensedPull Λ a = r • (i ≫ condensedPull Λ h) := by
  calc
    _ = i ≫ condensedPull Λ (a ≫ h) := by rw [condensedPull_comp, Category.assoc]
    _ = i ≫ condensedPull Λ (h ≫ b) := congrArg (fun t ↦ i ≫ condensedPull Λ t) w
    _ = (i ≫ condensedPull Λ b) ≫ condensedPull Λ h := by
      rw [condensedPull_comp, Category.assoc]
    _ = _ := by rw [hi, Linear.smul_comp]

/-- An invertible adjoint stays invertible after pulling coefficient functions along a cover map. -/
theorem coverMap_adjoint_isIso {X T : Scheme.{u}} (π : T ⟶ X)
    {Y : Over X} (h : Over.mk π ⟶ Y)
    {M : CoeffModules Λ X} (i : M ⟶ CoeffPushforward Λ Y)
    (hi : IsIso ((CondensedRing.upperStar Λ Y.hom).map i ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ Y.hom).counit.app (condensedUnit Λ Y.left))) :
    IsIso ((CondensedRing.upperStar Λ π).map (i ≫ condensedPull Λ h) ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ π).counit.app (condensedUnit Λ T)) := by
  let := hi
  have he := isIso_condensedEvaluation_of_adjoint Λ π h i
  unfold condensedEvaluation at he
  exact he

/-- Pulling coefficient functions back along a compatible map of covers gives the induced
character for the resulting map with invertible adjoint. -/
theorem condensedEigenmap_comp_cover {X : Scheme.{u}}
    {Y Z : Over X} (h : Z ⟶ Y)
    (G : Type u) [AddCommGroup G] [Fintype G]
    (σ : Multiplicative G →* Aut Z) (χ : AddChar G (MonObj.Γ Λ))
    (τ : G → (Y ⟶ Y)) (w : ∀ a, (σ (Multiplicative.ofAdd a)).asIso.hom ≫ h = h ≫ τ a)
    {M : CoeffModules Λ X} (i : M ⟶ CoeffPushforward Λ Y)
    (eigen : ∀ a, i ≫ condensedPull Λ (τ a) = χ a • i)
    (adjoint : IsIso ((CondensedRing.upperStar Λ Z.hom).map (i ≫ condensedPull Λ h) ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ Z.hom).counit.app (condensedUnit Λ Z.left))) :
    CondensedEigenmap Λ Z G σ χ (i ≫ condensedPull Λ h) :=
  condensedEigenmap_of_smul Λ Z G σ χ _
    (fun a ↦ pull_comp_eigen_of_equivariant Λ h _ _ (w a) i (χ a) (eigen a))
    adjoint

section Tensor

attribute [local instance] CondensedRing.moduleLowerStarMonoidal

/-- Multiplication of sections in the direct image of the regular coefficient module. -/
def condensedPushforwardMul {X : Scheme.{u}} (Y : Over X) :
    CoeffPushforward Λ Y ⊗ CoeffPushforward Λ Y ⟶ CoeffPushforward Λ Y :=
  Functor.LaxMonoidal.μ (CondensedRing.lowerStar Λ Y.hom)
    (condensedUnit Λ Y.left) (condensedUnit Λ Y.left) ≫
    (CondensedRing.lowerStar Λ Y.hom).map (λ_ (condensedUnit Λ Y.left)).hom

private theorem coefficientLift_eq_laxUnit {X T : Scheme.{u}} (g : T ⟶ X) :
    Mod.regularLift ((CondensedRing.lowerStar Λ g).obj (condensedUnit Λ T))
        (MonObj.one ≫ condensedPushforwardHom Λ g) =
      Functor.LaxMonoidal.ε (CondensedRing.lowerStar Λ g) := by
  rw [condensedCoefficientLift_eq_adjunct Λ g,
    Adjunction.IsMonoidal.leftAdjoint_ε (adj := CondensedRing.upperStarLowerStarAdjunction Λ g),
    Functor.Monoidal.εIso_inv, Adjunction.homEquiv_unit]

private theorem condensedPull_eq_laxUnit {X : Scheme.{u}} (Y : Over X) (a : Y ⟶ Y) :
    condensedPull Λ a =
      (CondensedRing.lowerStar Λ Y.hom).map
          (Functor.LaxMonoidal.ε (CondensedRing.lowerStar Λ a.left)) ≫
        (CondensedRing.lowerStarComp Λ a.left Y.hom).hom.app (condensedUnit Λ Y.left) ≫
        (CondensedRing.lowerStarCongr Λ (Over.w a)).hom.app (condensedUnit Λ Y.left) := by
  unfold condensedPull
  exact congrArg (fun t ↦ (CondensedRing.lowerStar Λ Y.hom).map t ≫
    (CondensedRing.lowerStarComp Λ a.left Y.hom).hom.app (condensedUnit Λ Y.left) ≫
    (CondensedRing.lowerStarCongr Λ (Over.w a)).hom.app (condensedUnit Λ Y.left))
    (coefficientLift_eq_laxUnit Λ a.left)

private theorem laxUnit_preserves_mul
    {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
    (H : C ⥤ C) (G : C ⥤ D) [H.LaxMonoidal] [G.LaxMonoidal]
    (c : H ⋙ G ⟶ G) [NatTrans.IsMonoidal c] :
    let t := G.map (Functor.LaxMonoidal.ε H) ≫ c.app (𝟙_ C)
    (Functor.LaxMonoidal.μ G (𝟙_ C) (𝟙_ C) ≫ G.map (λ_ (𝟙_ C)).hom) ≫ t =
      (t ⊗ₘ t) ≫ Functor.LaxMonoidal.μ G (𝟙_ C) (𝟙_ C) ≫ G.map (λ_ (𝟙_ C)).hom := by
  let t := G.map (Functor.LaxMonoidal.ε H) ≫ c.app (𝟙_ C)
  let : IsMonHom t := by dsimp only [t]; infer_instance
  exact IsMonHom.mul_hom t

theorem condensedPushforwardMul_deck {X : Scheme.{u}} (Y : Over X) (a : Y ⟶ Y) :
    condensedPushforwardMul Λ Y ≫ condensedPull Λ a =
      (condensedPull Λ a ⊗ₘ condensedPull Λ a) ≫ condensedPushforwardMul Λ Y := by
  let H := CondensedRing.lowerStar Λ a.left
  let G := CondensedRing.lowerStar Λ Y.hom
  let c : H ⋙ G ⟶ G := (CondensedRing.lowerStarComp Λ a.left Y.hom).hom ≫
    (CondensedRing.lowerStarCongr Λ (Over.w a)).hom
  have := CondensedRing.moduleLowerStarCompIsMonoidal Λ a.left Y.hom
  have := CondensedRing.moduleLowerStarCongrIsMonoidal Λ (Over.w a)
  let : NatTrans.IsMonoidal c := by dsimp only [c]; infer_instance
  have hh := laxUnit_preserves_mul H G c
  simpa only [condensedPull_eq_laxUnit, condensedPushforwardMul, H, G, c, NatTrans.comp_app,
    Mod.tensorUnit_eq_regular, condensedUnit, Category.assoc] using! hh

private theorem adjoint_tensor_to_unit_isIso
    {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
    {L : C ⥤ D} {R : D ⥤ C} [L.Monoidal] [R.LaxMonoidal]
    (adj : L ⊣ R) [adj.IsMonoidal] {M N : C}
    (i : M ⟶ R.obj (𝟙_ D)) (j : N ⟶ R.obj (𝟙_ D))
    [hi : IsIso (L.map i ≫ adj.counit.app (𝟙_ D))]
    [hj : IsIso (L.map j ≫ adj.counit.app (𝟙_ D))] :
    IsIso (L.map ((i ⊗ₘ j) ≫ Functor.LaxMonoidal.μ R (𝟙_ D) (𝟙_ D) ≫
      R.map (λ_ (𝟙_ D)).hom) ≫ adj.counit.app (𝟙_ D)) := by
  have hn := adj.counit.naturality (λ_ (𝟙_ D)).hom
  simp only [Functor.comp_map, Functor.id_map] at hn
  have h : L.map ((i ⊗ₘ j) ≫ Functor.LaxMonoidal.μ R (𝟙_ D) (𝟙_ D) ≫
      R.map (λ_ (𝟙_ D)).hom) ≫ adj.counit.app (𝟙_ D) =
    Functor.OplaxMonoidal.δ L M N ≫
      ((L.map i ≫ adj.counit.app (𝟙_ D)) ⊗ₘ (L.map j ≫ adj.counit.app (𝟙_ D))) ≫
      (λ_ (𝟙_ D)).hom := by
    simp only [Functor.map_comp, Category.assoc, hn]
    rw [Adjunction.map_μ_comp_counit_app_tensor_assoc adj (𝟙_ D) (𝟙_ D)]
    rw [← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom_assoc]
  rw [h]
  infer_instance

private theorem tensor_adjoint_isIso {X : Scheme.{u}} (Y : Over X)
    {M N : CoeffModules Λ X} (i : M ⟶ CoeffPushforward Λ Y) (j : N ⟶ CoeffPushforward Λ Y)
    [hi : IsIso ((CondensedRing.upperStar Λ Y.hom).map i ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ Y.hom).counit.app (condensedUnit Λ Y.left))]
    [hj : IsIso ((CondensedRing.upperStar Λ Y.hom).map j ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ Y.hom).counit.app (condensedUnit Λ Y.left))] :
    IsIso ((CondensedRing.upperStar Λ Y.hom).map ((i ⊗ₘ j) ≫ condensedPushforwardMul Λ Y) ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ Y.hom).counit.app (condensedUnit Λ Y.left)) := by
  have := CondensedRing.moduleAdjunctionIsMonoidal Λ Y.hom
  exact adjoint_tensor_to_unit_isIso
    (CondensedRing.upperStarLowerStarAdjunction Λ Y.hom) i j (hi := hi) (hj := hj)

private theorem tensor_mul_eigen {C R : Type*} [Category C] [Preadditive C]
    [CommRing R] [Linear R C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]
    {M N P : C} (μ : P ⊗ P ⟶ P) (t : P ⟶ P) (ht : μ ≫ t = (t ⊗ₘ t) ≫ μ)
    (i : M ⟶ P) (j : N ⟶ P) (r s : R) (hi : i ≫ t = r • i) (hj : j ≫ t = s • j) :
    ((i ⊗ₘ j) ≫ μ) ≫ t = (r * s) • ((i ⊗ₘ j) ≫ μ) := by
  rw [Category.assoc, ht, ← Category.assoc, tensorHom_comp_tensorHom, hi, hj]
  simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm s]

private theorem eigenmap_smul {X : Scheme.{u}} (Y : Over X)
    (G : Type u) [AddCommGroup G] [Fintype G] (σ : Multiplicative G →* Aut Y)
    (χ : AddChar G (MonObj.Γ Λ)) {M : CoeffModules Λ X}
    (i : M ⟶ CoeffPushforward Λ Y) (hi : CondensedEigenmap Λ Y G σ χ i) (a : G) :
    i ≫ condensedPull Λ (σ (Multiplicative.ofAdd a)).asIso.hom = χ a • i := by
  let P := CoeffPushforward Λ Y
  calc
    _ = i ≫ (χ a • 𝟙 P) := (hi.1 a).trans
      (congrArg (fun t : P ⟶ P ↦ i ≫ t) (scalarOnPushforward_eq_smul Λ Y (χ a)))
    _ = _ := by rw [Linear.comp_smul, Category.comp_id]

/-- Products of two character eigenmaps transform by the product character. The
adjoint of their product is invertible by monoidality of pullback. -/
theorem condensedEigenmap_tensor {X : Scheme.{u}} (Y : Over X)
    (G : Type u) [AddCommGroup G] [Fintype G] (σ : Multiplicative G →* Aut Y)
    (χ ψ : AddChar G (MonObj.Γ Λ)) {M N : CoeffModules Λ X}
    (i : M ⟶ CoeffPushforward Λ Y) (j : N ⟶ CoeffPushforward Λ Y)
    (hi : CondensedEigenmap Λ Y G σ χ i) (hj : CondensedEigenmap Λ Y G σ ψ j) :
    CondensedEigenmap Λ Y G σ (χ * ψ) ((i ⊗ₘ j) ≫ condensedPushforwardMul Λ Y) := by
  let scalars : MonObj.Γ Λ →+* MonObj.Γ (condensedRingObj Λ X) :=
    MonObj.Γ.mapFunctor (upperStarFromPoint X) (R := Λ)
  let : MonoidalLinear (MonObj.Γ Λ) (CoeffModules Λ X) :=
    @Mod.monoidalLinearOfRingHom _ _ _ _ _ _ _ _ _ (condensedRingObj Λ X) _
      (ProEtale.isCommMonObj_condensedRingObj Λ X) _ _ scalars
  apply condensedEigenmap_of_smul Λ Y G σ (χ * ψ)
  · intro a
    let b := (σ (Multiplicative.ofAdd a)).asIso.hom
    exact tensor_mul_eigen (condensedPushforwardMul Λ Y) (condensedPull Λ b)
      (condensedPushforwardMul_deck Λ Y b) i j (χ a) (ψ a)
      (eigenmap_smul Λ Y G σ χ i hi a) (eigenmap_smul Λ Y G σ ψ j hj a)
  · let := hi.2
    let := hj.2
    exact tensor_adjoint_isIso Λ Y i j

end Tensor

end AlgebraicGeometry.ArtinSchreierTrace
