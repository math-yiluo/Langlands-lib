import Langlands.Shimura.PEL.HarrisTaylorCMBettiTransport
import Langlands.Cohomology.TopologicalCohomologyPullback

/-! # The contravariant Harris CM Betti cohomology on small levels -/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.Shimura.Coefficients
open Langlands.Cohomology.TopologicalDerivedSections
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit

private def pushforwardEqHom {K : Type} [CommRing K] {X Y : TopCat.{0}}
    {f g : X ⟶ Y} (h : f = g) (A : X.Sheaf (ModuleCat.{0} K)) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj A ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{0} K) g).obj A :=
  ⟨(TopCat.Presheaf.pushforwardEq h A.obj).hom⟩

private theorem cohomologyPushforwardMap_congr {K : Type} [CommRing K]
    {X Y : TopCat.{0}} {f g : X ⟶ Y} (h : f = g) (n : ℕ)
    {A : Y.Sheaf (ModuleCat.{0} K)} {B : X.Sheaf (ModuleCat.{0} K)}
    (a : A ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj B) :
    cohomologyPushforwardMap K g n (a ≫ pushforwardEqHom h B) =
      cohomologyPushforwardMap K f n a := by
  subst h
  have he : pushforwardEqHom (Eq.refl f) B = 𝟙 _ := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext O
    simp only [pushforwardEqHom, TopCat.Presheaf.pushforwardEq_hom_app, eqToHom_refl,
      CategoryTheory.Functor.map_id]
    rfl
  rw [he, Category.comp_id]

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "X" => cmHarrisComplexPointTower D C
local notation "P" => cmHarrisLocalSystemPresheaf D C ρ
local notation "S" => cmHarrisLocalSystem D C ρ
local notation "presheafImage" a:max => TopCat.Presheaf.pushforward (ModuleCat.{0} K) a
local notation "sheafImage" a:max => TopCat.Sheaf.pushforward (ModuleCat.{0} K) a
local notation "η" V:max =>
  toSheafify (Opens.grothendieckTopology (cmHarrisComplexPoints D C V)) (P V)

variable {U V T : SmallCMLevel D}

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
private theorem cmHarrisLocalPresheafPullback_comp (a : T ⟶ V) (b : V ⟶ U) :
    cmHarrisLocalPresheafPullback D C ρ b ≫
        (presheafImage ((X).map b)).map (cmHarrisLocalPresheafPullback D C ρ a) =
      cmHarrisLocalPresheafPullback D C ρ (a ≫ b) ≫
        (TopCat.Presheaf.pushforwardEq ((X).map_comp a b) (P T)).hom := by
  apply NatTrans.ext
  funext O
  simp only [NatTrans.comp_app, TopCat.Presheaf.pushforward_map_app',
    TopCat.Presheaf.pushforwardEq_hom_app]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext p
  change f.1 ⟨cmHarrisComplexTransportLift D C b (cmHarrisComplexTransportLift D C a p.1), _⟩ =
    f.1 ⟨cmHarrisComplexTransportLift D C (a ≫ b) p.1, _⟩
  exact congrArg f.1 (Subtype.ext (cmHarrisComplexTransportLift_comp D C a b p.1))

omit [NumberField K] in
private theorem pushforwardEq_natural {X₁ X₂ : TopCat.{0}} {f g : X₁ ⟶ X₂}
    (h : f = g) {P₁ P₂ : X₁.Presheaf (ModuleCat.{0} K)} (u : P₁ ⟶ P₂) :
    (presheafImage f).map u ≫ (TopCat.Presheaf.pushforwardEq h P₂).hom =
      (TopCat.Presheaf.pushforwardEq h P₁).hom ≫ (presheafImage g).map u := by
  subst h
  apply NatTrans.ext
  funext O
  simp

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
private theorem cmHarrisLocalSystemPushforwardMap_comp (a : T ⟶ V) (b : V ⟶ U) :
    cmHarrisLocalSystemPushforwardMap D C ρ b ≫
        (sheafImage ((X).map b)).map (cmHarrisLocalSystemPushforwardMap D C ρ a) =
      cmHarrisLocalSystemPushforwardMap D C ρ (a ≫ b) ≫
        pushforwardEqHom ((X).map_comp a b) (S T) := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _
    (((sheafImage ((X).map a ≫ (X).map b)).obj (S T)).property)
  change (η U) ≫ (cmHarrisLocalSystemPushforwardMap D C ρ b).hom ≫
      (presheafImage ((X).map b)).map (cmHarrisLocalSystemPushforwardMap D C ρ a).hom =
    (η U) ≫ (cmHarrisLocalSystemPushforwardMap D C ρ (a ≫ b)).hom ≫
      (TopCat.Presheaf.pushforwardEq ((X).map_comp a b) (S T).obj).hom
  simp only [← Category.assoc, cmHarrisLocalSystemPushforwardMap_fac]
  simp only [Category.assoc]
  rw [← CategoryTheory.Functor.map_comp, cmHarrisLocalSystemPushforwardMap_fac,
    CategoryTheory.Functor.map_comp]
  erw [pushforwardEq_natural ((X).map_comp a b) (η T)]
  simp only [← Category.assoc, cmHarrisLocalPresheafPullback_comp]
  rfl

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
private theorem cmHarrisLocalPresheafPullback_of_mem (b : U ⟶ U)
    (hb : ((cmHarrisInverseOppositeLevel D).map b).element ∈ (inverseOpposite U.obj).subgroup)
    (h : (X).map b = 𝟙 _) :
    cmHarrisLocalPresheafPullback D C ρ b ≫ (TopCat.Presheaf.pushforwardEq h (P U)).hom = 𝟙 _ := by
  apply NatTrans.ext
  funext O
  simp only [NatTrans.comp_app, TopCat.Presheaf.pushforwardEq_hom_app, NatTrans.id_app]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext p
  change f.1 ⟨cmHarrisComplexTransportLift D C b p.1, _⟩ = f.1 p
  exact cmHarrisLocalSections_transportLift_of_mem D C ρ b hb (O.unop : Set _) f p _

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
private theorem cmHarrisLocalSystemPushforwardMap_of_mem (b : U ⟶ U)
    (hb : ((cmHarrisInverseOppositeLevel D).map b).element ∈ (inverseOpposite U.obj).subgroup)
    (h : (X).map b = 𝟙 _) :
    cmHarrisLocalSystemPushforwardMap D C ρ b ≫ pushforwardEqHom h (S U) = 𝟙 _ := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ (S U).property
  change (η U) ≫ (cmHarrisLocalSystemPushforwardMap D C ρ b).hom ≫
      (TopCat.Presheaf.pushforwardEq h (S U).obj).hom = (η U) ≫ 𝟙 _
  simp only [← Category.assoc, cmHarrisLocalSystemPushforwardMap_fac]
  rw [Category.assoc]
  erw [pushforwardEq_natural h (η U)]
  rw [← Category.assoc,
    cmHarrisLocalPresheafPullback_of_mem D C ρ b hb h]
  simp [TopCat.Presheaf.id_pushforward]

/-- The pullback on the prescribed Harris CM Betti cohomology modules. -/
def cmHarrisBettiPullback (b : V ⟶ U) (i : ℕ) :
    cmHarrisBettiCohomology D C ρ U i ⟶ cmHarrisBettiCohomology D C ρ V i :=
  cohomologyPushforwardMap K ((X).map b) i (cmHarrisLocalSystemPushforwardMap D C ρ b)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
theorem cmHarrisBettiPullback_comp (a : T ⟶ V) (b : V ⟶ U) (i : ℕ) :
    cmHarrisBettiPullback D C ρ b i ≫ cmHarrisBettiPullback D C ρ a i =
      cmHarrisBettiPullback D C ρ (a ≫ b) i := by
  rw [cmHarrisBettiPullback, cmHarrisBettiPullback, cohomologyPushforwardMap_comp,
    cmHarrisLocalSystemPushforwardMap_comp, cohomologyPushforwardMap_congr]
  rfl

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
private theorem cmHarrisBettiPullback_eq_id (b : U ⟶ U)
    (hb : ((cmHarrisInverseOppositeLevel D).map b).element ∈ (inverseOpposite U.obj).subgroup)
    (h : (X).map b = 𝟙 _) (i : ℕ) :
    cmHarrisBettiPullback D C ρ b i = 𝟙 _ := by
  rw [cmHarrisBettiPullback, ← cohomologyPushforwardMap_congr h,
    cmHarrisLocalSystemPushforwardMap_of_mem D C ρ b hb h, cohomologyPushforwardMap_id]
  rfl

/-- The presheaf with the existing Betti cohomology object at each small level. -/
def cmHarrisBettiLevelCohomology (i : ℕ) : (SmallCMLevel D)ᵒᵖ ⥤ ModuleCat.{0} K where
  obj U := cmHarrisBettiCohomology D C ρ U.unop i
  map b := cmHarrisBettiPullback D C ρ b.unop i
  map_id U := cmHarrisBettiPullback_eq_id D C ρ (𝟙 U.unop)
    (by simp) ((X).map_id U.unop) i
  map_comp a b := (cmHarrisBettiPullback_comp D C ρ b.unop a.unop i).symm

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
/-- Elements of a level act trivially on the Betti cohomology at that level. -/
theorem isLevelTrivial_cmHarrisBettiLevelCohomology (i : ℕ) :
    IsLevelTrivial (cmHarrisBettiLevelCohomology D C ρ i) := by
  intro U k hk
  let b := restrictedSelfArrow D.rationalInvolution.LevelSufficientlySmall U k hk
  have hb : ((cmHarrisInverseOppositeLevel D).map b).element ∈ (inverseOpposite U.obj).subgroup := by
    change MulOpposite.op ((MulOpposite.unop k)⁻¹)⁻¹ ∈ U.obj.subgroup
    simpa using hk
  have h : (X).map b = 𝟙 _ := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro p
    exact LevelSpace.translate_self D.rationalInvolution.finiteAdelicDiagonal _
      ((cmHarrisInverseOppositeLevel D).map b).element hb
      ((cmHarrisInverseOppositeLevel D).map b).respects p
  exact cmHarrisBettiPullback_eq_id D C ρ b hb h i

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
