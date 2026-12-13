import Langlands.Geometry.LambdaAdicIntegralCohomologyTowers
import Langlands.Tactic.ExactOpaque

/-!
# Projection formulas for pullback of integral towers
-/

noncomputable section

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleInverseImage EtaleDerivedGlobalPullback
open EtaleFrobeniusCorrespondenceLefschetz

attribute [local instance 30000] cohomologyPullbackReductionDerived

private theorem adjoint_pullback_comp {C D E F : Type*}
    [Category C] [Category D] [Category E] [Category F]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {U : C ⥤ E} {V : D ⥤ E} (θ : R ⋙ U ⟶ V)
    (G : E ⥤ F) {A : C} {B B' : D} (c : L.obj A ⟶ B) (b : B ⟶ B') :
    G.map (U.map (adj.unit.app A ≫ R.map (c ≫ b)) ≫ θ.app B') =
      G.map (U.map (adj.unit.app A ≫ R.map c) ≫ θ.app B) ≫ G.map (V.map b) := by
  have h := θ.naturality b
  simp only [Functor.comp_map] at h
  simp only [Functor.map_comp, Category.assoc, h]

private theorem adjoint_pullback_map_comp {C D E F : Type*}
    [Category C] [Category D] [Category E] [Category F]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {U : C ⥤ E} {V : D ⥤ E} (θ : R ⋙ U ⟶ V)
    (G : E ⥤ F) {A A' : C} {B : D} (a : A ⟶ A') (c : L.obj A' ⟶ B) :
    G.map (U.map (adj.unit.app A ≫ R.map (L.map a ≫ c)) ≫ θ.app B) =
      G.map (U.map a) ≫ G.map (U.map (adj.unit.app A' ≫ R.map c) ≫ θ.app B) := by
  have h : adj.unit.app A ≫ R.map (L.map a) = a ≫ adj.unit.app A' :=
    adj.unit_naturality a
  rw [R.map_comp, ← Category.assoc, h, Category.assoc]
  simp only [Functor.map_comp, Category.assoc]

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K]
  [Algebra 𝒪 K] (P : CoefficientPresentation ℓ 𝒪 K) {Ω : Type u} [Field Ω]

private abbrev IntegralModAt (Z : Scheme.{u}) :=
  Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1}) (integralRing P Z)

local notation "I" Z => IntegralModAt P Z
local notation "Λ₀" => Profinite.integersRingObj ℓ P.stage
local notation "S₀" Z => DerivedCategory.singleFunctor (I Z) 0

set_option maxHeartbeats 600000 in
/-- Integral pullback is natural in the target coefficient complex. -/
theorem integralPushforwardPullback_comp {X Y : SeparatedFiniteType Ω} (g : Y.base ⟶ X.base)
    {C : DerivedCategory.{u + 1} (I X.base.left)}
    {D D' : DerivedCategory.{u + 1} (I Y.base.left)}
    (c : (upperStar Λ₀ g.left).leftDerivedFunctor.obj C ⟶ D) (b : D ⟶ D') (i : ℤ) :
    integralPushforwardPullback P g (c ≫ b) i =
      integralPushforwardPullback P g c i ≫ (integralPushforwardCohomology P Y i).map b := by
  let θ := (rightDerivedLowerStarComp Λ₀ g.left (toPoint X.base).left).hom ≫
    (eqToIso (congrArg (fun h ↦ (lowerStar Λ₀ h).rightDerivedFunctor) (left_comp_toPoint_left g))).hom
  have h := adjoint_pullback_comp (derivedUpperStarLowerStarAdjunction Λ₀ g.left) θ
    (DerivedCategory.homologyFunctor _ i ⋙ pointSectionsIntegral ℓ Ω P.stage) c b
  simp only [θ, NatTrans.comp_app] at h
  delta integralPushforwardPullback integralPushforwardCohomology derivedPushforwardPullbackOver
  exact_opaque [derivedUpperStarLowerStarAdjunction, rightDerivedLowerStarComp, eqToIso] h

set_option maxHeartbeats 600000 in
/-- Integral pullback is natural in the source coefficient complex. -/
theorem integralPushforwardPullback_map_comp {X Y : SeparatedFiniteType Ω} (g : Y.base ⟶ X.base)
    {C C' : DerivedCategory.{u + 1} (I X.base.left)}
    {D : DerivedCategory.{u + 1} (I Y.base.left)}
    (a : C ⟶ C') (c : (upperStar Λ₀ g.left).leftDerivedFunctor.obj C' ⟶ D) (i : ℤ) :
    integralPushforwardPullback P g ((upperStar Λ₀ g.left).leftDerivedFunctor.map a ≫ c) i =
      (integralPushforwardCohomology P X i).map a ≫ integralPushforwardPullback P g c i := by
  let θ := (rightDerivedLowerStarComp Λ₀ g.left (toPoint X.base).left).hom ≫
    (eqToIso (congrArg (fun h ↦ (lowerStar Λ₀ h).rightDerivedFunctor) (left_comp_toPoint_left g))).hom
  have h := adjoint_pullback_map_comp (derivedUpperStarLowerStarAdjunction Λ₀ g.left) θ
    (DerivedCategory.homologyFunctor _ i ⋙ pointSectionsIntegral ℓ Ω P.stage) a c
  simp only [θ, NatTrans.comp_app] at h
  delta integralPushforwardPullback integralPushforwardCohomology derivedPushforwardPullbackOver
  exact_opaque [derivedUpperStarLowerStarAdjunction, rightDerivedLowerStarComp, eqToIso] h

variable {X Y : Scheme.{u}} (g : Y ⟶ X)

/-- The coefficient map on degree-zero integral realizations of one level. -/
def integralLevelPullback {M : ModuleSheaf X 𝒪} {N : ModuleSheaf Y 𝒪}
    (b : (inverseImage g 𝒪).obj M ⟶ N) :
    (upperStar Λ₀ g).leftDerivedFunctor.obj ((S₀ X).obj ((integralLevel P X).obj M)) ⟶
      (S₀ Y).obj ((integralLevel P Y).obj N) :=
  (singleUpperStarIso P g).hom.app ((integralLevel P X).obj M) ≫
    (S₀ Y).map ((integralLevelUpperStarIso P g).hom.app M ≫ (integralLevel P Y).map b)

private theorem projected_single_pullback {A B C D : Type*}
    [Category A] [Category B] [Category C] [Category D]
    {S : A ⥤ C} {T : B ⥤ D} {L : C ⥤ D} {U : A ⥤ B} (θ : S ⋙ L ⟶ U ⋙ T)
    {X₀ X₁ : A} (p : X₀ ⟶ X₁) {Y₀ Y₁ Y₂ Y₃ : B}
    (a : U.obj X₀ ⟶ Y₀) (b : Y₀ ⟶ Y₁) (c : Y₁ ⟶ Y₂) (d : Y₂ ⟶ Y₃)
    {Y₄ : B} (e : U.obj X₁ ⟶ Y₄) (f : Y₄ ⟶ Y₃)
    (h : a ≫ b ≫ c ≫ d = U.map p ≫ e ≫ f) :
    (θ.app X₀ ≫ T.map (a ≫ b)) ≫ T.map c ≫ T.map d =
      L.map (S.map p) ≫ θ.app X₁ ≫ T.map (e ≫ f) := by
  have hn := θ.naturality p
  simp only [Functor.comp_map] at hn
  rw [Category.assoc, ← T.map_comp, ← T.map_comp, Category.assoc a, h, T.map_comp,
    ← Category.assoc, ← hn, Category.assoc]

set_option maxHeartbeats 800000 in
/-- Projecting the pullback of a tower limit gives the pullback of the corresponding level. -/
theorem integralAmbientPullback_comp_projection (S : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪)
    {T : ℕᵒᵖ ⥤ ModuleSheaf Y 𝒪} (b : S ⋙ inverseImage g 𝒪 ⟶ T) (n : ℕᵒᵖ) :
    (integralAmbientPullback P g S ≫
      (S₀ Y).map ((integralLimit P Y).map b)) ≫ (S₀ Y).map (limit.π (T ⋙ integralLevel P Y) n) =
    (upperStar Λ₀ g).leftDerivedFunctor.map ((S₀ X).map (limit.π (S ⋙ integralLevel P X) n)) ≫
      integralLevelPullback P g (b.app n) := by
  let F := S ⋙ integralLevel P X
  let G := S ⋙ inverseImage g 𝒪 ⋙ integralLevel P Y
  let α := Functor.whiskerLeft S (integralLevelUpperStarIso P g).hom
  let β := Functor.whiskerRight b (integralLevel P Y)
  let U := upperStar Λ₀ g
  have h₁ : limit.post F U ≫ limMap α ≫ limMap β ≫ limit.π (T ⋙ integralLevel P Y) n =
      U.map (limit.π F n) ≫ α.app n ≫ β.app n := by
    rw [limMap_π, limMap_π_assoc, limit.post_π_assoc]
  have h := projected_single_pullback (singleUpperStarIso P g).hom (limit.π F n)
    (limit.post F U) (limMap α) (limMap β) (limit.π (T ⋙ integralLevel P Y) n)
    (α.app n) (β.app n) h₁
  simp only [integralAmbientPullback, integralLevelPullback, integralLimit, Functor.comp_map,
    Functor.whiskeringRight_obj_map, lim_map, Category.assoc] at h ⊢
  exact h

section Systems

variable [IsLocalRing 𝒪] [IsSepClosed Ω]

local notation "IH[" Z "," i "]" => DerivedCategory.singleFunctor _ 0 ⋙
  integralPushforwardCohomology P Z i
set_option quotPrecheck false in
local notation "ID[" Z "," M "]" => (M).obj ⋙ integralLevel P (Z).base.left
set_option quotPrecheck false in
local notation "EH[" Z "," i "]" => cohomology (Z).base.left 𝒪 i

private theorem limit_projected_eq {J C : Type*} [Category J] [Category C] {F : J ⥤ C}
    [HasLimit F] {A B : C} (p : B ⟶ limit F) [Mono p] (f f' : A ⟶ B)
    (h : ∀ n : J, f ≫ p ≫ limit.π F n = f' ≫ p ≫ limit.π F n) : f = f' :=
  (cancel_mono p).1 (limit.hom_ext fun n ↦ by simpa only [Category.assoc] using h n)

private theorem projected_square {C : Type*} [Category C] {A A' B B' E E' F F' : C}
    {x : A ⟶ A'} {y : B ⟶ B'} {f : A ⟶ B} {f' : A' ⟶ B'}
    {p : A' ⟶ E'} {q : B' ⟶ F'} {r : A ⟶ E} {s : B ⟶ F}
    {z : E ⟶ E'} {w : F ⟶ F'} {g : E ⟶ F} {g' : E' ⟶ F'}
    (hx : x ≫ p = r ≫ z) (hy : y ≫ q = s ≫ w)
    (hf : f ≫ s = r ≫ g) (hf' : f' ≫ q = p ≫ g') (hg : g ≫ w = z ≫ g') :
    f ≫ y ≫ q = x ≫ f' ≫ q := by
  rw [hy, ← Category.assoc f, hf, Category.assoc, hg, hf', ← Category.assoc x, hx,
    Category.assoc]

set_option maxHeartbeats 1000000 in
/-- The pullback square on limits follows from the pullback squares of the level
comparisons, by composing with every target projection. -/
theorem integralTowerCohomologyIso_pullback_of_levels
    {X Y : SeparatedFiniteType Ω}
    [CompactSpace X.base.left] [QuasiSeparatedSpace X.base.left]
    [CompactSpace Y.base.left] [QuasiSeparatedSpace Y.base.left]
    (g : Y.base ⟶ X.base) (i : ℕ) (hU : LevelUnitsIso P Ω)
    (hπX : ∀ M : LisseSystems 𝒪 X.base.left, IsIso (limit.post ID[X, M] IH[X, i]))
    (hπY : ∀ M : LisseSystems 𝒪 Y.base.left, IsIso (limit.post ID[Y, M] IH[Y, i]))
    (S : LisseSystems 𝒪 X.base.left) (T : LisseSystems 𝒪 Y.base.left)
    (b : S.obj ⋙ inverseImage g.left 𝒪 ⟶ T.obj)
    (hLevel : ∀ n : ℕᵒᵖ,
      (stageLift P).map ((cohomologyPullback g.left 𝒪 i).app (S.obj.obj n) ≫ (EH[Y, i]).map (b.app n)) ≫
          (integralLevelCohomologyMap P Y i).app (T.obj.obj n) =
        (integralLevelCohomologyMap P X i).app (S.obj.obj n) ≫
          integralPushforwardPullback P g (integralLevelPullback P g.left (b.app n)) i) :
    (stageLift P).map (limMap (Functor.whiskerLeft S.obj (cohomologyPullback g.left 𝒪 i) ≫
          Functor.whiskerRight b (EH[Y, i]))) ≫ (integralTowerCohomologyIso P Y i hU hπY).hom.app T =
      (integralTowerCohomologyIso P X i hU hπX).hom.app S ≫
        integralPushforwardPullback P g
          (integralAmbientPullback P g.left S.obj ≫
            (S₀ Y.base.left).map ((integralLimit P Y.base.left).map b)) i := by
  let α := Functor.whiskerLeft S.obj (cohomologyPullback g.left 𝒪 i) ≫
    Functor.whiskerRight b (EH[Y, i])
  let p := (integralTowerProjectionMap P Y i).app T
  have : IsIso p := hπY T
  apply limit_projected_eq p
  intro n
  have hp := integralTowerProjectionMap_app_π P Y i T n
  have hX := integralTowerCohomologyIso_hom_app_π P X i hU hπX S n
  have hY := integralTowerCohomologyIso_hom_app_π P Y i hU hπY T n
  have hα := congrArg (stageLift P).map (limMap_π α n)
  have hD := integralAmbientPullback_comp_projection P g.left S.obj b n
  let c := integralAmbientPullback P g.left S.obj ≫
    (S₀ Y.base.left).map ((integralLimit P Y.base.left).map b)
  have hpb : integralPushforwardPullback P g c i ≫ IH[Y, i].map (limit.π ID[Y, T] n) =
      IH[X, i].map (limit.π ID[X, S] n) ≫
        integralPushforwardPullback P g (integralLevelPullback P g.left (b.app n)) i :=
    (integralPushforwardPullback_comp P g c ((S₀ Y.base.left).map (limit.π ID[Y, T] n)) i).symm.trans
      ((congrArg (fun m ↦ integralPushforwardPullback P g m i) hD).trans
        (integralPushforwardPullback_map_comp P g
          ((S₀ X.base.left).map (limit.π ID[X, S] n))
          (integralLevelPullback P g.left (b.app n)) i))
  simp only [Category.assoc]
  change (stageLift P).map (limMap α) ≫ _ ≫ (integralTowerProjectionMap P Y i).app T ≫
    limit.π (ID[Y, T] ⋙ IH[Y, i]) n =
    _ ≫ integralPushforwardPullback P g c i ≫ (integralTowerProjectionMap P Y i).app T ≫
      limit.π (ID[Y, T] ⋙ IH[Y, i]) n
  have hβ : α.app n = (cohomologyPullback g.left 𝒪 i).app (S.obj.obj n) ≫
      (EH[Y, i]).map (b.app n) := rfl
  have hEt : (stageLift P).map (limMap α) ≫ (stageLift P).map (limit.π (T.obj ⋙ EH[Y, i]) n) =
      (stageLift P).map (limit.π (S.obj ⋙ EH[X, i]) n) ≫
        (stageLift P).map ((cohomologyPullback g.left 𝒪 i).app (S.obj.obj n) ≫
          (EH[Y, i]).map (b.app n)) := by
    rw [← Functor.map_comp, hα, hβ, Functor.map_comp]
  rw [hp]
  exact projected_square hX hY hEt hpb (hLevel n)

end Systems

end Langlands.Geometry.LambdaAdicRealization
