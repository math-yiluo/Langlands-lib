import Langlands.Correspondence.Laumon.LocalFourierStrictKernelNaturality
import Langlands.Correspondence.Laumon.LocalFourierConcentrationPhases

/-!
# Naturality of the chart comparison at the closed pair

`localFourierChartComparison_naturality`: for every phase `φ`, the comparison
`localFourierChartComparison` of the pulled-back global vanishing cycles with the shifted local
vanishing cycles is natural at the closed pair: after pullback along `localFourierStrictPoint`,
it intertwines the map `Φ(g)` of a functorial system of global vanishing cycles with the map
`Φ(y)` of the local system, for every morphism `g : K ⟶ K'` of inputs and every morphism `y` of
source complexes compatible with `g` through `d` and `d'`.

The module erases the instance `ModuleObjectRingedComparison.coefficientMonoid`, so that the ring
objects `condensedRingObj Λ X` carry the monoid structure used in the Library's definitions. The
local tactic `exact_unchecked`, copied from `FourierStrictExchangeCoherence`, leaves one
conversion to the kernel.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [-instance] AlgebraicGeometry.ProEtale.ModuleObjectRingedComparison.coefficientMonoid


universe v₁ v₂ u₁ u₂ in
/-- The component `α.app X`, as a definition that is not a structure projection. The kernel
compares two applications of a definition argument by argument, while it unfolds a projection
such as `NatTrans.app` and reduces the projected structure before comparing its arguments; for the
terms below, whose implicit arguments agree only up to unfolding of instances, the latter is too
expensive. -/
private def appR {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D}
    (α : F ⟶ G) (X : C) : F.obj X ⟶ G.obj X :=
  α.app X

universe v u₁ in
/-- The composite `f ≫ g`, as a definition that is not a structure projection (see `appR`). -/
private def compR {C : Type u₁} [CategoryStruct.{v} C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : X ⟶ Z :=
  f ≫ g

universe v₁ v₂ u₁ u₂ in
/-- The image `F.map f`, as a definition that is not a structure projection (see `appR`). -/
private def mapR {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D)
    {X Y : C} (f : X ⟶ Y) : F.obj X ⟶ F.obj Y :=
  F.map f

universe v₁ v₂ u₁ u₂ in
/-- The value `F.obj X`, as a definition that is not a structure projection (see `appR`). -/
private def objR {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D)
    (X : C) : D :=
  F.obj X

universe v u₁ in
/-- The type of arrows `X ⟶ Y`, as a definition that is not a structure projection. -/
private def homR {C : Type u₁} [Quiver.{v} C] (X Y : C) : Type v := X ⟶ Y

universe v u₁ in
private def isoHomR {C : Type u₁} [Category.{v} C] {X Y : C} (i : X ≅ Y) : X ⟶ Y :=
  i.hom

universe v u₁ in
private def isoInvR {C : Type u₁} [Category.{v} C] {X Y : C} (i : X ≅ Y) : Y ⟶ X :=
  i.inv

open Lean Meta in
/-- Express the category operations in `e` with regular definitions so that the kernel can
compare their arguments before reducing the constructions behind the operations. -/
private def regularize (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun x => do
    if x.isAppOfArity ``NatTrans.app 8 then
      return .done (mkAppN (mkConst ``appR x.getAppFn.constLevels!) x.getAppArgs)
    if x.isAppOfArity ``Quiver.Hom 4 then
      return .done (mkAppN (mkConst ``homR x.getAppFn.constLevels!) x.getAppArgs)
    if x.isAppOfArity ``Functor.obj 6 then
      return .done (mkAppN (mkConst ``objR x.getAppFn.constLevels!) x.getAppArgs)
    if x.isAppOfArity ``Functor.map 8 then
      return .done (mkAppN (mkConst ``mapR x.getAppFn.constLevels!) x.getAppArgs)
    if x.isAppOfArity ``Iso.hom 5 then
      return .done (mkAppN (mkConst ``isoHomR x.getAppFn.constLevels!) x.getAppArgs)
    if x.isAppOfArity ``Iso.inv 5 then
      return .done (mkAppN (mkConst ``isoInvR x.getAppFn.constLevels!) x.getAppArgs)
    if x.isAppOfArity ``CategoryStruct.comp 7 then
      return .done (mkAppN (mkConst ``compR x.getAppFn.constLevels!) x.getAppArgs)
    return .done x)

open Lean Meta Elab _root_.Lean.Elab.Tactic in
/-- Close the goal with the term `e`, elaborated without the goal as expected type; the kernel
checks it against the goal. -/
local elab "exact_unchecked " e:term : tactic => withMainContext do
  let g ← getMainGoal
  let gt ← instantiateMVars (← g.getType)
  let v ← Term.elabTerm e none
  Term.synthesizeSyntheticMVarsNoPostponing
  let v ← instantiateMVars v
  if v.hasMVar then throwError "exact_unchecked: the term has unassigned metavariables"
  let t ← instantiateMVars (← inferType v)
  let t' ← regularize t
  let gt' ← regularize gt
  g.assign (← mkExpectedTypeHint (← mkExpectedTypeHint (← mkExpectedTypeHint v t') gt') gt)
  replaceMainGoal []

namespace Langlands.Henniart.Laumon

/-- The image of a commutative square under a functor commutes. -/
theorem map_comp_eq_of_comp_eq {C E : Type*} [Category C] [Category E] (F : C ⥤ E)
    {X Y Y' Z : C} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Y'} {e : Y' ⟶ Z} (h : a ≫ b = c ≫ e) :
    F.map a ≫ F.map b = F.map c ≫ F.map e :=
  (F.map_comp a b).symm.trans ((congrArg F.map h).trans (F.map_comp c e))

/-- The naturality square of a natural transformation between composite functors, with the
objects written as iterated images. -/
theorem natTrans_naturality_comp {A B B' E : Type*} [Category A] [Category B] [Category B']
    [Category E] (F₁ : A ⥤ B) (F₂ : B ⥤ E) (G₁ : A ⥤ B') (G₂ : B' ⥤ E)
    (α : F₁ ⋙ F₂ ⟶ G₁ ⋙ G₂) {X Y : A} (f : X ⟶ Y) :
    @CategoryStruct.comp E _ (F₂.obj (F₁.obj X)) (F₂.obj (F₁.obj Y)) (G₂.obj (G₁.obj Y))
        (F₂.map (F₁.map f)) (α.app Y) =
      @CategoryStruct.comp E _ (F₂.obj (F₁.obj X)) (G₂.obj (G₁.obj X)) (G₂.obj (G₁.obj Y))
        (α.app X) (G₂.map (G₁.map f)) :=
  α.naturality f

section AbstractTriangle

variable {C D : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Let `G` be a triangulated functor and `T₀` a distinguished triangle whose first vertex `G`
kills. Two composites of four morphisms of triangles out of `T₀`, whose second components are
given and agree through three commutative squares, have third components with the same image
under `G`. -/
theorem map_triangleHom₃_comp_eq_of_isZero (G : C ⥤ D) [G.CommShift ℤ] [G.IsTriangulated]
    {T₀ T₀' T₁ T₁' T₂ T₂' T₃ T₄ : Triangle C}
    (hT₀ : T₀ ∈ distTriang C) (hz : IsZero (G.obj T₀.obj₁))
    (A : T₀ ⟶ T₀') (t₂ : T₀' ⟶ T₁') (β₂ : T₁' ⟶ T₂') (τ₂ : T₂' ⟶ T₄)
    (t₁ : T₀ ⟶ T₁) (β₁ : T₁ ⟶ T₂) (τ₁ : T₂ ⟶ T₃) (Γ : T₃ ⟶ T₄)
    {a₃ : T₀.obj₃ ⟶ T₀'.obj₃} {b₁ : T₁.obj₃ ⟶ T₂.obj₃} {b₂ : T₁'.obj₃ ⟶ T₂'.obj₃}
    {c₁ : T₂.obj₃ ⟶ T₃.obj₃} {c₂ : T₂'.obj₃ ⟶ T₄.obj₃} {g₃ : T₃.obj₃ ⟶ T₄.obj₃}
    (hA : A.hom₃ = a₃) (hβ₁ : β₁.hom₃ = b₁) (hβ₂ : β₂.hom₃ = b₂) (hτ₁ : τ₁.hom₃ = c₁)
    (hτ₂ : τ₂.hom₃ = c₂) (hΓ : Γ.hom₃ = g₃)
    {a₂ : T₀.obj₂ ⟶ T₀'.obj₂} {s₁ : T₀.obj₂ ⟶ T₁.obj₂} {s₂ : T₀'.obj₂ ⟶ T₁'.obj₂}
    {e₁ : T₁.obj₂ ⟶ T₂.obj₂} {e₂ : T₁'.obj₂ ⟶ T₂'.obj₂} {f₁ : T₂.obj₂ ⟶ T₃.obj₂}
    {f₂ : T₂'.obj₂ ⟶ T₄.obj₂} {γ₂ : T₃.obj₂ ⟶ T₄.obj₂}
    (hA₂ : A.hom₂ = a₂) (ht₁ : t₁.hom₂ = s₁) (ht₂ : t₂.hom₂ = s₂) (hβ₁₂ : β₁.hom₂ = e₁)
    (hβ₂₂ : β₂.hom₂ = e₂) (hτ₁₂ : τ₁.hom₂ = f₁) (hτ₂₂ : τ₂.hom₂ = f₂) (hΓ₂ : Γ.hom₂ = γ₂)
    {m₁ : T₁.obj₂ ⟶ T₁'.obj₂} {m₂ : T₂.obj₂ ⟶ T₂'.obj₂}
    (sq₁ : a₂ ≫ s₂ = s₁ ≫ m₁) (sq₂ : m₁ ≫ e₂ = e₁ ≫ m₂) (sq₃ : m₂ ≫ f₂ = f₁ ≫ γ₂) :
    G.map (a₃ ≫ t₂.hom₃ ≫ b₂ ≫ c₂) = G.map ((t₁.hom₃ ≫ b₁ ≫ c₁) ≫ g₃) := by
  subst hA hβ₁ hβ₂ hτ₁ hτ₂ hΓ hA₂ ht₁ ht₂ hβ₁₂ hβ₂₂ hτ₁₂ hτ₂₂ hΓ₂
  have hi : IsIso (G.map T₀.mor₂) :=
    (Triangle.isZero₁_iff_isIso₂ _ (G.map_distinguished _ hT₀)).1 hz
  have h₂ : (A ≫ t₂ ≫ β₂ ≫ τ₂).hom₂ = (t₁ ≫ β₁ ≫ τ₁ ≫ Γ).hom₂ := by
    simp only [Pretriangulated.comp_hom₂]
    rw [reassoc_of% sq₁, reassoc_of% sq₂, sq₃]
  have h := map_triangleHom₃_eq_of_isIso G _ _ h₂ hi
  simpa only [Pretriangulated.comp_hom₃, Category.assoc] using h

/-- The form of `map_triangleHom₃_comp_eq_of_isZero` used for the chart comparison: the source
triangles are images under a triangulated functor `F`, the last morphism is the shift by `n` of a
morphism of triangles `γ`, and the components of `σ` and `γ` are given. -/
theorem map_mapTriangle_hom₃_comp_eq_of_isZero {C' : Type*} [Category C'] [Preadditive C']
    [HasZeroObject C'] [HasShift C' ℤ] [∀ n : ℤ, (shiftFunctor C' n).Additive] [Pretriangulated C']
    (F : C' ⥤ C) [F.CommShift ℤ] [F.IsTriangulated] (G : C ⥤ D) [G.CommShift ℤ]
    [G.IsTriangulated] (n : ℤ) {U₀ U₀' : Triangle C'} {T₁ T₁' T₂ T₂' T₃ T₃' : Triangle C}
    (hU₀ : U₀ ∈ distTriang C') (hz : IsZero (G.obj (F.obj U₀.obj₁)))
    (σ : U₀ ⟶ U₀') (t₂ : F.mapTriangle.obj U₀' ⟶ T₁') (β₂ : T₁' ⟶ T₂')
    (τ₂ : T₂' ⟶ (Triangle.shiftFunctor C n).obj T₃')
    (t₁ : F.mapTriangle.obj U₀ ⟶ T₁) (β₁ : T₁ ⟶ T₂)
    (τ₁ : T₂ ⟶ (Triangle.shiftFunctor C n).obj T₃) (γ : T₃ ⟶ T₃')
    {a₃ : U₀.obj₃ ⟶ U₀'.obj₃} {b₁ : T₁.obj₃ ⟶ T₂.obj₃} {b₂ : T₁'.obj₃ ⟶ T₂'.obj₃}
    {c₁ : T₂.obj₃ ⟶ (shiftFunctor C n).obj T₃.obj₃}
    {c₂ : T₂'.obj₃ ⟶ (shiftFunctor C n).obj T₃'.obj₃} {g₃ : T₃.obj₃ ⟶ T₃'.obj₃}
    (hσ : σ.hom₃ = a₃) (hβ₁ : β₁.hom₃ = b₁) (hβ₂ : β₂.hom₃ = b₂) (hτ₁ : τ₁.hom₃ = c₁)
    (hτ₂ : τ₂.hom₃ = c₂) (hγ : γ.hom₃ = g₃)
    {a₂ : U₀.obj₂ ⟶ U₀'.obj₂} {s₁ : (F.mapTriangle.obj U₀).obj₂ ⟶ T₁.obj₂}
    {s₂ : (F.mapTriangle.obj U₀').obj₂ ⟶ T₁'.obj₂}
    {e₁ : T₁.obj₂ ⟶ T₂.obj₂} {e₂ : T₁'.obj₂ ⟶ T₂'.obj₂}
    {f₁ : T₂.obj₂ ⟶ (shiftFunctor C n).obj T₃.obj₂}
    {f₂ : T₂'.obj₂ ⟶ (shiftFunctor C n).obj T₃'.obj₂} {g₂ : T₃.obj₂ ⟶ T₃'.obj₂}
    (hσ₂ : σ.hom₂ = a₂) (ht₁ : t₁.hom₂ = s₁) (ht₂ : t₂.hom₂ = s₂) (hβ₁₂ : β₁.hom₂ = e₁)
    (hβ₂₂ : β₂.hom₂ = e₂) (hτ₁₂ : τ₁.hom₂ = f₁) (hτ₂₂ : τ₂.hom₂ = f₂) (hγ₂ : γ.hom₂ = g₂)
    {m₁ : T₁.obj₂ ⟶ T₁'.obj₂} {m₂ : T₂.obj₂ ⟶ T₂'.obj₂}
    (sq₁ : F.map a₂ ≫ s₂ = s₁ ≫ m₁) (sq₂ : m₁ ≫ e₂ = e₁ ≫ m₂)
    (sq₃ : m₂ ≫ f₂ = f₁ ≫ (shiftFunctor C n).map g₂) :
    G.map (F.map a₃ ≫ t₂.hom₃ ≫ b₂ ≫ c₂) =
      G.map ((t₁.hom₃ ≫ b₁ ≫ c₁) ≫ (shiftFunctor C n).map g₃) := by
  subst hσ hγ hσ₂ hγ₂
  exact map_triangleHom₃_comp_eq_of_isZero G (F.map_distinguished _ hU₀) hz (F.mapTriangle.map σ)
    t₂ β₂ τ₂ t₁ β₁ τ₁ ((Triangle.shiftFunctor C n).map γ) rfl hβ₁ hβ₂ hτ₁ hτ₂ rfl rfl ht₁ ht₂
    hβ₁₂ hβ₂₂ hτ₁₂ hτ₂₂ rfl sq₁ sq₂ sq₃

end AbstractTriangle

section Naturality

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ)) (φ : LocalFourierPhase)

set_option quotPrecheck false

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "𝐬𝐩" => L((strictChartSpecialMap (endStrictRingHom k)
  (localFourierGlobalChartMap k φ) (localFourierGlobalChartMap_comp k φ))^*⟦Λ⟧)
local notation "𝐬𝐦" => L((strictChartMap (endStrictRingHom k)
  (localFourierGlobalChartMap k φ) (localFourierGlobalChartMap_comp k φ))^*⟦Λ⟧)
local notation "𝐩𝐠" => L((strictChartProjection (endStrictRingHom k)
  (LocalFourierPhase.globalChart k φ))^*⟦Λ⟧)
local notation "𝐩𝐥" => L((strictChartProjection (endStrictRingHom k) (localFourierChart k))^*⟦Λ⟧)
local notation "𝐱" => L((localFourierStrictPoint k)^*⟦Λ⟧)
local notation "𝐆𝐊" => localFourierGlobalKernelFunctor ℓ ψ φ
local notation "𝐓𝐊" => localFourierTraitKernel ℓ ψ φ
local notation "𝐒𝐑" => localFourierSourceRestriction ℓ φ
local notation "Ψg" => (traitNearbyModel (endStrictRingHom k)
  (LocalFourierPhase.globalChart k φ)).nearbyCycles Λ
local notation "Ψl" => (traitNearbyModel (endStrictRingHom k) (localFourierChart k)).nearbyCycles Λ
local notation "𝐏𝐄" => (traitNearbyModelMap (endStrictRingHom k) (localFourierGlobalChartMap k φ)
  (localFourierGlobalChartMap_comp k φ)).pullbackExchange Λ
local notation "DΛT₀" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology (endTrait k .zero)) Ab)
  (condensedRingObj Λ (endTrait k .zero)))

set_option maxHeartbeats 30000 in
/-- The second component of a weakly étale exchange is the pullback exchange of nearby cycles of
the morphism of strict chart models. -/
theorem isLocalFourierChartExchange_hom₂ (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (t : LocalFourierChartExchange ℓ ψ φ K) (ht : IsLocalFourierChartExchange ℓ ψ φ K t) :
    t.hom₂ = (𝐏𝐄).app (localFourierGlobalStrictKernel ℓ ψ φ K) := by
  exact_unchecked ht.2.1

set_option maxHeartbeats 50000 in
/-- The global vanishing-cycles triangle of the shifted kernel is distinguished. -/
theorem localFourierGlobalVanishingTriangle_distinguished (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    chartVanishingTriangle Λ (LocalFourierPhase.globalChart k φ)
      (localFourierGlobalStrictKernel ℓ ψ φ K) ∈ distTriang _ :=
  chosenCoconeTriangle_distinguished _

set_option maxHeartbeats 50000 in
/-- The special fibre of the global kernel, pulled back to the strict local special fibre, has
zero stalk at the closed pair. -/
theorem isZero_localFourierStrictPoint_globalSpecial (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    IsZero ((𝐱).obj ((𝐬𝐩).obj (chartVanishingTriangle Λ (LocalFourierPhase.globalChart k φ)
      (localFourierGlobalStrictKernel ℓ ψ φ K)).obj₁)) :=
  (isZero_localFourierGlobalKernel_specialStalk ℓ ψ φ K).of_iso
    ((leftDerivedUpperStarCompOfEq Λ (localFourierStrictPoint_comp k φ)).app _).symm

set_option maxHeartbeats 50000 in
/-- The local nearby cycles of the naturality square of the strict kernel identification. -/
theorem nearbyCycles_localFourierStrictKernelIso_naturality
    (bc : LocalFourierKernelIdentification ℓ ψ φ)
    {K K' : Dᵇc((fourierLine k).left)⟦Λ⟧} (g : K ⟶ K') {Y Y' : DΛT₀} (y : Y ⟶ Y')
    (d : ((𝐒𝐑).obj K) ⟦(-1 : ℤ)⟧ ⟶ Y) (d' : ((𝐒𝐑).obj K') ⟦(-1 : ℤ)⟧ ⟶ Y')
    (hd : ((𝐒𝐑).map g) ⟦(-1 : ℤ)⟧' ≫ d' = d ≫ y) :
    (Ψl).map ((𝐬𝐦).map ((𝐩𝐠).map ((𝐆𝐊).map g))) ≫
        (Ψl).map (localFourierStrictKernelIso ℓ ψ φ bc K' d') =
      (Ψl).map (localFourierStrictKernelIso ℓ ψ φ bc K d) ≫
        (Ψl).map (((𝐩𝐥).map ((𝐓𝐊).map y)) ⟦(2 : ℤ)⟧') :=
  map_comp_eq_of_comp_eq (Ψl) (localFourierStrictKernelIso_naturality ℓ ψ φ bc g y d d' hd)

set_option maxHeartbeats 400000 in
/-- The naturality of the chart comparison, for given morphisms of vanishing-cycles triangles:
`σ` lifting `Φ(g)` on the global chart, `β` and `β'` lifting the strict kernel identifications,
`γ` lifting `y` on the local chart, and `τ`, `τ'` the shift comparisons with third components
`θ`, `θ'`. -/
theorem localFourierChartComparison_naturality_of_triangles
    (S₀ : VanishingCyclesMaps (endStrictRingHom k) (LocalFourierPhase.globalChart k φ))
    (T : LocalFourierSystem k) (bc : LocalFourierKernelIdentification ℓ ψ φ)
    {K K' : Dᵇc((fourierLine k).left)⟦Λ⟧} (g : K ⟶ K') {Y Y' : DΛT₀} (y : Y ⟶ Y')
    (d : ((𝐒𝐑).obj K) ⟦(-1 : ℤ)⟧ ⟶ Y) (d' : ((𝐒𝐑).obj K') ⟦(-1 : ℤ)⟧ ⟶ Y')
    (hd : ((𝐒𝐑).map g) ⟦(-1 : ℤ)⟧' ≫ d' = d ≫ y)
    (t : LocalFourierChartExchange ℓ ψ φ K) (t' : LocalFourierChartExchange ℓ ψ φ K')
    (ht : IsLocalFourierChartExchange ℓ ψ φ K t) (ht' : IsLocalFourierChartExchange ℓ ψ φ K' t')
    (θ : chartVanishingCycles Λ (localFourierChart k)
        ((strictChartPullback Λ (endStrictRingHom k) (localFourierChart k) ((𝐓𝐊).obj Y))
          ⟦(2 : ℤ)⟧) ⟶
      (vanishingCycles Λ (ι := endStrictRingHom k) (localFourierChart k) ((𝐓𝐊).obj Y)) ⟦(2 : ℤ)⟧)
    (θ' : chartVanishingCycles Λ (localFourierChart k)
        ((strictChartPullback Λ (endStrictRingHom k) (localFourierChart k) ((𝐓𝐊).obj Y'))
          ⟦(2 : ℤ)⟧) ⟶
      (vanishingCycles Λ (ι := endStrictRingHom k) (localFourierChart k) ((𝐓𝐊).obj Y')) ⟦(2 : ℤ)⟧)
    (σ : chartVanishingTriangle Λ (LocalFourierPhase.globalChart k φ)
        (localFourierGlobalStrictKernel ℓ ψ φ K) ⟶
      chartVanishingTriangle Λ (LocalFourierPhase.globalChart k φ)
        (localFourierGlobalStrictKernel ℓ ψ φ K'))
    (hσ₂ : σ.hom₂ = (Ψg).map ((𝐩𝐠).map ((𝐆𝐊).map g)))
    (hσ₃ : σ.hom₃ = S₀.map Λ ((𝐩𝐠).map ((𝐆𝐊).map g)))
    (β : chartVanishingTriangle Λ (localFourierChart k)
        ((𝐬𝐦).obj (localFourierGlobalStrictKernel ℓ ψ φ K)) ⟶
      chartVanishingTriangle Λ (localFourierChart k)
        ((strictChartPullback Λ (endStrictRingHom k) (localFourierChart k) ((𝐓𝐊).obj Y))
          ⟦(2 : ℤ)⟧))
    (hβ₂ : β.hom₂ = (Ψl).map (localFourierStrictKernelIso ℓ ψ φ bc K d))
    (hβ₃ : β.hom₃ = T.1.map Λ (localFourierStrictKernelIso ℓ ψ φ bc K d))
    (β' : chartVanishingTriangle Λ (localFourierChart k)
        ((𝐬𝐦).obj (localFourierGlobalStrictKernel ℓ ψ φ K')) ⟶
      chartVanishingTriangle Λ (localFourierChart k)
        ((strictChartPullback Λ (endStrictRingHom k) (localFourierChart k) ((𝐓𝐊).obj Y'))
          ⟦(2 : ℤ)⟧))
    (hβ'₂ : β'.hom₂ = (Ψl).map (localFourierStrictKernelIso ℓ ψ φ bc K' d'))
    (hβ'₃ : β'.hom₃ = T.1.map Λ (localFourierStrictKernelIso ℓ ψ φ bc K' d'))
    (γ : chartVanishingTriangle Λ (localFourierChart k)
        (strictChartPullback Λ (endStrictRingHom k) (localFourierChart k) ((𝐓𝐊).obj Y)) ⟶
      chartVanishingTriangle Λ (localFourierChart k)
        (strictChartPullback Λ (endStrictRingHom k) (localFourierChart k) ((𝐓𝐊).obj Y')))
    (hγ₂ : γ.hom₂ = (Ψl).map ((𝐩𝐥).map ((𝐓𝐊).map y)))
    (hγ₃ : γ.hom₃ = T.1.map Λ ((𝐩𝐥).map ((𝐓𝐊).map y)))
    (τ : chartVanishingTriangle Λ (localFourierChart k)
        ((strictChartPullback Λ (endStrictRingHom k) (localFourierChart k) ((𝐓𝐊).obj Y))
          ⟦(2 : ℤ)⟧) ⟶
      (Triangle.shiftFunctor _ (2 : ℤ)).obj (chartVanishingTriangle Λ (localFourierChart k)
        (strictChartPullback Λ (endStrictRingHom k) (localFourierChart k) ((𝐓𝐊).obj Y))))
    (hτ₂ : τ.hom₂ = (chartNearbyShiftIso Λ (localFourierChart k)
      (strictChartPullback Λ (endStrictRingHom k) (localFourierChart k) ((𝐓𝐊).obj Y)) 2).hom)
    (hτ₃ : τ.hom₃ = θ)
    (τ' : chartVanishingTriangle Λ (localFourierChart k)
        ((strictChartPullback Λ (endStrictRingHom k) (localFourierChart k) ((𝐓𝐊).obj Y'))
          ⟦(2 : ℤ)⟧) ⟶
      (Triangle.shiftFunctor _ (2 : ℤ)).obj (chartVanishingTriangle Λ (localFourierChart k)
        (strictChartPullback Λ (endStrictRingHom k) (localFourierChart k) ((𝐓𝐊).obj Y'))))
    (hτ'₂ : τ'.hom₂ = (chartNearbyShiftIso Λ (localFourierChart k)
      (strictChartPullback Λ (endStrictRingHom k) (localFourierChart k) ((𝐓𝐊).obj Y')) 2).hom)
    (hτ'₃ : τ'.hom₃ = θ') :
    (𝐱).map ((𝐬𝐩).map (S₀.map Λ ((𝐩𝐠).map ((𝐆𝐊).map g))) ≫ t'.hom₃ ≫
        T.1.map Λ (localFourierStrictKernelIso ℓ ψ φ bc K' d') ≫ θ') =
      (𝐱).map ((t.hom₃ ≫ T.1.map Λ (localFourierStrictKernelIso ℓ ψ φ bc K d) ≫ θ) ≫
        (T.1.map Λ ((𝐩𝐥).map ((𝐓𝐊).map y))) ⟦(2 : ℤ)⟧') :=
  map_mapTriangle_hom₃_comp_eq_of_isZero 𝐬𝐩 𝐱 (2 : ℤ)
    (localFourierGlobalVanishingTriangle_distinguished ℓ ψ φ K)
    (isZero_localFourierStrictPoint_globalSpecial ℓ ψ φ K)
    σ t' β' τ' t β τ γ hσ₃ hβ₃ hβ'₃ hτ₃ hτ'₃ hγ₃ hσ₂ (isLocalFourierChartExchange_hom₂ ℓ ψ φ K t ht)
    (isLocalFourierChartExchange_hom₂ ℓ ψ φ K' t' ht') hβ₂ hβ'₂ hτ₂ hτ'₂ hγ₂
    (natTrans_naturality_comp Ψg 𝐬𝐩 𝐬𝐦 Ψl 𝐏𝐄 (X := localFourierGlobalStrictKernel ℓ ψ φ K)
      (Y := localFourierGlobalStrictKernel ℓ ψ φ K') ((𝐩𝐠).map ((𝐆𝐊).map g)))
    (nearbyCycles_localFourierStrictKernelIso_naturality ℓ ψ φ bc g y d d' hd)
    (chartNearbyShiftIso_naturality Λ (localFourierChart k) ((𝐩𝐥).map ((𝐓𝐊).map y)) 2)

set_option maxHeartbeats 400000 in
/-- **Naturality of the chart comparison at the closed pair.** Let `S₀` be a functorial system of
maps on the global vanishing cycles of the chart of `φ`, `T` a local system, `bc` a kernel
identification, `g : K ⟶ K'` a morphism of inputs and `y : Y ⟶ Y'` a morphism of source complexes
with `g|_T[-1] ≫ d' = d ≫ y`. For weakly étale exchanges `t`, `t'` and shift comparisons `θ`,
`θ'`, the pullback along the closed pair of the global map `Φ(g)` followed by the chart
comparison for `(K', d')` is the pullback of the chart comparison for `(K, d)` followed by the
shifted local map `Φ(y)`. -/
theorem localFourierChartComparison_naturality
    (S₀ : VanishingCyclesMaps (endStrictRingHom k) (LocalFourierPhase.globalChart k φ))
    (hS₀ : S₀.IsFunctorial) (T : LocalFourierSystem k)
    (bc : LocalFourierKernelIdentification ℓ ψ φ)
    {K K' : Dᵇc((fourierLine k).left)⟦Λ⟧} (g : K ⟶ K') {Y Y' : DΛT₀} (y : Y ⟶ Y')
    (d : ((𝐒𝐑).obj K) ⟦(-1 : ℤ)⟧ ⟶ Y) (d' : ((𝐒𝐑).obj K') ⟦(-1 : ℤ)⟧ ⟶ Y')
    (hd : ((𝐒𝐑).map g) ⟦(-1 : ℤ)⟧' ≫ d' = d ≫ y)
    (t : LocalFourierChartExchange ℓ ψ φ K) (t' : LocalFourierChartExchange ℓ ψ φ K')
    (ht : IsLocalFourierChartExchange ℓ ψ φ K t) (ht' : IsLocalFourierChartExchange ℓ ψ φ K' t')
    (θ θ')
    (hθ : IsChartVanishingShift Λ (localFourierChart k)
      (strictChartPullback Λ (endStrictRingHom k) (localFourierChart k) ((𝐓𝐊).obj Y)) 2 θ)
    (hθ' : IsChartVanishingShift Λ (localFourierChart k)
      (strictChartPullback Λ (endStrictRingHom k) (localFourierChart k) ((𝐓𝐊).obj Y')) 2 θ') :
    (𝐱).map ((𝐬𝐩).map (S₀.map Λ ((𝐩𝐠).map ((𝐆𝐊).map g))) ≫
        localFourierChartComparison ℓ ψ φ T bc K' d' t' θ') =
      (𝐱).map (localFourierChartComparison ℓ ψ φ T bc K d t θ ≫
        (T.1.map Λ ((𝐩𝐥).map ((𝐓𝐊).map y))) ⟦(2 : ℤ)⟧') := by
  unfold localFourierChartComparison
  refine (hS₀.1 Λ ((𝐩𝐠).map ((𝐆𝐊).map g))).elim fun σ hσ => ?_
  refine (T.2.1.1 Λ (localFourierStrictKernelIso ℓ ψ φ bc K d)).elim fun β hβ => ?_
  refine (T.2.1.1 Λ (localFourierStrictKernelIso ℓ ψ φ bc K' d')).elim fun β' hβ' => ?_
  refine (T.2.1.1 Λ ((𝐩𝐥).map ((𝐓𝐊).map y))).elim fun γ hγ => ?_
  refine hθ.2.elim fun τ hτ => ?_
  refine hθ'.2.elim fun τ' hτ' => ?_
  exact localFourierChartComparison_naturality_of_triangles ℓ ψ φ S₀ T bc g y d d' hd t t' ht ht'
    θ θ' σ hσ.2.1 hσ.2.2 β hβ.2.1 hβ.2.2 β' hβ'.2.1 hβ'.2.2 γ hγ.2.1 hγ.2.2 τ hτ.2.1 hτ.2.2
    τ' hτ'.2.1 hτ'.2.2

end Naturality

end Langlands.Henniart.Laumon
