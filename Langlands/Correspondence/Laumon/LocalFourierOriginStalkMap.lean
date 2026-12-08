import Langlands.Correspondence.Laumon.OriginPhaseVanishing

/-!
# The comparison of stalks at the origin of the chart at `∞'`

For a morphism `q : K|_{T₀}[-1] ⟶ j₀! V` from the shifted restriction of a bounded constructible
`K` on the affine line to the henselian trait `T₀` at the origin to the extension by zero of a
lisse `V` on `η₀`, the chart comparison of Laumon's Lemme (2.4.2.1), printed p. 162
(`localFourierChartComparison`), the stalk shift and the degree shift give a map
`localFourierOriginStalkMap` from degree `-1` of the stalk at `(0, ∞')` of the global vanishing
cycles of `K` to the stalk `F^(0,∞')(V)`. For `q` the shifted specialization quotient this is the
map `d` of `IsLocalFourierOriginPhase`.

This module also provides the triangle lemmas used to show that the map is an isomorphism when
the cone of `q` is pulled back along `b : T₀ ⟶ Spec k`, that is, when there is a distinguished
triangle `Lb^* P ⟶ K|_{T₀}[-1] ⟶ j₀! V ⟶ Lb^* P[1]` with second arrow `q`: applying `Li^*` to the
triangle identifies `Lb^* P` with `Lb^* Li^* K|_{T₀}[-1]` (`pulledBackClosedFibreIso`), the
restriction to `T₀` of the constant complex on the fibre of `K` at the origin
(`isIso_map_map_localFourierStrictKernelIso_of_pulledBack`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Map

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ))

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The map of stalks at the origin of the chart at `∞'` induced by a morphism `Θ` from the
pullback of the global vanishing cycles of `K` to the strict local special fibre to the vanishing
cycles of the transformed kernel of `j₀! V`, shifted by `[2]`: `Θ` pulled back to the closed pair,
composed with the stalk shift and the degree shift `H⁻¹(C[2]) = H¹(C)`. It maps degree `-1` of the
stalk of the global vanishing cycles of `K` at `(0, ∞')` to the stalk `F^(0,∞')(V)`. -/
def localFourierOriginStalkMapOf (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero))
    (Θ : L((strictChartSpecialMap (endStrictRingHom k) (localFourierGlobalChartMap k .zeroInfinity)
        (localFourierGlobalChartMap_comp k .zeroInfinity))^*⟦Λ⟧).obj
        (localFourierGlobalVanishingCycles ℓ ψ .zeroInfinity K) ⟶
      (vanishingCycles Λ (ι := endStrictRingHom k) (localFourierChart k)
        ((localFourierTraitKernel ℓ ψ .zeroInfinity).obj
          (D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj (localFourierInput ℓ V)))) ⟦(2 : ℤ)⟧) :
    pointStalkCohomology Λ (LocalFourierPhase.globalChart k .zeroInfinity)
        (localFourierGlobalVanishingCycles ℓ ψ .zeroInfinity K)
        (localFourierGlobalStrictPoint k .zeroInfinity) (-1) ⟶
      localFourierZeroInfinity ℓ ψ V :=
  (DerivedCategory.homologyFunctor _ (-1)).map (pointComplexMap Λ
      ((leftDerivedUpperStarCompOfEq Λ (localFourierStrictPoint_comp k .zeroInfinity)).hom.app _ ≫
        L((localFourierStrictPoint k)^*⟦Λ⟧).map Θ)) ≫
    (DerivedCategory.homologyFunctor _ (-1)).map
      (pointStalkShiftIso Λ (localFourierChart k)
        (localFourierVanishingCycles ℓ ψ .zeroInfinity (localFourierInput ℓ V))
        (localFourierStrictPoint k) 2).hom ≫
    ((DerivedCategory.homologyFunctor _ 0).shiftIso (2 : ℤ) (-1) 1 (by norm_num)).hom.app _

/-- The comparison of stalks at the origin of the chart at `∞'` induced by a morphism
`q : K|_{T₀}[-1] ⟶ j₀! V`: `localFourierOriginStalkMapOf` of the chart comparison
`localFourierChartComparison` with `q`, the exchange `t` and the shift comparison `θ`. -/
def localFourierOriginStalkMap (T : LocalFourierSystem k)
    (bc : LocalFourierKernelIdentification ℓ ψ .zeroInfinity)
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero))
    (q : ((localFourierSourceRestriction ℓ .zeroInfinity).obj K) ⟦(-1 : ℤ)⟧ ⟶
      D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj (localFourierInput ℓ V))
    (t : LocalFourierChartExchange ℓ ψ .zeroInfinity K)
    (θ : chartVanishingCycles Λ (localFourierChart k)
        ((localFourierLocalStrictKernel ℓ ψ .zeroInfinity V) ⟦(2 : ℤ)⟧) ⟶
      (chartVanishingCycles Λ (localFourierChart k)
        (localFourierLocalStrictKernel ℓ ψ .zeroInfinity V)) ⟦(2 : ℤ)⟧) :
    pointStalkCohomology Λ (LocalFourierPhase.globalChart k .zeroInfinity)
        (localFourierGlobalVanishingCycles ℓ ψ .zeroInfinity K)
        (localFourierGlobalStrictPoint k .zeroInfinity) (-1) ⟶
      localFourierZeroInfinity ℓ ψ V :=
  localFourierOriginStalkMapOf ℓ ψ K V (localFourierChartComparison ℓ ψ .zeroInfinity T bc K q t θ)

end Map

section AbstractTriangle

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- A triangulated functor vanishing on the third vertex of a distinguished triangle sends its
first morphism to an isomorphism. -/
theorem isIso_map_mor₁_of_isZero_obj₃ (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    {X Y Z : C} (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ X⟦(1 : ℤ)⟧)
    (h : Triangle.mk a b c ∈ distTriang C) (hz : IsZero (F.obj Z)) : IsIso (F.map a) :=
  (Triangle.isZero₃_iff_isIso₁ _ (F.map_distinguished _ h)).1 hz

end AbstractTriangle

section PulledBack

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
/-- The closed fibre of an extension by zero from the punctured trait vanishes. -/
theorem isZero_closedPoint_zeroExtension
    (W : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (puncturedEnd k .zero))
      Ab.{u + 1}) (condensedRingObj Λ (puncturedEnd k .zero)))) :
    IsZero (L((endClosedPoint k)^*⟦Λ⟧).obj
      (D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj W)) :=
  isZero_leftDerivedUpperStar_obj_openImmersionLowerShriek_of_disjoint Λ
    (puncturedEndToTrait k .zero) (endClosedPoint k)
    (isCompl_endClosedPoint_puncturedEndToTrait k .zero).disjoint.symm W

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
/-- For a distinguished triangle `X ⟶ Y ⟶ j₀! W ⟶ X[1]` on the origin trait, the closed fibre
`Li^*` of the first arrow is an isomorphism. -/
theorem isIso_closedPoint_map_of_triangle
    {X Y : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (endTrait k .zero))
      Ab.{u + 1}) (condensedRingObj Λ (endTrait k .zero)))}
    {W : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (puncturedEnd k .zero))
      Ab.{u + 1}) (condensedRingObj Λ (puncturedEnd k .zero)))}
    (a : X ⟶ Y) (q : Y ⟶ D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj W)
    (c : D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj W ⟶ X⟦(1 : ℤ)⟧)
    (htri : Triangle.mk a q c ∈ distTriang _) :
    IsIso (L((endClosedPoint k)^*⟦Λ⟧).map a) :=
  isIso_map_mor₁_of_isZero_obj₃ L((endClosedPoint k)^*⟦Λ⟧) a q c htri
    (isZero_closedPoint_zeroExtension ℓ W)

/-- For a distinguished triangle `Lb^* P ⟶ Y ⟶ j₀! W ⟶ Lb^* P[1]` on the origin trait, the
first arrow identifies `Lb^* P` with `Lb^* Li^* Y`: the closed fibre `Li^*` kills `j₀! W`, and
`Li^* Lb^* ≅ 𝟭`. -/
def pulledBackClosedFibreIso
    (P : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of k)))))
    {Y : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (endTrait k .zero))
      Ab.{u + 1}) (condensedRingObj Λ (endTrait k .zero)))}
    {W : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (puncturedEnd k .zero))
      Ab.{u + 1}) (condensedRingObj Λ (puncturedEnd k .zero)))}
    (a : L((endTraitBase k)^*⟦Λ⟧).obj P ⟶ Y)
    (q : Y ⟶ D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj W)
    (c : D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj W ⟶
      (L((endTraitBase k)^*⟦Λ⟧).obj P) ⟦(1 : ℤ)⟧)
    (htri : Triangle.mk a q c ∈ distTriang _) :
    L((endTraitBase k)^*⟦Λ⟧).obj P ≅ traitClosedPullback Λ Y :=
  L((endTraitBase k)^*⟦Λ⟧).mapIso ((traitClosedPullbackIso Λ P).symm ≪≫
    @asIso _ _ _ _ (L((endClosedPoint k)^*⟦Λ⟧).map a)
      (isIso_closedPoint_map_of_triangle ℓ a q c htri))

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
/-- A functor vanishing on the shifted closed-fibre pullback `(Lb^* Li^* Y')[-1]` vanishes on the
first vertex `Lb^* P` of a distinguished triangle `Lb^* P ⟶ Y'[-1] ⟶ j₀! W ⟶ Lb^* P[1]`. -/
theorem isZero_map_pulledBack_of_closedPullback
    (P : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of k)))))
    {Y' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (endTrait k .zero))
      Ab.{u + 1}) (condensedRingObj Λ (endTrait k .zero)))}
    {W : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (puncturedEnd k .zero))
      Ab.{u + 1}) (condensedRingObj Λ (puncturedEnd k .zero)))}
    (a : L((endTraitBase k)^*⟦Λ⟧).obj P ⟶ Y' ⟦(-1 : ℤ)⟧)
    (q : Y' ⟦(-1 : ℤ)⟧ ⟶ D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj W)
    (c : D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj W ⟶
      (L((endTraitBase k)^*⟦Λ⟧).obj P) ⟦(1 : ℤ)⟧)
    (htri : Triangle.mk a q c ∈ distTriang _)
    {𝒳 : Type*} [Category 𝒳] [HasZeroMorphisms 𝒳]
    (F : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (endTrait k .zero))
      Ab.{u + 1}) (condensedRingObj Λ (endTrait k .zero))) ⥤ 𝒳)
    (hz : IsZero (F.obj ((traitClosedPullback Λ Y') ⟦(-1 : ℤ)⟧))) :
    IsZero (F.obj (L((endTraitBase k)^*⟦Λ⟧).obj P)) :=
  hz.of_iso (F.mapIso (pulledBackClosedFibreIso ℓ P a q c htri ≪≫
    L((endTraitBase k)^*⟦Λ⟧).mapIso
      ((L((endClosedPoint k)^*⟦Λ⟧).commShiftIso (-1 : ℤ)).app _) ≪≫
    (L((endTraitBase k)^*⟦Λ⟧).commShiftIso (-1 : ℤ)).app _))

end PulledBack

section Quotient

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ))

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

set_option maxHeartbeats 400000 in
/-- The image of `q` under `xs ∘ G ∘ L(pr)^* ∘ [2] ∘ LFTK` is an isomorphism if these functors
are triangulated, `q` is the second arrow of a distinguished triangle, and the composite functor
vanishes on its first vertex. -/
theorem isIso_map_map_quotient_of_isZero (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero))
    {Z : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (endTrait k .zero))
      Ab.{u + 1}) (condensedRingObj Λ (endTrait k .zero)))}
    (a : Z ⟶ ((localFourierSourceRestriction ℓ .zeroInfinity).obj K) ⟦(-1 : ℤ)⟧)
    (q : ((localFourierSourceRestriction ℓ .zeroInfinity).obj K) ⟦(-1 : ℤ)⟧ ⟶
      D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj (localFourierInput ℓ V))
    (c : D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj (localFourierInput ℓ V) ⟶ Z ⟦(1 : ℤ)⟧)
    {𝒮' 𝒳 : Type*} {_ : Category 𝒮'} {_ : Category 𝒳} [Preadditive 𝒮'] [Preadditive 𝒳]
    [HasZeroObject 𝒮'] [HasZeroObject 𝒳] [HasShift 𝒮' ℤ] [HasShift 𝒳 ℤ]
    [∀ n : ℤ, (shiftFunctor 𝒮' n).Additive] [∀ n : ℤ, (shiftFunctor 𝒳 n).Additive]
    [Pretriangulated 𝒮'] [Pretriangulated 𝒳]
    (G : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart (endStrictRingHom k) (localFourierChart k))) Ab.{u + 1})
      (condensedRingObj Λ (strictChart (endStrictRingHom k) (localFourierChart k)))) ⥤ 𝒮')
    (xs : 𝒮' ⥤ 𝒳) [instG : G.CommShift ℤ] [hG : G.IsTriangulated] [xs.CommShift ℤ]
    [xs.IsTriangulated]
    (htri : Triangle.mk a q c ∈ distTriang _)
    (hz : IsZero (xs.obj (G.obj (L((strictChartProjection (endStrictRingHom k) (localFourierChart k))^*⟦Λ⟧).obj
      (((localFourierTraitKernel ℓ ψ .zeroInfinity).obj Z) ⟦(2 : ℤ)⟧))))) :
    IsIso (xs.map (G.map (L((strictChartProjection (endStrictRingHom k) (localFourierChart k))^*⟦Λ⟧).map
      (((localFourierTraitKernel ℓ ψ .zeroInfinity).map q) ⟦(2 : ℤ)⟧')))) := by
  let : (tensorRight (L((LocalFourierPhase.planeMap k .zeroInfinity)^*⟦Λ⟧).obj
      (arithmeticFourierKernel k ℓ ψ).obj)).CommShift ℤ :=
    DerivedCategory.commShiftTensorRight
      (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (LocalFourierPhase.domain k .zeroInfinity))
        Ab.{u + 1}) (condensedRingObj Λ (LocalFourierPhase.domain k .zeroInfinity))) _
  have : (tensorRight (L((LocalFourierPhase.planeMap k .zeroInfinity)^*⟦Λ⟧).obj
      (arithmeticFourierKernel k ℓ ψ).obj)).IsTriangulated :=
    DerivedCategory.isTriangulated_tensorRight
      (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (LocalFourierPhase.domain k .zeroInfinity))
        Ab.{u + 1}) (condensedRingObj Λ (LocalFourierPhase.domain k .zeroInfinity))) _
  let : (localFourierTraitKernel ℓ ψ .zeroInfinity).CommShift ℤ :=
    inferInstanceAs ((L((LocalFourierPhase.inclusion k .zeroInfinity ≫ localFourierSource k)^*⟦Λ⟧) ⋙
      tensorRight (L((LocalFourierPhase.planeMap k .zeroInfinity)^*⟦Λ⟧).obj
        (arithmeticFourierKernel k ℓ ψ).obj) ⋙
      D((LocalFourierPhase.inclusion k .zeroInfinity)_!open⟦Λ⟧)).CommShift ℤ)
  have : (localFourierTraitKernel ℓ ψ .zeroInfinity).IsTriangulated :=
    inferInstanceAs ((L((LocalFourierPhase.inclusion k .zeroInfinity ≫ localFourierSource k)^*⟦Λ⟧) ⋙
      tensorRight (L((LocalFourierPhase.planeMap k .zeroInfinity)^*⟦Λ⟧).obj
        (arithmeticFourierKernel k ℓ ψ).obj) ⋙
      D((LocalFourierPhase.inclusion k .zeroInfinity)_!open⟦Λ⟧)).IsTriangulated)
  exact isIso_map_mor₂_of_isZero
    (localFourierTraitKernel ℓ ψ .zeroInfinity ⋙ shiftFunctor _ (2 : ℤ) ⋙
      L((strictChartProjection (endStrictRingHom k) (localFourierChart k))^*⟦Λ⟧) ⋙ G ⋙ xs)
    htri hz


/-- The restriction to the origin trait of the constant complex on the fibre of `K` at the
origin is the closed-fibre pullback of the restriction of `K`
(`originConstantRestrictionIso`, inverted). -/
def originConstantSourceRestrictionIso (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    traitClosedPullback Λ ((localFourierSourceRestriction ℓ .zeroInfinity).obj K) ≅
      (localFourierSourceRestriction ℓ .zeroInfinity).obj (originConstantComplex ℓ K) :=
  (originConstantRestrictionIso ℓ K).symm

set_option maxHeartbeats 400000 in
/-- For a distinguished triangle `Lb^* P ⟶ K|_{T₀}[-1] ⟶ j₀! V ⟶ Lb^* P[1]` with second arrow
`q`, the kernel identification `localFourierStrictKernelIso bc K q` is sent to an isomorphism by
triangulated functors `xs ∘ G` that vanish on the pullback of the strict global kernel of the
constant complex `originConstantComplex K` on the fibre of `K` at the origin. -/
theorem isIso_map_map_localFourierStrictKernelIso_of_pulledBack
    (bc : LocalFourierKernelIdentification ℓ ψ .zeroInfinity)
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero))
    (P : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of k)))))
    (a : L((endTraitBase k)^*⟦Λ⟧).obj P ⟶
      ((localFourierSourceRestriction ℓ .zeroInfinity).obj K) ⟦(-1 : ℤ)⟧)
    (q : ((localFourierSourceRestriction ℓ .zeroInfinity).obj K) ⟦(-1 : ℤ)⟧ ⟶
      D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj (localFourierInput ℓ V))
    (c : D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj (localFourierInput ℓ V) ⟶
      (L((endTraitBase k)^*⟦Λ⟧).obj P) ⟦(1 : ℤ)⟧)
    (htri : Triangle.mk a q c ∈ distTriang _)
    {𝒮' 𝒳 : Type*} {_ : Category 𝒮'} {_ : Category 𝒳} [Preadditive 𝒮'] [Preadditive 𝒳]
    [HasZeroObject 𝒮'] [HasZeroObject 𝒳] [HasShift 𝒮' ℤ] [HasShift 𝒳 ℤ]
    [∀ n : ℤ, (shiftFunctor 𝒮' n).Additive] [∀ n : ℤ, (shiftFunctor 𝒳 n).Additive]
    [Pretriangulated 𝒮'] [Pretriangulated 𝒳]
    (G : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart (endStrictRingHom k) (localFourierChart k))) Ab.{u + 1})
      (condensedRingObj Λ (strictChart (endStrictRingHom k) (localFourierChart k)))) ⥤ 𝒮')
    (xs : 𝒮' ⥤ 𝒳) [instG : G.CommShift ℤ] [hG : G.IsTriangulated] [xs.CommShift ℤ]
    [xs.IsTriangulated]
    (hz : IsZero (xs.obj (G.obj (L((strictChartMap (endStrictRingHom k)
        (localFourierGlobalChartMap k .zeroInfinity)
        (localFourierGlobalChartMap_comp k .zeroInfinity))^*⟦Λ⟧).obj
        (localFourierGlobalStrictKernel ℓ ψ .zeroInfinity (originConstantComplex ℓ K)))))) :
    IsIso (xs.map (G.map (localFourierStrictKernelIso ℓ ψ .zeroInfinity bc K q))) := by
  refine isIso_map_map_localFourierStrictKernelIso ℓ ψ bc K q G xs ?_
  refine isIso_map_map_quotient_of_isZero ℓ ψ K V a q c G xs htri ?_
  refine isZero_map_pulledBack_of_closedPullback ℓ P a q c htri
    (localFourierTraitKernel ℓ ψ .zeroInfinity ⋙ shiftFunctor _ (2 : ℤ) ⋙
      L((strictChartProjection (endStrictRingHom k) (localFourierChart k))^*⟦Λ⟧) ⋙ G ⋙ xs) ?_
  exact isZero_map_map_of_localFourierStrictKernelIso ℓ ψ bc (originConstantComplex ℓ K)
    (originConstantSourceRestrictionIso ℓ K) G xs hz

end Quotient

end Langlands.Henniart.Laumon
