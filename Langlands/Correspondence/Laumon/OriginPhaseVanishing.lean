import Langlands.Correspondence.Laumon.LocalFourierOriginPhaseInputs
import Langlands.Correspondence.Laumon.InfiniteKernelSpecialRestriction
import Langlands.Correspondence.Laumon.EndTraitBoundary
import Langlands.Correspondence.Laumon.CohomologySheafRestriction
import Langlands.Correspondence.Laumon.LocalTermsBounds
import WeilConjectures.TraceFormula.Specialization.SliceSupport
import Langlands.Tactic.OpaqueExpand
import Langlands.Correspondence.Laumon.LocalFourierInfinityZeroKernel

/-!
# Vanishing at the closed pair for constant inputs, and isomorphism criteria

This file collects the inputs of the isomorphism part of the finite-origin phase
(`LocalFourierOriginPhaseIso`, file `Langlands.Correspondence.Laumon.OriginPhaseParts`).

- Geometry: the image of the closed pair in the special fibre of the global chart at `∞'` lies in
  the open `A × s̄_∞'` (`range_localFourierGlobalStrictPoint_subset`).
- Lisse inputs: the cohomology sheaves of a complex pulled back from `Spec k` are lisse on the
  whole affine line `A` (`isAdicLisseSheaf_curveCohomologySheaf_fourierLineStructure`). Hence
  `InfiniteFourierLisseVanishingStatement` makes the stalk at the closed pair of the global
  vanishing cycles of such a complex vanish
  (`isZero_localFourierGlobalStrictPoint_vanishingCycles_upperStar`).
- The constant complex `originConstantComplex K = π^*(K|₀)` on `A`: its restriction to the origin
  trait is the pullback of the closed fibre of the restriction of `K`
  (`originConstantRestrictionIso`). That is the first vertex of the specialization triangle.
- Triangulated-category lemmas (sections `Abstract`, `AbstractComp`, `AbstractTriangulated`).
- Isomorphism criteria for the kernel identification `localFourierStrictKernelIso`
  (`isIso_map_map_localFourierStrictKernelIso`, `isIso_localFourierStrictKernelIso_id`,
  `isZero_map_map_of_localFourierStrictKernelIso`) and for the shifted specialization quotient
  (`isIso_map_map_originQuotient`).

The criteria for the kernel identification and the quotient unfold it, split it into its
factors with `Functor.map_comp`, and treat each factor separately with lemmas whose category
structures are fixed by unification. The factors of the Library terms carry both
`compactInternalDerivedCategory` and `instCategoryDerivedCategory`, and both composite and nested
forms of the objects. A single pattern for the whole composite would identify them, and the
elaborator would unfold the derived functors.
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

section Geometry

variable (k : Type u) [Field k]

/-- The image of the closed pair in the special fibre of the global chart at `∞'` maps to the image
of the origin in the projective line: its composite with the map to the source `ℙ¹` is the closed
point of the origin trait followed by the affine chart. -/
theorem localFourierGlobalStrictPoint_comp_source :
    localFourierGlobalStrictPoint k .zeroInfinity ≫ infiniteFourierSpecialToSource k =
      (Spec.map (CommRingCat.ofHom (strictResidueBaseHom k)) ≫ localFourierClosedPoint k ≫
        localFourierSource k ≫ endTraitToChart k .zero) ≫
        ProjectiveLine.affineChart (Spec (.of k)) := by
  have h := congrArg (· ≫ pullback.fst (LocalFourierPhase.globalProjection k .zeroInfinity)
      (LocalFourierPhase.globalTargetMap k .zeroInfinity) ≫
        ProjectiveSpace.map (ULift.{u} (Fin 2)) (fourierDualCompletion k).hom)
    (rationalStrictChartPoint_i_projection k (f := LocalFourierPhase.globalChart k .zeroInfinity) _
      (localFourierGlobalPoint_comp k .zeroInfinity))
  simp only [Category.assoc] at h
  simp only [infiniteFourierSpecialToSource, fourierChartSpecialToArithmetic,
    fourierStrictSourceMap, Category.assoc]
  refine h.trans ?_
  simp only [localFourierGlobalChartMap]
  erw [pullback.lift_fst_assoc, IsPullback.lift_fst]
  rfl

/-- The image of the closed pair in the special fibre of the global chart at `∞'` lies in the open
`A × s̄_∞'` of `infiniteFourierLisseSpecialOpen` for the whole affine line `A`. -/
theorem range_localFourierGlobalStrictPoint_subset :
    Set.range (localFourierGlobalStrictPoint k .zeroInfinity) ⊆
      Set.range (infiniteFourierLisseSpecialOpen k ⊤).ι := by
  rintro _ ⟨p, rfl⟩
  rw [Scheme.Opens.range_ι]
  show infiniteFourierSpecialToSource k (localFourierGlobalStrictPoint k .zeroInfinity p) ∈
    ((⊤ : (fourierLine k).left.Opens).ι ≫ (fourierDualChart k).left).opensRange
  rw [← Scheme.Hom.comp_apply, localFourierGlobalStrictPoint_comp_source, Scheme.Hom.comp_apply]
  have e : ((⊤ : (fourierLine k).left.Opens).ι ≫ (fourierDualChart k).left).opensRange =
      (ProjectiveLine.affineChart (Spec (.of k))).opensRange := by
    rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, Scheme.Hom.image_top_eq_opensRange]
    rfl
  rw [e]
  exact ⟨_, rfl⟩

end Geometry

section Lisse

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- The cohomology sheaves of the pullback to the affine line `A` of a bounded constructible complex
on `Spec k` are lisse on the whole of `A`: on `Spec k` every complex is lisse on a nonempty open,
which is everything, and pullback preserves lisse sheaves. -/
theorem isAdicLisseSheaf_curveCohomologySheaf_fourierLineStructure
    (M : Dᵇc((fourierBase k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) :
    IsAdicLisseSheaf (((⊤ : (fourierLine k).left.Opens).ι)^*ᵃ[ℓ].obj
      (curveCohomologySheaf ℓ (fourierLine k).left
        ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
          (fourierLineStructure k)).obj M) n)) := by
  have : TopologicalSpace.NoetherianSpace (fourierBase k).left :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace (Spec (.of k)))
  have : IsIntegral (fourierBase k).left := inferInstanceAs (IsIntegral (Spec (.of k)))
  obtain ⟨U, ⟨⟨x, hx⟩⟩, hl⟩ := exists_isAdicLisseSheaf_curveCohomologySheaf ℓ (fourierBase k).left M
  have hU : U = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have : y = x := Subsingleton.elim (α := PrimeSpectrum k) y x
    rwa [this]
  subst hU
  have : IsIso (⊤ : (fourierBase k).left.Opens).ι := by
    rw [← Scheme.topIso_hom]
    infer_instance
  have h₀ : IsAdicLisseSheaf (curveCohomologySheaf ℓ (fourierBase k).left M n) :=
    IsAdicLisseSheaf.of_upperStar_of_isIso _ (hl n)
  exact ((h₀.upperStar (fourierLineStructure k).left).of_iso
    (curveCohomologySheafUpperStarIso ℓ (fourierLineStructure k) M n)).upperStar _

end Lisse

section Vanishing

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

set_option maxHeartbeats 400000 in
/-- For a nontrivial character `ψ`, the stalk at the image of the closed pair of the global
vanishing cycles of the kernel at infinity vanishes for every complex pulled back from `Spec k`:
`InfiniteFourierLisseVanishingStatement` applies to the open `A`, and the point lies in
`A × s̄_∞'` (`range_localFourierGlobalStrictPoint_subset`). -/
theorem isZero_localFourierGlobalStrictPoint_vanishingCycles_upperStar
    (hL : InfiniteFourierLisseVanishingStatement.{u}) (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1)
    (M : Dᵇc((fourierBase k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    IsZero (L((localFourierGlobalStrictPoint k .zeroInfinity)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
      (localFourierGlobalVanishingCycles ℓ ψ .zeroInfinity
        ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
          (fourierLineStructure k)).obj M))) :=
  isZero_leftDerivedUpperStar_of_range_subset _ _ (infiniteFourierLisseSpecialOpen k ⊤).ι
    (range_localFourierGlobalStrictPoint_subset k)
    (hL k ℓ ψ hψ _ ⊤ (isAdicLisseSheaf_curveCohomologySheaf_fourierLineStructure ℓ M))

end Vanishing

section Abstract

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- A triangulated functor sends the third component of a morphism of distinguished triangles to
an isomorphism if it does so for the first two components. -/
theorem isIso_map_hom₃_of_exists (G : C ⥤ D) [G.CommShift ℤ] [G.IsTriangulated]
    {T₁ T₂ : Triangle C} (h₁ : T₁ ∈ distTriang C) (h₂ : T₂ ∈ distTriang C)
    {f₁ : T₁.obj₁ ⟶ T₂.obj₁} {f₂ : T₁.obj₂ ⟶ T₂.obj₂} {f₃ : T₁.obj₃ ⟶ T₂.obj₃}
    (hτ : ∃ τ : T₁ ⟶ T₂, τ.hom₁ = f₁ ∧ τ.hom₂ = f₂ ∧ τ.hom₃ = f₃)
    (i₁ : IsIso (G.map f₁)) (i₂ : IsIso (G.map f₂)) : IsIso (G.map f₃) := by
  obtain ⟨τ, rfl, rfl, rfl⟩ := hτ
  exact isIso₃_of_isIso₁₂ (G.mapTriangle.map τ) (G.map_distinguished _ h₁)
    (G.map_distinguished _ h₂) i₁ i₂

/-- A triangulated functor vanishing on the first vertex of a distinguished triangle sends its
second morphism to an isomorphism. -/
theorem isIso_map_mor₂_of_isZero (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    {T : Triangle C} (hT : T ∈ distTriang C) (h : IsZero (F.obj T.obj₁)) : IsIso (F.map T.mor₂) :=
  (Triangle.isZero₁_iff_isIso₂ _ (F.map_distinguished _ hT)).1 h

/-- A triangulated functor vanishing on the first and third vertices of a distinguished triangle
vanishes on the second. -/
theorem isZero_map_obj₂ (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    {T : Triangle C} (hT : T ∈ distTriang C) (h₁ : IsZero (F.obj T.obj₁))
    (h₃ : IsZero (F.obj T.obj₃)) : IsZero (F.obj T.obj₂) :=
  Triangle.isZero₂_of_isZero₁₃ _ (F.map_distinguished _ hT) h₁ h₃

end Abstract

section AbstractComp

variable {𝒜 ℬ 𝒞 𝒟 : Type*} {_ : Category 𝒜} {_ : Category ℬ} {_ : Category 𝒞} {_ : Category 𝒟}

/-- A functor sends `a ≫ f ≫ b` to an isomorphism if `a`, `b` are isomorphisms and it sends `f`
to an isomorphism. -/
theorem isIso_map_comp₃ (G : 𝒜 ⥤ ℬ) {W X Y Z : 𝒜} (a : W ⟶ X) (f : X ⟶ Y) (b : Y ⟶ Z)
    (ha : IsIso a) (hf : IsIso (G.map f)) (hb : IsIso b) : IsIso (G.map (a ≫ f ≫ b)) := by
  rw [G.map_comp, G.map_comp]
  infer_instance

/-- The composite of the maps induced by three functors on `e(W) ≫ b`, for a natural isomorphism
`e : xg ≅ P ⋙ xs`, with two isomorphisms, is an isomorphism if `b` is. The hypothesis on `b` may
use some natural isomorphism `xg ≅ P ⋙ xs`. -/
theorem isIso_map_map_map_app_comp {𝒜₀ 𝒜₁ : Type*} {_ : Category 𝒜₀} {_ : Category 𝒜₁} (H : 𝒞 ⥤ 𝒟)
    (RΓ : ℬ ⥤ 𝒞) (R : 𝒜 ⥤ ℬ) {xg : 𝒜₀ ⥤ 𝒜} {P : 𝒜₀ ⥤ 𝒜₁} {xs : 𝒜₁ ⥤ 𝒜} (e : xg ≅ P ⋙ xs)
    (W : 𝒜₀) {Z : 𝒜} (b : xs.obj (P.obj W) ⟶ Z) (hb : (xg ≅ P ⋙ xs) → IsIso b) {W' : 𝒞}
    (p : RΓ.obj (R.obj Z) ⟶ W') (hp : IsIso p) {V : 𝒟} (s : H.obj W' ⟶ V) (hs : IsIso s) :
    IsIso (H.map (RΓ.map (R.map (e.hom.app W ≫ b))) ≫ H.map p ≫ s) := by
  have := hb e
  infer_instance

/-- The image under a functor of a morphism that is an isomorphism is an isomorphism. -/
theorem isIso_map_of_isIso (F : 𝒜 ⥤ ℬ) {X Y : 𝒜} {f : X ⟶ Y} (h : IsIso f) : IsIso (F.map f) :=
  inferInstance

/-- A composite of isomorphisms is an isomorphism. -/
theorem isIso_comp_of_isIso {X Y Z : 𝒜} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsIso f) (hg : IsIso g) :
    IsIso (f ≫ g) :=
  inferInstance

/-- The morphism of an isomorphism is an isomorphism (`Iso.isIso_hom` with the category structure
determined by unification). -/
theorem isIso_iso_hom' {X Y : 𝒜} (e : X ≅ Y) : IsIso e.hom :=
  inferInstance

/-- A component of a natural isomorphism is an isomorphism (`NatIso.hom_app_isIso` with the
category structures determined by unification). -/
theorem isIso_hom_app' {F G : 𝒜 ⥤ ℬ} (e : F ≅ G) (X : 𝒜) : IsIso (e.hom.app X) :=
  inferInstance

/-- If `f : P(W) ⟶ Y` is an isomorphism and `W` is zero, then `xs(Y)` is zero. -/
theorem isZero_obj_of_isIso_map [HasZeroMorphisms 𝒜] [HasZeroMorphisms ℬ] [HasZeroMorphisms 𝒞]
    (P : 𝒜 ⥤ ℬ) (xs : ℬ ⥤ 𝒞) [P.PreservesZeroMorphisms] [xs.PreservesZeroMorphisms]
    {W : 𝒜} {Y : ℬ} (f : P.obj W ⟶ Y) (hf : IsIso f) (hW : IsZero W) : IsZero (xs.obj Y) :=
  xs.map_isZero ((P.map_isZero hW).of_iso (asIso f).symm)

/-- If `f : P(W) ⟶ Y` is an isomorphism and `xg ≅ P ⋙ xs` with `xg(W)` zero, then `xs(Y)` is
zero. -/
theorem isZero_obj_of_isIso_comp (P : 𝒜 ⥤ ℬ) (xs : ℬ ⥤ 𝒞) (xg : 𝒜 ⥤ 𝒞) (e : xg ≅ P ⋙ xs)
    {W : 𝒜} {Y : ℬ} (f : P.obj W ⟶ Y) (hf : IsIso f) (h : IsZero (xg.obj W)) :
    IsZero (xs.obj Y) :=
  h.of_iso ((xs.mapIso (asIso f)).symm ≪≫ (e.app W).symm)

end AbstractComp

section AbstractTriangulated

variable {𝒯 𝒰 𝒮 𝒮' 𝒳 : Type*} [Category 𝒯] [Category 𝒰] [Category 𝒮] [Category 𝒮'] [Category 𝒳]
  [Preadditive 𝒯] [Preadditive 𝒰] [Preadditive 𝒮] [Preadditive 𝒮'] [Preadditive 𝒳]
  [HasZeroObject 𝒯] [HasZeroObject 𝒰] [HasZeroObject 𝒮] [HasZeroObject 𝒮'] [HasZeroObject 𝒳]
  [HasShift 𝒯 ℤ] [HasShift 𝒰 ℤ] [HasShift 𝒮 ℤ] [HasShift 𝒮' ℤ] [HasShift 𝒳 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒰 n).Additive]
  [∀ n : ℤ, (shiftFunctor 𝒮 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒮' n).Additive]
  [∀ n : ℤ, (shiftFunctor 𝒳 n).Additive]
  [Pretriangulated 𝒯] [Pretriangulated 𝒰] [Pretriangulated 𝒮] [Pretriangulated 𝒮']
  [Pretriangulated 𝒳]

/-- The image of the second morphism of a distinguished triangle under the triangulated functor
`xs ∘ G ∘ pr ∘ [2] ∘ LFTK ∘ [-1]` is an isomorphism if this functor vanishes on the first vertex. -/
theorem isIso_map_shift_mor₂_of_isZero (LFTK : 𝒯 ⥤ 𝒰) (pr : 𝒰 ⥤ 𝒮) (G : 𝒮 ⥤ 𝒮') (xs : 𝒮' ⥤ 𝒳)
    [LFTK.CommShift ℤ] [LFTK.IsTriangulated] [pr.CommShift ℤ] [pr.IsTriangulated]
    [G.CommShift ℤ] [G.IsTriangulated] [xs.CommShift ℤ] [xs.IsTriangulated]
    {T : Triangle 𝒯} (hT : T ∈ distTriang 𝒯)
    (h : IsZero (xs.obj (G.obj (pr.obj ((LFTK.obj (T.obj₁⟦(-1 : ℤ)⟧)) ⟦(2 : ℤ)⟧))))) :
    IsIso (xs.map (G.map (pr.map ((LFTK.map (T.mor₂⟦(-1 : ℤ)⟧')) ⟦(2 : ℤ)⟧')))) :=
  isIso_map_mor₂_of_isZero
    (shiftFunctor 𝒯 (-1 : ℤ) ⋙ LFTK ⋙ shiftFunctor 𝒰 (2 : ℤ) ⋙ pr ⋙ G ⋙ xs) hT h

end AbstractTriangulated

section Constant

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

variable (k) in
/-- The origin of the affine line `A`, as the closed point of the origin trait. -/
abbrev affineOriginPoint : (fourierBase k).left ⟶ (fourierLine k).left :=
  endClosedPoint k ≫ endTraitToChart k .zero

/-- The restriction of `K` to the origin of `A`, a bounded constructible complex on `Spec k`. -/
def originStalkComplex (K : Dᵇc((fourierLine k).left)⟦Λ⟧) : Dᵇc((fourierBase k).left)⟦Λ⟧ :=
  ⟨L((affineOriginPoint k)^*⟦Λ⟧).obj K.obj,
    boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ _ K.obj K.property⟩

/-- The constant complex on `A` whose fibre is the restriction of `K` to the origin. -/
abbrev originConstantComplex (K : Dᵇc((fourierLine k).left)⟦Λ⟧) : Dᵇc((fourierLine k).left)⟦Λ⟧ :=
  (boundedConstructibleUpperStar Λ ℓ (fourierLineStructure k)).obj (originStalkComplex ℓ K)

/-- The restriction of the constant complex to the origin trait is the pullback of the closed
fibre of the restriction of `K`. -/
def originConstantRestrictionIso (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    (localFourierSourceRestriction ℓ .zeroInfinity).obj (originConstantComplex ℓ K) ≅
      traitClosedPullback Λ (localFourierOriginRestriction ℓ K) :=
  (leftDerivedUpperStarCompOfEq Λ (endTraitToChart_over k .zero)).symm.app
      (originStalkComplex ℓ K).obj ≪≫
    L((endTraitBase k)^*⟦Λ⟧).mapIso
      ((leftDerivedUpperStarComp Λ (endClosedPoint k) (endTraitToChart k .zero)).app K.obj)

end Constant



section KernelIso

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ))

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

set_option maxHeartbeats 400000 in
/-- The kernel identification `localFourierStrictKernelIso bc K d` induced by a morphism `d` of
shifted source complexes is sent to an isomorphism by `xs ∘ G` if the image of `d` under
`xs ∘ G ∘ L(pr)^* ∘ [2] ∘ LFTK` is an isomorphism: the other factors of the identification are
isomorphisms. -/
theorem isIso_map_map_localFourierStrictKernelIso (bc : LocalFourierKernelIdentification ℓ ψ .zeroInfinity)
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) {Y : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (endTrait k .zero)) Ab.{u + 1})
      (condensedRingObj Λ (endTrait k .zero)))}
    (d : ((localFourierSourceRestriction ℓ .zeroInfinity).obj K) ⟦(-1 : ℤ)⟧ ⟶ Y)
    {𝒮' 𝒳 : Type*} {_ : Category 𝒮'} {_ : Category 𝒳}
    (G : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart (endStrictRingHom k) (localFourierChart k))) Ab.{u + 1})
      (condensedRingObj Λ (strictChart (endStrictRingHom k) (localFourierChart k)))) ⥤ 𝒮')
    (xs : 𝒮' ⥤ 𝒳)
    (hg : IsIso (xs.map (G.map (L((strictChartProjection (endStrictRingHom k) (localFourierChart k))^*⟦Λ⟧).map
      (((localFourierTraitKernel ℓ ψ .zeroInfinity).map d) ⟦(2 : ℤ)⟧'))))) :
    IsIso (xs.map (G.map (localFourierStrictKernelIso ℓ ψ .zeroInfinity bc K d))) := by
  unfold localFourierStrictKernelIso
  simp only [Functor.map_comp]
  refine isIso_comp_of_isIso ?_ ?_
  · exact isIso_map_of_isIso _ (isIso_map_of_isIso _ (NatIso.inv_app_isIso _ _))
  refine isIso_comp_of_isIso ?_ ?_
  · exact isIso_map_of_isIso _ (isIso_map_of_isIso _ (NatIso.hom_app_isIso _ _))
  refine isIso_comp_of_isIso ?_ ?_
  · refine isIso_comp_of_isIso ?_ ?_
    · exact isIso_map_of_isIso _ (isIso_map_of_isIso _ (isIso_map_of_isIso _ (Iso.isIso_hom _)))
    · exact hg
  · exact isIso_map_of_isIso _ (isIso_map_of_isIso _ (NatIso.hom_app_isIso _ _))

set_option maxHeartbeats 400000 in
/-- `isIso_map_map_localFourierStrictKernelIso` for the phase `(0,∞')`, with the morphism `d` on the
shifted restriction of `K` to the origin trait. -/
theorem isIso_map_map_localFourierStrictKernelIso_origin
    (bc : LocalFourierKernelIdentification ℓ ψ .zeroInfinity)
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) {Y : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (endTrait k .zero)) Ab.{u + 1})
      (condensedRingObj Λ (endTrait k .zero)))}
    (d : (localFourierOriginRestriction ℓ K) ⟦(-1 : ℤ)⟧ ⟶ Y)
    {𝒮' 𝒳 : Type*} {_ : Category 𝒮'} {_ : Category 𝒳}
    (G : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart (endStrictRingHom k) (localFourierChart k))) Ab.{u + 1})
      (condensedRingObj Λ (strictChart (endStrictRingHom k) (localFourierChart k)))) ⥤ 𝒮')
    (xs : 𝒮' ⥤ 𝒳)
    (hg : IsIso (xs.map (G.map (L((strictChartProjection (endStrictRingHom k) (localFourierChart k))^*⟦Λ⟧).map
      (((localFourierTraitKernel ℓ ψ .zeroInfinity).map d) ⟦(2 : ℤ)⟧'))))) :
    IsIso (xs.map (G.map (localFourierStrictKernelIso ℓ ψ .zeroInfinity bc K d))) :=
  isIso_map_map_localFourierStrictKernelIso ℓ ψ bc K d G xs hg

set_option maxHeartbeats 400000 in
/-- The kernel identification of the identity of the shifted source restriction is an
isomorphism. -/
theorem isIso_localFourierStrictKernelIso_id (bc : LocalFourierKernelIdentification ℓ ψ .zeroInfinity)
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    IsIso (localFourierStrictKernelIso ℓ ψ .zeroInfinity bc K (𝟙 _)) := by
  have h := isIso_map_map_localFourierStrictKernelIso ℓ ψ bc K (𝟙 _) (𝟭 _) (𝟭 _)
    (isIso_map_of_isIso _ (isIso_map_of_isIso _ (isIso_map_of_isIso _ (isIso_map_of_isIso _
      (isIso_map_of_isIso _ (IsIso.id _))))))
  exact h

set_option maxHeartbeats 400000 in
/-- If `X ≅ R(K₁)` and `xs ∘ G` vanishes on the pullback of the strict global kernel of `K₁`, then
it vanishes on `L(pr)^*(LFTK(X[-1])[2])`: the kernel identification of `K₁` is an isomorphism. -/
theorem isZero_map_map_of_localFourierStrictKernelIso (bc : LocalFourierKernelIdentification ℓ ψ .zeroInfinity)
    (K₁ : Dᵇc((fourierLine k).left)⟦Λ⟧) {X : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (endTrait k .zero)) Ab.{u + 1})
      (condensedRingObj Λ (endTrait k .zero)))}
    (ε : X ≅ (localFourierSourceRestriction ℓ .zeroInfinity).obj K₁)
    {𝒮' 𝒳 : Type*} {_ : Category 𝒮'} {_ : Category 𝒳}
    (G : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart (endStrictRingHom k) (localFourierChart k))) Ab.{u + 1})
      (condensedRingObj Λ (strictChart (endStrictRingHom k) (localFourierChart k)))) ⥤ 𝒮')
    (xs : 𝒮' ⥤ 𝒳) [HasZeroMorphisms 𝒳]
    (hz : IsZero (xs.obj (G.obj (L((strictChartMap (endStrictRingHom k) (localFourierGlobalChartMap k .zeroInfinity)
        (localFourierGlobalChartMap_comp k .zeroInfinity))^*⟦Λ⟧).obj (localFourierGlobalStrictKernel ℓ ψ .zeroInfinity K₁))))) :
    IsZero (xs.obj (G.obj (L((strictChartProjection (endStrictRingHom k) (localFourierChart k))^*⟦Λ⟧).obj
      (((localFourierTraitKernel ℓ ψ .zeroInfinity).obj (X⟦(-1 : ℤ)⟧)) ⟦(2 : ℤ)⟧)))) := by
  have hκ := isIso_localFourierStrictKernelIso_id ℓ ψ bc K₁
  exact hz.of_iso ((G ⋙ xs).mapIso
    (L((strictChartProjection (endStrictRingHom k) (localFourierChart k))^*⟦Λ⟧).mapIso
        ((shiftFunctor _ (2 : ℤ)).mapIso ((localFourierTraitKernel ℓ ψ .zeroInfinity).mapIso
          ((shiftFunctor _ (-1 : ℤ)).mapIso ε))) ≪≫
      (L((strictChartProjection (endStrictRingHom k) (localFourierChart k))^*⟦Λ⟧).commShiftIso
        (2 : ℤ)).app _ ≪≫ (asIso (localFourierStrictKernelIso ℓ ψ .zeroInfinity bc K₁ (𝟙 _))).symm))

end KernelIso

section Quotient

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ))

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

set_option maxHeartbeats 400000 in
/-- The image of the shifted specialization quotient `q` of the origin restriction of `K`, as it
enters `IsLocalFourierOriginPhase`, under `xs ∘ G ∘ L(pr)^* ∘ [2] ∘ LFTK` is an isomorphism if
these functors are triangulated, the specialization triangle is distinguished, and the composite
functor `xs ∘ G ∘ L(pr)^* ∘ [2] ∘ LFTK ∘ [-1]` vanishes on its first vertex, the pullback of the
closed fibre. -/
theorem isIso_map_map_originQuotient (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (h : IsIso (traitSectionsRestriction Λ (localFourierOriginRestriction ℓ K)))
    (h₀ : IsIso (traitSpecializationExtension Λ (localFourierOriginRestriction ℓ K) h))
    (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero))
    (c : traitSpecializationGenericCone Λ (localFourierOriginRestriction ℓ K) h ≅
      (localFourierInput ℓ V) ⟦(1 : ℤ)⟧)
    {𝒮' 𝒳 : Type*} {_ : Category 𝒮'} {_ : Category 𝒳} [Preadditive 𝒮'] [Preadditive 𝒳]
    [HasZeroObject 𝒮'] [HasZeroObject 𝒳] [HasShift 𝒮' ℤ] [HasShift 𝒳 ℤ]
    [∀ n : ℤ, (shiftFunctor 𝒮' n).Additive] [∀ n : ℤ, (shiftFunctor 𝒳 n).Additive]
    [Pretriangulated 𝒮'] [Pretriangulated 𝒳]
    (G : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart (endStrictRingHom k) (localFourierChart k))) Ab.{u + 1})
      (condensedRingObj Λ (strictChart (endStrictRingHom k) (localFourierChart k)))) ⥤ 𝒮')
    (xs : 𝒮' ⥤ 𝒳) [instG : G.CommShift ℤ] [hG : G.IsTriangulated] [xs.CommShift ℤ]
    [xs.IsTriangulated]
    (htri : traitSpecializationTriangle Λ (localFourierOriginRestriction ℓ K) h h₀ ∈ distTriang _)
    (hz : IsZero (xs.obj (G.obj (L((strictChartProjection (endStrictRingHom k) (localFourierChart k))^*⟦Λ⟧).obj
      (((localFourierTraitKernel ℓ ψ .zeroInfinity).obj
        ((traitClosedPullback Λ (localFourierOriginRestriction ℓ K)) ⟦(-1 : ℤ)⟧)) ⟦(2 : ℤ)⟧))))) :
    IsIso (xs.map (G.map (L((strictChartProjection (endStrictRingHom k) (localFourierChart k))^*⟦Λ⟧).map
      (((localFourierTraitKernel ℓ ψ .zeroInfinity).map
        ((traitSpecializationQuotient Λ (localFourierOriginRestriction ℓ K) h h₀ ≫
            D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).map c.hom) ⟦(-1 : ℤ)⟧' ≫
          ((D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).commShiftIso (1 : ℤ)).hom.app _) ⟦(-1 : ℤ)⟧' ≫
          (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by norm_num)).hom.app _)) ⟦(2 : ℤ)⟧')))) := by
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
  simp only [Functor.map_comp]
  refine isIso_comp_of_isIso (isIso_comp_of_isIso ?_ ?_) (isIso_comp_of_isIso ?_ ?_)
  · exact (isIso_map_shift_mor₂_of_isZero _ _ _ _
      (T := traitSpecializationTriangle Λ (localFourierOriginRestriction ℓ K) h h₀) htri hz)
  · exact (isIso_map_of_isIso _ (isIso_map_of_isIso _ (isIso_map_of_isIso _
      (isIso_map_of_isIso _ (isIso_map_of_isIso _ (isIso_map_of_isIso _ (isIso_map_of_isIso _
        (Iso.isIso_hom _))))))))
  · exact (isIso_map_of_isIso _ (isIso_map_of_isIso _ (isIso_map_of_isIso _
      (isIso_map_of_isIso _ (isIso_map_of_isIso _ (isIso_map_of_isIso _
        (NatIso.hom_app_isIso _ _)))))))
  · exact (isIso_map_of_isIso _ (isIso_map_of_isIso _ (isIso_map_of_isIso _
      (isIso_map_of_isIso _ (isIso_map_of_isIso _ (NatIso.hom_app_isIso _ _))))))

end Quotient

end Langlands.Henniart.Laumon
