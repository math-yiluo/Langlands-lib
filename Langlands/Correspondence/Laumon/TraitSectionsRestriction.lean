import Langlands.Correspondence.Laumon.TraitSpecializationAdjunction
import Langlands.Correspondence.Laumon.EndTraitBoundary
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenClosedTriangle
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ClosedImmersionFullyFaithful

/-!
# The restriction from derived sections to the closed stalk on the origin trait

On the henselian end trait `T` with origin `FourierEnd.zero` over a field `k`, with structural
map `b : T ⟶ Spec k`, rational closed point `i` and generic open immersion `j : η ⟶ T`, the
module `TraitSpecialization` defines the first arrow `Lb^* Li^* K ⟶ K` of the specialization
triangle of Fu (2014), Lemma 4.1, as the adjoint of the inverse of the restriction
`traitSectionsRestriction : Rb_* K ⟶ Li^* K`, so it needs this restriction to be invertible.

This module reduces that invertibility to one vanishing statement,
`TraitLowerShriekSectionsVanishing`: the derived direct image `Rb_*` kills every extension by
zero `Dj_! G` of a complex `G` on the generic point. The reduction uses the open–closed
triangle `Dj_! Lj^* K ⟶ K ⟶ Ri_* Li^* K ⟶` and the invertibility of the counit of
`Li^* ⊣ Ri_*`; it holds for every field `k` and every coefficient ring object `Λ`. This file
does not prove the vanishing statement.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

set_option maxHeartbeats 60000

namespace Langlands.Henniart.Laumon

section Adjunction

variable {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {G : D ⥤ C}
  (adj : F ⊣ G) {P : D ⥤ C} {Q : C ⥤ D} (adj' : P ⊣ Q) (e : ∀ X : C, P.obj (F.obj X) ≅ X)
  (he : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (e Y).inv = (e X).inv ≫ P.map (F.map f))

include he in
/-- For adjunctions `F ⊣ G` and `P ⊣ Q` and a natural identification `e : P F ≅ 𝟭`, the
restriction `G ⟶ P` built from `e⁻¹` and the counit of `F ⊣ G`, followed by the counit of
`P ⊣ Q`, is the conjugate of `e⁻¹` under the composite adjunction `P F ⊣ G Q`, so it is
invertible on the image of `Q`. -/
private theorem isIso_restriction_comp_counit (N : C) :
    IsIso ((e (G.obj (Q.obj N))).inv ≫ P.map (adj.counit.app (Q.obj N)) ≫
      adj'.counit.app N) := by
  let α : 𝟭 C ⟶ F ⋙ P :=
    { app := fun X => (e X).inv
      naturality := fun X Y f => he f }
  have : IsIso α := NatIso.isIso_of_isIso_app α
  have h := NatIso.isIso_app_of_isIso
    (conjugateEquiv (adj.comp adj') Adjunction.id α) N
  rw [conjugateEquiv_apply_app] at h
  simpa [α, Adjunction.comp_counit_app] using h

include he in
/-- A morphism `u : K ⟶ Q N` that `G` and `P` invert, with the counit of `P ⊣ Q` invertible at
`N`, makes the restriction `G K ⟶ P K` built from `e⁻¹` and the counit of `F ⊣ G` invertible. -/
private theorem isIso_restriction_of_isIso_map {K : D} {N : C} (u : K ⟶ Q.obj N)
    (hc : IsIso (adj'.counit.app N)) (hGu : IsIso (G.map u)) (hPu : IsIso (P.map u))
    {ρ : G.obj K ⟶ P.obj K} (hρ : ρ = (e (G.obj K)).inv ≫ P.map (adj.counit.app K)) :
    IsIso ρ := by
  have hN : IsIso ((e (G.obj (Q.obj N))).inv ≫ P.map (adj.counit.app (Q.obj N))) := by
    have h := isIso_restriction_comp_counit adj adj' e he N
    rw [← Category.assoc] at h
    exact IsIso.of_isIso_comp_right _ (adj'.counit.app N)
  have hn : G.map u ≫ ((e (G.obj (Q.obj N))).inv ≫ P.map (adj.counit.app (Q.obj N))) =
      ((e (G.obj K)).inv ≫ P.map (adj.counit.app K)) ≫ P.map u := by
    have hcu : F.map (G.map u) ≫ adj.counit.app (Q.obj N) = adj.counit.app K ≫ u :=
      adj.counit.naturality u
    rw [← Category.assoc, he, Category.assoc, Category.assoc, ← P.map_comp, hcu, P.map_comp]
  subst hρ
  have : IsIso (((e (G.obj K)).inv ≫ P.map (adj.counit.app K)) ≫ P.map u) := by
    rw [← hn]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (P.map u)

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [G.CommShift ℤ] [G.IsTriangulated] [P.CommShift ℤ] [P.IsTriangulated]

include he in
/-- Let `X₁ ⟶ K ⟶ Q P K ⟶` be a distinguished triangle whose second arrow is the unit of
`P ⊣ Q`, with `G` and `P` killing `X₁`. If the counit of `P ⊣ Q` is invertible, the restriction
`G K ⟶ P K` built from `e⁻¹` and the counit of `F ⊣ G` is invertible. -/
private theorem isIso_restriction_of_distTriang [IsIso adj'.counit] {K X₁ : D}
    (f : X₁ ⟶ (𝟭 D).obj K) (δ : (P ⋙ Q).obj K ⟶ X₁⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f (adj'.unit.app K) δ ∈ distTriang D)
    (hG : IsZero (G.obj X₁)) (hP : IsZero (P.obj X₁)) {ρ : G.obj K ⟶ P.obj K}
    (hρ : ρ = (e (G.obj K)).inv ≫ P.map (adj.counit.app K)) : IsIso ρ :=
  isIso_restriction_of_isIso_map adj adj' e he (N := P.obj K) (adj'.unit.app K) inferInstance
    ((Triangle.isZero₁_iff_isIso₂ _ (G.map_distinguished _ hT)).1 hG)
    ((Triangle.isZero₁_iff_isIso₂ _ (P.map_distinguished _ hT)).1 hP) hρ

end Adjunction

variable {k : Type u} [Field k]

local notation "DΛ[" Λ ", " X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))
local notation "T₀" => endTrait k FourierEnd.zero
local notation "η₀" => puncturedEnd k FourierEnd.zero
local notation "j₀" => puncturedEndToTrait k FourierEnd.zero
local notation "i₀" => endClosedPoint k
local notation "b₀" => endTraitBase k

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

variable (k) in
/-- On the origin trait over `k`, the derived direct image `Rb_*` along the structural map
kills the extension by zero `Dj_! G` of every complex `G` on the generic point: derived
sections of `Dj_! G` over the henselian trait vanish. -/
def TraitLowerShriekSectionsVanishing : Prop :=
  ∀ G : DΛ[Λ, η₀], IsZero (R((b₀)_*⟦Λ⟧).obj (D((j₀)_!open⟦Λ⟧).obj G))

/-- The restriction `Rb_* K ⟶ Li^* K` is invertible as soon as the direct image `Rb_*` kills the
extension by zero `Dj_! Lj^* K` of the generic restriction of `K`. -/
theorem isIso_traitSectionsRestriction_of_isZero (K : DΛ[Λ, T₀])
    (hK : IsZero (R((b₀)_*⟦Λ⟧).obj (D((j₀)_!open⟦Λ⟧).obj (L((j₀)^*⟦Λ⟧).obj K)))) :
    IsIso (traitSectionsRestriction Λ K) := by
  have hc : IsCompl (Set.range (i₀).base) (Set.range (j₀).base) :=
    isCompl_endClosedPoint_puncturedEndToTrait k FourierEnd.zero
  have hT := (exists_distTriang_openClosed_derived Λ j₀ i₀ hc K).choose_spec
  have hP := isZero_leftDerivedUpperStar_obj_openImmersionLowerShriek_of_disjoint Λ j₀ i₀
    hc.symm.disjoint (L((j₀)^*⟦Λ⟧).obj K)
  have hcomp := Functor.comp_obj L((j₀)^*⟦Λ⟧) D((j₀)_!open⟦Λ⟧) K
  have hK' : IsZero (R((b₀)_*⟦Λ⟧).obj ((L((j₀)^*⟦Λ⟧) ⋙ D((j₀)_!open⟦Λ⟧)).obj K)) :=
    (congrArg (fun X => IsZero (R((b₀)_*⟦Λ⟧).obj X)) hcomp).mpr hK
  have hP' : IsZero (L((i₀)^*⟦Λ⟧).obj ((L((j₀)^*⟦Λ⟧) ⋙ D((j₀)_!open⟦Λ⟧)).obj K)) :=
    (congrArg (fun X => IsZero (L((i₀)^*⟦Λ⟧).obj X)) hcomp).mpr hP
  exact isIso_restriction_of_distTriang (derivedUpperStarLowerStarAdjunction Λ b₀)
    (derivedUpperStarLowerStarAdjunction Λ i₀) (traitClosedPullbackIso Λ)
    (fun f => traitClosedPullbackIso_inv_naturality Λ f) _ _ hT hK' hP' rfl

/-- If `Rb_*` kills extensions by zero from the generic point, the restriction
`Rb_* K ⟶ Li^* K` is invertible for every complex `K` on the origin trait. -/
theorem isIso_traitSectionsRestriction_of_traitLowerShriekSectionsVanishing
    (hV : TraitLowerShriekSectionsVanishing k Λ) (K : DΛ[Λ, T₀]) :
    IsIso (traitSectionsRestriction Λ K) :=
  isIso_traitSectionsRestriction_of_isZero Λ K (hV (L((j₀)^*⟦Λ⟧).obj K))

end Langlands.Henniart.Laumon
