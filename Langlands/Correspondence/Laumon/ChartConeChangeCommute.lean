import Langlands.Correspondence.Laumon.ChartConeChange
import Langlands.CategoryTheory.FunctorialConeExchangeChange
import Langlands.Correspondence.Laumon.NearbyCyclesGaloisCoherence

/-!
# Commuting automorphisms and changes of chart on specialization cones
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidalStruct

attribute [-instance] CategoryTheory.Mod.instPreadditive

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

open Langlands.DerivedCone

open Langlands.CategoryTheory (FunctorialCone)

/-- The pasting step of `leftDerivedUpperStarCompOfEq_pullbackSquareComparison_coherence`, for
an endofunctor `F` and morphisms in place of the composition isomorphisms. -/
theorem comp_map_comp_eq_comp_comp_aux {C : Type*} {_ : Category C} (F : C ⥤ C)
    {A P Q R P₀ : C} (e : A ⟶ F.obj P) (v : P ⟶ Q) (w : Q ⟶ R) (c : P ⟶ R) (hc : c = v ≫ w)
    (r₁ : A ⟶ P₀) (r₂ : P₀ ⟶ P) (y : A ⟶ Q) (hi : F.obj Q ⟶ Q) (hh : Q ⟶ F.obj Q)
    (ki : F.obj R ⟶ R) (kh : R ⟶ F.obj R) (hR : r₁ ≫ r₂ ≫ v = y)
    (hL : e ≫ F.map v ≫ hi = y) (hK : w ≫ kh = hh ≫ F.map w) (hih : hi ≫ hh = 𝟙 _)
    (hk : kh ≫ ki = 𝟙 _) :
    e ≫ F.map c ≫ ki = r₁ ≫ r₂ ≫ c := by
  subst hc
  have hw : hi ≫ w = F.map w ≫ ki :=
    calc hi ≫ w = hi ≫ w ≫ kh ≫ ki := by rw [hk, Category.comp_id]
      _ = hi ≫ hh ≫ F.map w ≫ ki := by rw [reassoc_of% hK]
      _ = F.map w ≫ ki := by rw [reassoc_of% hih]
  calc e ≫ F.map (v ≫ w) ≫ ki = (e ≫ F.map v ≫ hi) ≫ w := by
        rw [Category.assoc, Category.assoc, hw, Functor.map_comp, Category.assoc]
    _ = r₁ ≫ r₂ ≫ v ≫ w := by rw [hL, ← hR]; simp only [Category.assoc]
variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

section Coherence

/-- Coherence of the identifications of inputs around a square of base change `p₁ ≫ bX = bT ≫ p₀`
with endomorphisms `s₀`, `s₁` over the identity of `X₀`, `X₁` and `s₁ ≫ bT = bT ≫ s₀ = g`: the
two composite identifications `L(g)^* L(p₀)^* B ⟶ L(p₁)^* L(bX)^* B` agree. -/
theorem leftDerivedUpperStarCompOfEq_pullbackSquareComparison_coherence
    {W₀ W₁ X₀ X₁ : Scheme.{u}} {bT g : W₁ ⟶ W₀} {s₀ : W₀ ⟶ W₀} {s₁ : W₁ ⟶ W₁}
    {p₀ : W₀ ⟶ X₀} {p₁ : W₁ ⟶ X₁} {bX : X₁ ⟶ X₀}
    (e₁ : s₁ ≫ bT = g) (e₂ : bT ≫ s₀ = g) (h₀ : s₀ ≫ p₀ = p₀) (h₁ : s₁ ≫ p₁ = p₁)
    (sq : CommSq p₁ bT bX p₀)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X₀) Ab.{u + 1})
      (condensedRingObj Λ X₀))) :
    (leftDerivedUpperStarCompOfEq Λ e₁).hom.app (L((p₀)^*⟦Λ⟧).obj B) ≫
        L((s₁)^*⟦Λ⟧).map ((pullbackSquareComparison Λ sq).hom.app B) ≫
        (leftDerivedUpperStarCompOfEq Λ h₁).inv.app (L((bX)^*⟦Λ⟧).obj B) =
      (leftDerivedUpperStarCompOfEq Λ e₂).hom.app (L((p₀)^*⟦Λ⟧).obj B) ≫
        L((bT)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ h₀).inv.app B) ≫
        (pullbackSquareComparison Λ sq).hom.app B := by
  have hv : bT ≫ p₀ = bT ≫ p₀ := rfl
  have hw : p₁ ≫ bX = bT ≫ p₀ := sq.w
  have hgv : g ≫ p₀ = bT ≫ p₀ := by rw [← e₂, Category.assoc, h₀]
  have hsv : s₁ ≫ bT ≫ p₀ = bT ≫ p₀ := by rw [← hw, ← Category.assoc, h₁]
  have hpsc : (pullbackSquareComparison Λ sq).hom.app B =
      (leftDerivedUpperStarCompOfEq Λ hv).inv.app B ≫
        (leftDerivedUpperStarCompOfEq Λ hw).hom.app B := by
    rw [pullbackSquareComparison_hom_app, leftDerivedUpperStarCompOfEq_hom_app_eq Λ hw]
    rfl
  exact comp_map_comp_eq_comp_comp_aux L((s₁)^*⟦Λ⟧) _ _ _ _ hpsc _ _ _ _ _ _ _
    (leftDerivedUpperStarCompOfEq_inv_app_assoc Λ e₂ h₀ hgv hv B)
    (leftDerivedUpperStarCompOfEq_inv_app_assoc Λ e₁ hv hgv hsv B)
    (leftDerivedUpperStarCompOfEq_hom_app_assoc Λ h₁ hw hw hsv B)
    (Iso.inv_hom_id_app _ _) (Iso.hom_inv_id_app _ _)

end Coherence

section Commute

variable {T₀ S₀ G₀ T₁ S₁ G₁ X₀ X₁ : Scheme.{u}} (i₀ : S₀ ⟶ T₀) (j₀ : G₀ ⟶ T₀) (i₁ : S₁ ⟶ T₁)
  (j₁ : G₁ ⟶ T₁)

/-- **Automorphisms of two charts commuting with a change of chart**, for arbitrary inputs. Let
`(bT, bS, bG)` map the squares of the chart `(i₁, j₁)` to those of `(i₀, j₀)`, let
`(aTᵢ, aSᵢ, aGᵢ)` be maps of the squares of the chart `(iᵢ, jᵢ)` to themselves with
`a₁ ≫ b = b ≫ a₀ = g`, and let `B₀`, `B₁` be inputs on the two total spaces with input maps
`u₀ : L(aT₀)^* B₀ ⟶ B₀`, `u₁ : L(aT₁)^* B₁ ⟶ B₁` and `v : L(bT)^* B₀ ⟶ B₁` whose two composites
`L(gT)^* B₀ ⟶ B₁` agree. Then the map of third vertices of the change of chart at `(B₀, v)`
intertwines the maps of third vertices of the two automorphisms at `(B₀, u₀)` and `(B₁, u₁)`, up
to the identifications of `L(gS)^*`. -/
theorem exchangeAct₂_chartChangeExchange_comm_of_coherence
    {bT : T₁ ⟶ T₀} {bS : S₁ ⟶ S₀} {bG : G₁ ⟶ G₀} {aT₀ : T₀ ⟶ T₀} {aS₀ : S₀ ⟶ S₀}
    {aG₀ : G₀ ⟶ G₀} {aT₁ : T₁ ⟶ T₁} {aS₁ : S₁ ⟶ S₁} {aG₁ : G₁ ⟶ G₁} {gT : T₁ ⟶ T₀}
    {gS : S₁ ⟶ S₀} {gG : G₁ ⟶ G₀} [IsIso bT] [IsIso aT₀] [IsIso aT₁] [IsIso gT]
    (sqi : CommSq i₁ bS bT i₀) (sqj : CommSq bG j₁ j₀ bT) (sqi₀ : CommSq i₀ aS₀ aT₀ i₀)
    (sqj₀ : CommSq aG₀ j₀ j₀ aT₀) (sqi₁ : CommSq i₁ aS₁ aT₁ i₁) (sqj₁ : CommSq aG₁ j₁ j₁ aT₁)
    (sqi₂ : CommSq i₁ gS gT i₀) (sqj₂ : CommSq gG j₁ j₀ gT)
    (eT₁ : aT₁ ≫ bT = gT) (eT₀ : bT ≫ aT₀ = gT) (eS₁ : aS₁ ≫ bS = gS) (eS₀ : bS ≫ aS₀ = gS)
    (eG₁ : aG₁ ≫ bG = gG) (eG₀ : bG ≫ aG₀ = gG)
    (B₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology T₀) Ab.{u + 1})
      (condensedRingObj Λ T₀)))
    (B₁ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology T₁) Ab.{u + 1})
      (condensedRingObj Λ T₁)))
    (u₀ : L((aT₀)^*⟦Λ⟧).obj B₀ ⟶ B₀) (v : L((bT)^*⟦Λ⟧).obj B₀ ⟶ B₁)
    (u₁ : L((aT₁)^*⟦Λ⟧).obj B₁ ⟶ B₁)
    (hcoh : (leftDerivedUpperStarCompOfEq Λ eT₁).hom.app B₀ ≫ L((aT₁)^*⟦Λ⟧).map v ≫ u₁ =
      (leftDerivedUpperStarCompOfEq Λ eT₀).hom.app B₀ ≫ L((bT)^*⟦Λ⟧).map u₀ ≫ v) :
    (leftDerivedUpperStarCompOfEq Λ eS₀).hom.app
        ((derivedConeTriangle (genUnit Λ i₀ j₀)).obj B₀).obj₃ ≫
      L((bS)^*⟦Λ⟧).map (FunctorialCone.exchangeAct₂ (derivedConeTriangle (genUnit Λ i₀ j₀))
        (derivedConeTriangle (genUnit Λ i₀ j₀)) (chartChangeExchange Λ i₀ j₀ i₀ j₀ sqi₀ sqj₀)
        B₀ u₀) ≫
      FunctorialCone.exchangeAct₂ (derivedConeTriangle (genUnit Λ i₀ j₀))
        (derivedConeTriangle (genUnit Λ i₁ j₁)) (chartChangeExchange Λ i₀ j₀ i₁ j₁ sqi sqj) B₀ v =
    (leftDerivedUpperStarCompOfEq Λ eS₁).hom.app
        ((derivedConeTriangle (genUnit Λ i₀ j₀)).obj B₀).obj₃ ≫
      L((aS₁)^*⟦Λ⟧).map (FunctorialCone.exchangeAct₂ (derivedConeTriangle (genUnit Λ i₀ j₀))
        (derivedConeTriangle (genUnit Λ i₁ j₁)) (chartChangeExchange Λ i₀ j₀ i₁ j₁ sqi sqj)
        B₀ v) ≫
      FunctorialCone.exchangeAct₂ (derivedConeTriangle (genUnit Λ i₁ j₁))
        (derivedConeTriangle (genUnit Λ i₁ j₁)) (chartChangeExchange Λ i₁ j₁ i₁ j₁ sqi₁ sqj₁)
        B₁ u₁ := by
  have p₁' := FunctorialCone.exchangeAct₂_comp (derivedConeTriangle (genUnit Λ i₀ j₀))
    (derivedConeTriangle (genUnit Λ i₁ j₁)) (derivedConeTriangle (genUnit Λ i₁ j₁))
    (chartChangeExchange Λ i₀ j₀ i₁ j₁ sqi sqj) (chartChangeExchange Λ i₁ j₁ i₁ j₁ sqi₁ sqj₁)
    (chartChangeExchange Λ i₀ j₀ i₁ j₁ sqi₂ sqj₂) (leftDerivedUpperStarCompOfEq Λ eS₁).hom
    (leftDerivedUpperStarCompOfEq Λ eT₁).hom B₀ v u₁ _
    (chartChangeExchange_comp_hom₃ Λ i₀ j₀ i₁ j₁ i₁ j₁ sqi₁ sqi sqi₂ sqj₁ sqj sqj₂ eT₁ eS₁ eG₁
      B₀) rfl
  have p₂' := FunctorialCone.exchangeAct₂_comp (derivedConeTriangle (genUnit Λ i₀ j₀))
    (derivedConeTriangle (genUnit Λ i₀ j₀)) (derivedConeTriangle (genUnit Λ i₁ j₁))
    (chartChangeExchange Λ i₀ j₀ i₀ j₀ sqi₀ sqj₀) (chartChangeExchange Λ i₀ j₀ i₁ j₁ sqi sqj)
    (chartChangeExchange Λ i₀ j₀ i₁ j₁ sqi₂ sqj₂) (leftDerivedUpperStarCompOfEq Λ eS₀).hom
    (leftDerivedUpperStarCompOfEq Λ eT₀).hom B₀ u₀ v _
    (chartChangeExchange_comp_hom₃ Λ i₀ j₀ i₀ j₀ i₁ j₁ sqi sqi₀ sqi₂ sqj sqj₀ sqj₂ eT₀ eS₀ eG₀
      B₀) hcoh.symm
  exact p₂'.symm.trans p₁'

/-- **Automorphisms of two charts commuting with a change of chart** act compatibly on the third
vertices of the cone triangles. Let `(bT, bS, bG)` map the squares of the chart `(i₁, j₁)` to
those of `(i₀, j₀)`, let `(aTᵢ, aSᵢ, aGᵢ)` be maps of the squares of the chart `(iᵢ, jᵢ)` to
themselves with `a₁ ≫ b = b ≫ a₀ = g`, and let the inputs come from `X₀` and `X₁` through
`pᵢ : Tᵢ ⟶ Xᵢ` with `aTᵢ ≫ pᵢ = pᵢ` and a square `p₁ ≫ bX = bT ≫ p₀`. Then the map of third
vertices `β` of the change of chart at `L(p₀)^* B`, followed by the pullback comparison of the
square, intertwines the actions of `a₀` and `a₁`, up to the identifications of `L(gS)^*`. -/
theorem exchangeAct₂_chartChangeExchange_comm
    {bT : T₁ ⟶ T₀} {bS : S₁ ⟶ S₀} {bG : G₁ ⟶ G₀} {aT₀ : T₀ ⟶ T₀} {aS₀ : S₀ ⟶ S₀}
    {aG₀ : G₀ ⟶ G₀} {aT₁ : T₁ ⟶ T₁} {aS₁ : S₁ ⟶ S₁} {aG₁ : G₁ ⟶ G₁} {gT : T₁ ⟶ T₀}
    {gS : S₁ ⟶ S₀} {gG : G₁ ⟶ G₀} [IsIso bT] [IsIso aT₀] [IsIso aT₁] [IsIso gT]
    (sqi : CommSq i₁ bS bT i₀) (sqj : CommSq bG j₁ j₀ bT) (sqi₀ : CommSq i₀ aS₀ aT₀ i₀)
    (sqj₀ : CommSq aG₀ j₀ j₀ aT₀) (sqi₁ : CommSq i₁ aS₁ aT₁ i₁) (sqj₁ : CommSq aG₁ j₁ j₁ aT₁)
    (sqi₂ : CommSq i₁ gS gT i₀) (sqj₂ : CommSq gG j₁ j₀ gT)
    (eT₁ : aT₁ ≫ bT = gT) (eT₀ : bT ≫ aT₀ = gT) (eS₁ : aS₁ ≫ bS = gS) (eS₀ : bS ≫ aS₀ = gS)
    (eG₁ : aG₁ ≫ bG = gG) (eG₀ : bG ≫ aG₀ = gG)
    {p₀ : T₀ ⟶ X₀} {p₁ : T₁ ⟶ X₁} {bX : X₁ ⟶ X₀} (sq : CommSq p₁ bT bX p₀)
    (hp₀ : aT₀ ≫ p₀ = p₀) (hp₁ : aT₁ ≫ p₁ = p₁)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X₀) Ab.{u + 1})
      (condensedRingObj Λ X₀))) :
    (leftDerivedUpperStarCompOfEq Λ eS₀).hom.app
        ((derivedConeTriangle (genUnit Λ i₀ j₀)).obj (L((p₀)^*⟦Λ⟧).obj B)).obj₃ ≫
      L((bS)^*⟦Λ⟧).map (FunctorialCone.exchangeAct₂ (derivedConeTriangle (genUnit Λ i₀ j₀))
        (derivedConeTriangle (genUnit Λ i₀ j₀)) (chartChangeExchange Λ i₀ j₀ i₀ j₀ sqi₀ sqj₀)
        (L((p₀)^*⟦Λ⟧).obj B) ((leftDerivedUpperStarCompOfEq Λ hp₀).inv.app B)) ≫
      FunctorialCone.exchangeAct₂ (derivedConeTriangle (genUnit Λ i₀ j₀))
        (derivedConeTriangle (genUnit Λ i₁ j₁)) (chartChangeExchange Λ i₀ j₀ i₁ j₁ sqi sqj)
        (L((p₀)^*⟦Λ⟧).obj B) ((pullbackSquareComparison Λ sq).hom.app B) =
    (leftDerivedUpperStarCompOfEq Λ eS₁).hom.app
        ((derivedConeTriangle (genUnit Λ i₀ j₀)).obj (L((p₀)^*⟦Λ⟧).obj B)).obj₃ ≫
      L((aS₁)^*⟦Λ⟧).map (FunctorialCone.exchangeAct₂ (derivedConeTriangle (genUnit Λ i₀ j₀))
        (derivedConeTriangle (genUnit Λ i₁ j₁)) (chartChangeExchange Λ i₀ j₀ i₁ j₁ sqi sqj)
        (L((p₀)^*⟦Λ⟧).obj B) ((pullbackSquareComparison Λ sq).hom.app B)) ≫
      FunctorialCone.exchangeAct₂ (derivedConeTriangle (genUnit Λ i₁ j₁))
        (derivedConeTriangle (genUnit Λ i₁ j₁)) (chartChangeExchange Λ i₁ j₁ i₁ j₁ sqi₁ sqj₁)
        (L((p₁)^*⟦Λ⟧).obj (L((bX)^*⟦Λ⟧).obj B))
        ((leftDerivedUpperStarCompOfEq Λ hp₁).inv.app (L((bX)^*⟦Λ⟧).obj B)) := by
  exact exchangeAct₂_chartChangeExchange_comm_of_coherence Λ i₀ j₀ i₁ j₁ sqi sqj sqi₀ sqj₀ sqi₁
    sqj₁ sqi₂ sqj₂ eT₁ eT₀ eS₁ eS₀ eG₁ eG₀ (L((p₀)^*⟦Λ⟧).obj B)
    (L((p₁)^*⟦Λ⟧).obj (L((bX)^*⟦Λ⟧).obj B)) ((leftDerivedUpperStarCompOfEq Λ hp₀).inv.app B)
    ((pullbackSquareComparison Λ sq).hom.app B)
    ((leftDerivedUpperStarCompOfEq Λ hp₁).inv.app (L((bX)^*⟦Λ⟧).obj B))
    (leftDerivedUpperStarCompOfEq_pullbackSquareComparison_coherence Λ eT₁ eT₀ hp₀ hp₁ sq B)

end Commute

end Langlands.Henniart.Laumon
