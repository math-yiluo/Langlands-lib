import Langlands.Correspondence.Laumon.ChartModelConeExchange
import Langlands.Correspondence.Laumon.NearbyCyclesGaloisCoherence
import Langlands.Tactic.ExactOpaque

/-!
# Exchanges along chart endomorphisms intertwine the arithmetic actions

Let `t` be an automorphism of a strict chart, over an endomorphism `g` of the chart `X`, with
induced endomorphisms `s` of the special fibre and `e` of the geometric generic fibre, and let
`σ, σ'` be arithmetic automorphisms acting by `g_σ`, `g_σ'` on the chart, `s_σ`, `s_σ'` on the
special fibre and `e_σ`, `e_σ'` on the geometric generic fibre, with `g_σ' ≫ t = t ≫ g_σ`,
`s_σ' ≫ s = s ≫ s_σ` and `e_σ' ≫ e = e ≫ e_σ` (composition in diagram order). The exchange of the
cone triangles of specialization along `t`, followed by the cone triangle of the identification
`c : Lt^* B^nr ≅ (Lg^* B)^nr`, intertwines the action of `σ` on the third vertex at `B^nr` with the
action of `σ'` on the third vertex at `(Lg^* B)^nr`.

* `leftDerivedUpperStarCompOfEq_inputCoherence`: the two composites
  `L(t ≫ g_σ)^* B^nr ⟶ (Lg^* B)^nr` through the identifications of the inputs agree.
* `genExchange_intertwining`: the intertwining relation on the third vertices of the cone
  triangles of `genUnit`, from two instances of the composition law `genExchange_comp_hom₃` with
  the same composite squares.
* `chartModel_transport_intertwining`: the transported relation on the chosen vanishing-cycles
  triangles, followed by the map of vanishing cycles of a morphism `κ`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open Langlands.DerivedCone
open Langlands.CategoryTheory (FunctorialCone)

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

section Coherence

/-- **Coherence of the input identifications.** For endomorphisms `gν, gσ, gσ'` of `T` with
`gν ≫ π = π ≫ g`, `gσ ≫ π = π`, `gσ' ≫ π = π` and `gσ' ≫ gν = gν ≫ gσ`, the two composites
`L(gν ≫ gσ)^* Lπ^* B ⟶ Lπ^* Lg^* B` built from the composition isomorphisms of derived pullbacks
agree. -/
theorem leftDerivedUpperStarCompOfEq_inputCoherence {T Y : Scheme.{u}} (π : T ⟶ Y)
    {gν gσ gσ' : T ⟶ T} {g : Y ⟶ Y} (hπν : gν ≫ π = π ≫ g) (hπσ : gσ ≫ π = π)
    (hπσ' : gσ' ≫ π = π) (eT : gσ' ≫ gν = gν ≫ gσ)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ Y))) :
    (leftDerivedUpperStarCompOfEq Λ (rfl : gν ≫ gσ = gν ≫ gσ)).hom.app (L((π)^*⟦Λ⟧).obj B) ≫
        L((gν)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ hπσ).inv.app B) ≫
        ((leftDerivedUpperStarCompOfEq Λ hπν).inv.app B ≫
          (leftDerivedUpperStarComp Λ π g).hom.app B) =
      (leftDerivedUpperStarCompOfEq Λ eT).hom.app (L((π)^*⟦Λ⟧).obj B) ≫
        L((gσ')^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ hπν).inv.app B ≫
          (leftDerivedUpperStarComp Λ π g).hom.app B) ≫
        (leftDerivedUpperStarCompOfEq Λ hπσ').inv.app (L((g)^*⟦Λ⟧).obj B) := by
  have h₁ : (gν ≫ gσ) ≫ π = π ≫ g := by rw [Category.assoc, hπσ, hπν]
  have h₂ : gσ' ≫ (π ≫ g) = π ≫ g := by rw [← Category.assoc, hπσ']
  have s₁ := leftDerivedUpperStarCompOfEq_inv_app_assoc Λ (rfl : gν ≫ gσ = gν ≫ gσ) hπσ h₁ hπν B
  have s₂ := leftDerivedUpperStarCompOfEq_inv_app_assoc Λ eT hπν h₁ h₂ B
  have s₃ := leftDerivedUpperStarCompOfEq_hom_app_assoc Λ hπσ' (rfl : π ≫ g = π ≫ g)
    (rfl : π ≫ g = π ≫ g) h₂ B
  have hr : leftDerivedUpperStarCompOfEq Λ (rfl : π ≫ g = π ≫ g) =
      leftDerivedUpperStarComp Λ π g := rfl
  rw [hr] at s₃
  have s₃' : L((gσ')^*⟦Λ⟧).map ((leftDerivedUpperStarComp Λ π g).hom.app B) ≫
      (leftDerivedUpperStarCompOfEq Λ hπσ').inv.app (L((g)^*⟦Λ⟧).obj B) =
      (leftDerivedUpperStarCompOfEq Λ h₂).inv.app B ≫
        (leftDerivedUpperStarComp Λ π g).hom.app B := by
    have e := congrArg (fun m => (leftDerivedUpperStarCompOfEq Λ h₂).inv.app B ≫ m ≫
      (leftDerivedUpperStarCompOfEq Λ hπσ').inv.app (L((g)^*⟦Λ⟧).obj B)) s₃
    simp only [Category.assoc, Iso.hom_inv_id_app, Iso.inv_hom_id_app_assoc] at e
    exact e.symm.trans (congrArg (fun m => (leftDerivedUpperStarCompOfEq Λ h₂).inv.app B ≫ m)
      (Category.comp_id ((leftDerivedUpperStarComp Λ π g).hom.app B)))
  simp only [Functor.map_comp, Category.assoc, s₃', reassoc_of% s₁, reassoc_of% s₂]

end Coherence

section Cone

attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidalStruct

attribute [-instance] CategoryTheory.Mod.instPreadditive

variable {T S G : Scheme.{u}} (i : S ⟶ T) (j : G ⟶ T)
  {gν gσ gσ' : T ⟶ T} {sν sσ sσ' : S ⟶ S} {eν eσ eσ' : G ⟶ G}
  [IsIso gν] [IsIso gσ] [IsIso gσ']

/-- **Intertwining on the cone triangles.** For automorphism data `ν, σ, σ'` of the squares of
`genUnit` (with `gν`, `gσ`, `gσ'` isomorphisms) satisfying `gσ' ≫ gν = gν ≫ gσ`,
`sσ' ≫ sν = sν ≫ sσ` and `eσ' ≫ eν = eν ≫ eσ` (diagram order), and maps `cσ : Lgσ^* P ⟶ P`,
`cν : Lgν^* P ⟶ P'`, `cσ' : Lgσ'^* P' ⟶ P'` whose composites `L(gν ≫ gσ)^* P ⟶ P'` agree (`hc`), the
exchange along `ν` followed by the cone triangle of `cν` intertwines the action `exchangeAct` of `σ`
at `P` with that of `σ'` at `P'`. -/
theorem genExchange_intertwining (sqiν : CommSq i sν gν i) (sqjν : CommSq eν j j gν)
    (sqiσ : CommSq i sσ gσ i) (sqjσ : CommSq eσ j j gσ)
    (sqiσ' : CommSq i sσ' gσ' i) (sqjσ' : CommSq eσ' j j gσ')
    (eT : gσ' ≫ gν = gν ≫ gσ) (eS : sσ' ≫ sν = sν ≫ sσ) (eG : eσ' ≫ eν = eν ≫ eσ)
    (P P' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1})
      (condensedRingObj Λ T)))
    (cσ : L((gσ)^*⟦Λ⟧).obj P ⟶ P) (cν : L((gν)^*⟦Λ⟧).obj P ⟶ P')
    (cσ' : L((gσ')^*⟦Λ⟧).obj P' ⟶ P')
    (hc : (leftDerivedUpperStarCompOfEq Λ (rfl : gν ≫ gσ = gν ≫ gσ)).hom.app P ≫
        L((gν)^*⟦Λ⟧).map cσ ≫ cν =
      (leftDerivedUpperStarCompOfEq Λ eT).hom.app P ≫ L((gσ')^*⟦Λ⟧).map cν ≫ cσ') :
    L((sν)^*⟦Λ⟧).map (FunctorialCone.exchangeAct (derivedConeTriangle (genUnit Λ i j))
        (genExchange Λ i j sqiσ sqjσ) P cσ) ≫
        ((genExchange Λ i j sqiν sqjν).app P).hom₃ ≫
        ((derivedConeTriangle (genUnit Λ i j)).map cν).hom₃ =
      (leftDerivedUpperStarCompOfEq Λ (rfl : sν ≫ sσ = sν ≫ sσ)).inv.app
          ((derivedConeTriangle (genUnit Λ i j)).obj P).obj₃ ≫
        (leftDerivedUpperStarCompOfEq Λ eS).hom.app
          ((derivedConeTriangle (genUnit Λ i j)).obj P).obj₃ ≫
        L((sσ')^*⟦Λ⟧).map (((genExchange Λ i j sqiν sqjν).app P).hom₃ ≫
          ((derivedConeTriangle (genUnit Λ i j)).map cν).hom₃) ≫
        FunctorialCone.exchangeAct (derivedConeTriangle (genUnit Λ i j))
          (genExchange Λ i j sqiσ' sqjσ') P' cσ' := by
  have sqi₃ : CommSq i (sν ≫ sσ) (gν ≫ gσ) i :=
    ⟨by simp only [Category.assoc]; rw [sqiν.w_assoc, sqiσ.w]⟩
  have sqj₃ : CommSq (eν ≫ eσ) j j (gν ≫ gσ) :=
    ⟨by simp only [Category.assoc]; rw [sqjσ.w, sqjν.w_assoc]⟩
  have hnν : L((sν)^*⟦Λ⟧).map ((derivedConeTriangle (genUnit Λ i j)).map cσ).hom₃ ≫
      ((genExchange Λ i j sqiν sqjν).app P).hom₃ =
      ((genExchange Λ i j sqiν sqjν).app (L((gσ)^*⟦Λ⟧).obj P)).hom₃ ≫
        ((derivedConeTriangle (genUnit Λ i j)).map (L((gν)^*⟦Λ⟧).map cσ)).hom₃ :=
    congrArg TriangleMorphism.hom₃ ((genExchange Λ i j sqiν sqjν).naturality cσ)
  have hnσ' : L((sσ')^*⟦Λ⟧).map ((derivedConeTriangle (genUnit Λ i j)).map cν).hom₃ ≫
      ((genExchange Λ i j sqiσ' sqjσ').app P').hom₃ =
      ((genExchange Λ i j sqiσ' sqjσ').app (L((gν)^*⟦Λ⟧).obj P)).hom₃ ≫
        ((derivedConeTriangle (genUnit Λ i j)).map (L((gσ')^*⟦Λ⟧).map cν)).hom₃ :=
    congrArg TriangleMorphism.hom₃ ((genExchange Λ i j sqiσ' sqjσ').naturality cν)
  have hL := genExchange_comp_hom₃ Λ i j sqiν sqiσ sqi₃ sqjν sqjσ sqj₃
    (rfl : gν ≫ gσ = gν ≫ gσ) (rfl : sν ≫ sσ = sν ≫ sσ) (rfl : eν ≫ eσ = eν ≫ eσ) P
  have hR := genExchange_comp_hom₃ Λ i j sqiσ' sqiν sqi₃ sqjσ' sqjν sqj₃ eT eS eG P
  have hL' : L((sν)^*⟦Λ⟧).map ((genExchange Λ i j sqiσ sqjσ).app P).hom₃ ≫
      ((genExchange Λ i j sqiν sqjν).app (L((gσ)^*⟦Λ⟧).obj P)).hom₃ =
      (leftDerivedUpperStarCompOfEq Λ (rfl : sν ≫ sσ = sν ≫ sσ)).inv.app
          ((derivedConeTriangle (genUnit Λ i j)).obj P).obj₃ ≫
        ((genExchange Λ i j sqi₃ sqj₃).app P).hom₃ ≫
        ((derivedConeTriangle (genUnit Λ i j)).map
          ((leftDerivedUpperStarCompOfEq Λ (rfl : gν ≫ gσ = gν ≫ gσ)).hom.app P)).hom₃ := by
    rw [hL, Iso.inv_hom_id_app_assoc]
  have key : ((derivedConeTriangle (genUnit Λ i j)).map
      ((leftDerivedUpperStarCompOfEq Λ (rfl : gν ≫ gσ = gν ≫ gσ)).hom.app P ≫
        L((gν)^*⟦Λ⟧).map cσ ≫ cν)).hom₃ =
      ((derivedConeTriangle (genUnit Λ i j)).map
        ((leftDerivedUpperStarCompOfEq Λ eT).hom.app P ≫ L((gσ')^*⟦Λ⟧).map cν ≫ cσ')).hom₃ := by
    rw [hc]
  simp only [Functor.map_comp, comp_hom₃] at key
  unfold FunctorialCone.exchangeAct
  simp only [Functor.map_comp, Category.assoc, reassoc_of% hnν, reassoc_of% hL', key,
    reassoc_of% hnσ', ← reassoc_of% hR]

end Cone

section Transport

attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidalStruct

attribute [-instance] CategoryTheory.Mod.instPreadditive

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
  (t : (traitNearbyModel ι f).total ⟶ (traitNearbyModel ι f).total)
  (s : strictChartSpecial ι f ⟶ strictChartSpecial ι f)
  (e : (traitNearbyModel ι f).generic ⟶ (traitNearbyModel ι f).generic)
  (hj : e ≫ (traitNearbyModel ι f).j = (traitNearbyModel ι f).j ≫ t)
  (hi : s ≫ (traitNearbyModel ι f).i = (traitNearbyModel ι f).i ≫ t)
  (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})

set_option maxHeartbeats 1000000 in
/-- **Intertwining on the vanishing cycles.** Let `(t, s, e)` be an endomorphism of the chart model
with `t` an isomorphism, and `σ, σ'` arithmetic automorphisms acting by `g_σ`, `g_σ'` on the chart,
`s_σ`, `s_σ'` on the special fibre and `e_σ`, `e_σ'` on the geometric generic fibre, with
`g_σ' ≫ t = t ≫ g_σ`, `s_σ' ≫ s = s ≫ s_σ` and `e_σ' ≫ e = e ≫ e_σ` (diagram order). Let
`c : Lt^* B^nr ≅ B''^nr` be an identification compatible with the identifications of the inputs
(`hc`) and `κ : B'' ⟶ B'`. Then the transported third component of `chartModelConeTriangleHom`
followed by the map of vanishing cycles of `κ` intertwines the transported action of `σ` at `B` with
that of `σ'` at `B'`, through the composition isomorphisms `L(s ≫ s_σ)^* ≅ Ls^* L(s_σ)^*` and
`L(s ≫ s_σ)^* = L(s_σ' ≫ s)^* ≅ L(s_σ')^* Ls^*`. -/
theorem chartModel_transport_intertwining [IsIso t]
    (σ σ' : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (hσ' : (strictRingGalois σ').comp ι = ι)
    (eT : (traitNearbyModelGalois f σ' hσ').total ≫ t = t ≫ (traitNearbyModelGalois f σ hσ).total)
    (eS : strictChartSpecialGalois f σ' hσ' ≫ s = s ≫ strictChartSpecialGalois f σ hσ)
    (eG : (traitNearbyModelGalois f σ' hσ').generic ≫ e =
      e ≫ (traitNearbyModelGalois f σ hσ).generic)
    (B B'' B' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (c : L((t)^*⟦Λ⟧).obj (strictChartPullback Λ ι f B) ≅ strictChartPullback Λ ι f B'')
    (κ : B'' ⟶ B')
    (hc : (leftDerivedUpperStarCompOfEq Λ (rfl : t ≫ (traitNearbyModelGalois f σ hσ).total =
          t ≫ (traitNearbyModelGalois f σ hσ).total)).hom.app (strictChartPullback Λ ι f B) ≫
        L((t)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ
          (strictChartGalois_projection (ι := ι) (f := f) σ hσ)).inv.app B) ≫ c.hom =
      (leftDerivedUpperStarCompOfEq Λ eT).hom.app (strictChartPullback Λ ι f B) ≫
        L(((traitNearbyModelGalois f σ' hσ').total)^*⟦Λ⟧).map c.hom ≫
        (leftDerivedUpperStarCompOfEq Λ
          (strictChartGalois_projection (ι := ι) (f := f) σ' hσ')).inv.app B'') :
    (leftDerivedUpperStarCompOfEq Λ (rfl : s ≫ strictChartSpecialGalois f σ hσ =
          s ≫ strictChartSpecialGalois f σ hσ)).hom.app
          (chartVanishingTriangle Λ f (strictChartPullback Λ ι f B)).obj₃ ≫
        L((s)^*⟦Λ⟧).map ((chartSpecializationCone Λ f h).transportHom
          (chartVanishingTriangle_distinguished Λ f) (chartSpecializationCone Λ f h)
          (chartVanishingTriangle_distinguished Λ f) L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)
          (chartActTriangle Λ f h B σ hσ).hom₃) ≫
        ((chartSpecializationCone Λ f h).transportHom
          (chartVanishingTriangle_distinguished Λ f) (chartSpecializationCone Λ f h)
          (chartVanishingTriangle_distinguished Λ f) L((s)^*⟦Λ⟧)
          (chartModelConeTriangleHom Λ f t s e hj hi h _ _ c).hom₃ ≫
          (chartSpecializationCone Λ f h).transportMap (chartVanishingTriangle_distinguished Λ f)
            (L((strictChartProjection ι f)^*⟦Λ⟧).map κ)) =
      (leftDerivedUpperStarCompOfEq Λ eS).hom.app
          (chartVanishingTriangle Λ f (strictChartPullback Λ ι f B)).obj₃ ≫
        L((strictChartSpecialGalois f σ' hσ')^*⟦Λ⟧).map
          ((chartSpecializationCone Λ f h).transportHom
            (chartVanishingTriangle_distinguished Λ f) (chartSpecializationCone Λ f h)
            (chartVanishingTriangle_distinguished Λ f) L((s)^*⟦Λ⟧)
            (chartModelConeTriangleHom Λ f t s e hj hi h _ _ c).hom₃ ≫
            (chartSpecializationCone Λ f h).transportMap (chartVanishingTriangle_distinguished Λ f)
              (L((strictChartProjection ι f)^*⟦Λ⟧).map κ)) ≫
        (chartSpecializationCone Λ f h).transportHom
          (chartVanishingTriangle_distinguished Λ f) (chartSpecializationCone Λ f h)
          (chartVanishingTriangle_distinguished Λ f) L((strictChartSpecialGalois f σ' hσ')^*⟦Λ⟧)
          (chartActTriangle Λ f h B' σ' hσ').hom₃ := by
  have gi := genExchange_intertwining Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j
    (CommSq.mk hi.symm) (CommSq.mk hj) (traitNearbyModelGalois f σ hσ).commSq_i
    (traitNearbyModelGalois f σ hσ).commSq_j (traitNearbyModelGalois f σ' hσ').commSq_i
    (traitNearbyModelGalois f σ' hσ').commSq_j eT eS eG
    (strictChartPullback Λ ι f B) (strictChartPullback Λ ι f B'')
    ((leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection (ι := ι) (f := f) σ hσ)).inv.app B)
    c.hom
    ((leftDerivedUpperStarCompOfEq Λ
      (strictChartGalois_projection (ι := ι) (f := f) σ' hσ')).inv.app B'') hc
  have nat := chartAct_naturality Λ f κ σ' hσ'
  unfold chartAct at nat
  have hcone : L((s)^*⟦Λ⟧).map (FunctorialCone.exchangeAct
        (derivedConeTriangle (genUnit Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j))
        (genExchange Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j
          (traitNearbyModelGalois f σ hσ).commSq_i (traitNearbyModelGalois f σ hσ).commSq_j)
        (strictChartPullback Λ ι f B)
        ((leftDerivedUpperStarCompOfEq Λ
          (strictChartGalois_projection (ι := ι) (f := f) σ hσ)).inv.app B)) ≫
      ((((genExchange Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j (CommSq.mk hi.symm)
          (CommSq.mk hj)).app (strictChartPullback Λ ι f B)).hom₃ ≫
        ((derivedConeTriangle (genUnit Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j)).map
          c.hom).hom₃) ≫
        ((derivedConeTriangle (genUnit Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j)).map
          (L((strictChartProjection ι f)^*⟦Λ⟧).map κ)).hom₃) =
      ((leftDerivedUpperStarCompOfEq Λ (rfl : s ≫ strictChartSpecialGalois f σ hσ =
          s ≫ strictChartSpecialGalois f σ hσ)).inv ≫ (leftDerivedUpperStarCompOfEq Λ eS).hom).app
          ((derivedConeTriangle (genUnit Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j)).obj
            (strictChartPullback Λ ι f B)).obj₃ ≫
        L((strictChartSpecialGalois f σ' hσ')^*⟦Λ⟧).map
          ((((genExchange Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j (CommSq.mk hi.symm)
            (CommSq.mk hj)).app (strictChartPullback Λ ι f B)).hom₃ ≫
          ((derivedConeTriangle (genUnit Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j)).map
            c.hom).hom₃) ≫
          ((derivedConeTriangle (genUnit Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j)).map
            (L((strictChartProjection ι f)^*⟦Λ⟧).map κ)).hom₃) ≫
        FunctorialCone.exchangeAct
          (derivedConeTriangle (genUnit Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j))
          (genExchange Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j
            (traitNearbyModelGalois f σ' hσ').commSq_i (traitNearbyModelGalois f σ' hσ').commSq_j)
          (strictChartPullback Λ ι f B')
          ((leftDerivedUpperStarCompOfEq Λ
            (strictChartGalois_projection (ι := ι) (f := f) σ' hσ')).inv.app B') := by
    simp only [Functor.map_comp, Category.assoc, NatTrans.comp_app, reassoc_of% gi, ← nat]
  have res := (chartSpecializationCone Λ f h).map_transportHom_comp_transportHom_comp_transportMap
    (chartVanishingTriangle_distinguished Λ f) (chartSpecializationCone Λ f h)
    (chartVanishingTriangle_distinguished Λ f) L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)
    L((s)^*⟦Λ⟧) L((strictChartSpecialGalois f σ' hσ')^*⟦Λ⟧)
    ((leftDerivedUpperStarCompOfEq Λ (rfl : s ≫ strictChartSpecialGalois f σ hσ =
      s ≫ strictChartSpecialGalois f σ hσ)).inv ≫ (leftDerivedUpperStarCompOfEq Λ eS).hom)
    (chartActTriangle Λ f h B σ hσ).hom₃ (chartModelConeTriangleHom Λ f t s e hj hi h _ _ c).hom₃
    (L((strictChartProjection ι f)^*⟦Λ⟧).map κ) (chartActTriangle Λ f h B' σ' hσ').hom₃
    (by
      rw [chartActTriangle_hom₃, chartActTriangle_hom₃, chartModelConeTriangleHom_hom₃ Λ f t s e hj hi h
        (strictChartPullback Λ ι f B) (strictChartPullback Λ ι f B'') c]
      exact hcone)
  refine (congrArg (fun m => (leftDerivedUpperStarCompOfEq Λ
    (rfl : s ≫ strictChartSpecialGalois f σ hσ = s ≫ strictChartSpecialGalois f σ hσ)).hom.app
      (chartVanishingTriangle Λ f (strictChartPullback Λ ι f B)).obj₃ ≫ m) res).trans ?_
  simp only [NatTrans.comp_app, Category.assoc]
  exact Iso.hom_inv_id_app_assoc (leftDerivedUpperStarCompOfEq Λ
    (rfl : s ≫ strictChartSpecialGalois f σ hσ = s ≫ strictChartSpecialGalois f σ hσ))
    (chartVanishingTriangle Λ f (strictChartPullback Λ ι f B)).obj₃ _

end Transport

section Maps

attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
  (t : (traitNearbyModel ι f).total ⟶ (traitNearbyModel ι f).total)
  (s : strictChartSpecial ι f ⟶ strictChartSpecial ι f)
  (e : (traitNearbyModel ι f).generic ⟶ (traitNearbyModel ι f).generic)
  (hj : e ≫ (traitNearbyModel ι f).j = (traitNearbyModel ι f).j ≫ t)
  (hi : s ≫ (traitNearbyModel ι f).i = (traitNearbyModel ι f).i ≫ t)
  (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})

set_option maxHeartbeats 400000 in
/-- **Intertwining on the vanishing cycles, with named maps.** `chartModel_transport_intertwining`
for maps `a`, `a'`, `T₃`, `m` of vanishing cycles equal to the transported actions of `σ` at `B`
and of `σ'` at `B'`, the transported third component of `chartModelConeTriangleHom` and the
transported map of `κ`: the composite `T₃ ≫ m` intertwines `a` with `a'`. -/
theorem chartModel_vanishing_intertwining [IsIso t]
    (σ σ' : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (hσ' : (strictRingGalois σ').comp ι = ι)
    (eT : (traitNearbyModelGalois f σ' hσ').total ≫ t = t ≫ (traitNearbyModelGalois f σ hσ).total)
    (eS : strictChartSpecialGalois f σ' hσ' ≫ s = s ≫ strictChartSpecialGalois f σ hσ)
    (eG : (traitNearbyModelGalois f σ' hσ').generic ≫ e =
      e ≫ (traitNearbyModelGalois f σ hσ).generic)
    (B B'' B' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (c : L((t)^*⟦Λ⟧).obj (strictChartPullback Λ ι f B) ≅ strictChartPullback Λ ι f B'')
    (κ : B'' ⟶ B')
    (hc : (leftDerivedUpperStarCompOfEq Λ (rfl : t ≫ (traitNearbyModelGalois f σ hσ).total =
          t ≫ (traitNearbyModelGalois f σ hσ).total)).hom.app (strictChartPullback Λ ι f B) ≫
        L((t)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ
          (strictChartGalois_projection (ι := ι) (f := f) σ hσ)).inv.app B) ≫ c.hom =
      (leftDerivedUpperStarCompOfEq Λ eT).hom.app (strictChartPullback Λ ι f B) ≫
        L(((traitNearbyModelGalois f σ' hσ').total)^*⟦Λ⟧).map c.hom ≫
        (leftDerivedUpperStarCompOfEq Λ
          (strictChartGalois_projection (ι := ι) (f := f) σ' hσ')).inv.app B'')
    (a : L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj (vanishingCycles Λ (ι := ι) f B) ⟶
      vanishingCycles Λ (ι := ι) f B)
    (ha : a = (chartSpecializationCone Λ f h).transportHom
      (chartVanishingTriangle_distinguished Λ f) (chartSpecializationCone Λ f h)
      (chartVanishingTriangle_distinguished Λ f) L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)
      (chartActTriangle Λ f h B σ hσ).hom₃)
    (a' : L((strictChartSpecialGalois f σ' hσ')^*⟦Λ⟧).obj (vanishingCycles Λ (ι := ι) f B') ⟶
      vanishingCycles Λ (ι := ι) f B')
    (ha' : a' = (chartSpecializationCone Λ f h).transportHom
      (chartVanishingTriangle_distinguished Λ f) (chartSpecializationCone Λ f h)
      (chartVanishingTriangle_distinguished Λ f) L((strictChartSpecialGalois f σ' hσ')^*⟦Λ⟧)
      (chartActTriangle Λ f h B' σ' hσ').hom₃)
    (T₃ : L((s)^*⟦Λ⟧).obj (vanishingCycles Λ (ι := ι) f B) ⟶ vanishingCycles Λ (ι := ι) f B'')
    (h₃ : T₃ = (chartSpecializationCone Λ f h).transportHom
      (chartVanishingTriangle_distinguished Λ f) (chartSpecializationCone Λ f h)
      (chartVanishingTriangle_distinguished Λ f) L((s)^*⟦Λ⟧)
      (chartModelConeTriangleHom Λ f t s e hj hi h (strictChartPullback Λ ι f B)
        (strictChartPullback Λ ι f B'') c).hom₃)
    (m : vanishingCycles Λ (ι := ι) f B'' ⟶ vanishingCycles Λ (ι := ι) f B')
    (hm : m = (chartSpecializationCone Λ f h).transportMap
      (chartVanishingTriangle_distinguished Λ f) (L((strictChartProjection ι f)^*⟦Λ⟧).map κ)) :
    (leftDerivedUpperStarCompOfEq Λ (rfl : s ≫ strictChartSpecialGalois f σ hσ =
          s ≫ strictChartSpecialGalois f σ hσ)).hom.app (vanishingCycles Λ (ι := ι) f B) ≫
        L((s)^*⟦Λ⟧).map a ≫ (T₃ ≫ m) =
      (leftDerivedUpperStarCompOfEq Λ eS).hom.app (vanishingCycles Λ (ι := ι) f B) ≫
        L((strictChartSpecialGalois f σ' hσ')^*⟦Λ⟧).map (T₃ ≫ m) ≫ a' := by
  subst ha ha' h₃ hm
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq]
    chartModel_transport_intertwining Λ f t s e hj hi h σ σ' hσ hσ' eT eS eG B B'' B' c κ hc

end Maps

end Langlands.Henniart.Laumon
