import Langlands.Correspondence.Laumon.ChartBaseChangeStalks
import Langlands.Correspondence.Laumon.ChartConeChangeCommute

/-!
# Equivariance of the base change of vanishing cycles of two strict charts
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

open Langlands.CategoryTheory (FunctorialCone)

section Adjunction

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} {_ : Category.{v₁} C} {D : Type u₂} {_ : Category.{v₂} D}
  {E : Type u₃} {_ : Category.{v₃} E}

/-- For an adjunction `F ⊣ G`, an endofunctor `T` of `D` and `ε : F ⟶ F ⋙ T`, the adjoint of
`ε ≫ T(counit) ≫ tr` for a map `tr : T M ⟶ M` is natural in `(M, tr)`: a map `φ : M ⟶ M'` with
`tr ≫ φ = T(φ) ≫ tr'` intertwines the adjoints, also after a functor `Γ`. -/
theorem map_homEquiv_comp_map_eq {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {T : D ⥤ D}
    (ε : F ⟶ F ⋙ T) (Γ : C ⥤ E) {M M' : D} (φ : M ⟶ M') (tr : T.obj M ⟶ M)
    (tr' : T.obj M' ⟶ M') (h : tr ≫ φ = T.map φ ≫ tr') :
    Γ.map (adj.homEquiv _ _ (ε.app (G.obj M) ≫ T.map (adj.counit.app M) ≫ tr)) ≫
        Γ.map (G.map φ) =
      Γ.map (G.map φ) ≫
        Γ.map (adj.homEquiv _ _ (ε.app (G.obj M') ≫ T.map (adj.counit.app M') ≫ tr')) := by
  rw [← Γ.map_comp, ← Γ.map_comp, ← Adjunction.homEquiv_naturality_right,
    ← Adjunction.homEquiv_naturality_left]
  congr 2
  have h1 : F.map (G.map φ) ≫ ε.app (G.obj M') = ε.app (G.obj M) ≫ T.map (F.map (G.map φ)) :=
    ε.naturality (G.map φ)
  have h2 : F.map (G.map φ) ≫ adj.counit.app M' = adj.counit.app M ≫ φ :=
    adj.counit.naturality φ
  rw [reassoc_of% h1, ← T.map_comp_assoc, h2, T.map_comp_assoc, ← h]
  simp only [Category.assoc]

end Adjunction

section Transport

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {P : Type u₁} {_ : Category.{v₁} P} {S₀ : Type u₂} {_ : Category.{v₂} S₀}
  {S₁ : Type u₃} {_ : Category.{v₃} S₁}

/-- Transport of an action along a change of point: an abstract pasting lemma. The functors stand
for the derived pullbacks along `t : Pt ⟶ Pt`, `xᵢ : Pt ⟶ Sᵢ`, `sᵢ : Sᵢ ⟶ Sᵢ`, `b : S₁ ⟶ S₀`,
`c = s₁ ≫ b = b ≫ s₀`, `wᵢ = t ≫ xᵢ = xᵢ ≫ sᵢ`, and the isomorphisms for the composition
isomorphisms; `A1`, `A2`, `A3` are associativity constraints. If `β ≫ m` intertwines the
actions `a₀` and `a₁` up to the identifications of `L(c)^*`, then `χ ≫ X₁(β) ≫ X₁(m)`
intertwines the transported actions `τᵢ⁻¹ ≫ σᵢ ≫ Xᵢ(aᵢ)`. -/
theorem transport_comp_eq_map_comp_transport_aux {X₀ : S₀ ⥤ P} {X₁ : S₁ ⥤ P} {Tt : P ⥤ P}
    {Bf : S₀ ⥤ S₁} {S₀f : S₀ ⥤ S₀} {S₁f : S₁ ⥤ S₁} {W₀ : S₀ ⥤ P} {W₁ : S₁ ⥤ P} {Cf : S₀ ⥤ S₁}
    (τ₀ : W₀ ≅ X₀ ⋙ Tt) (τ₁ : W₁ ≅ X₁ ⋙ Tt) (σ₀ : W₀ ≅ S₀f ⋙ X₀) (σ₁ : W₁ ≅ S₁f ⋙ X₁)
    (χ : X₀ ≅ Bf ⋙ X₁) (κ₀ : Cf ≅ S₀f ⋙ Bf) (κ₁ : Cf ≅ Bf ⋙ S₁f) (ω : W₀ ≅ Bf ⋙ W₁)
    (ξ : W₀ ≅ Cf ⋙ X₁) {M₀ : S₀} {N M₁ : S₁} {P₀ P₁ : P} (a₀ : S₀f.obj M₀ ⟶ M₀) (a₁ : S₁f.obj M₁ ⟶ M₁)
    (β : Bf.obj M₀ ⟶ N) (m : N ⟶ M₁)
    (q₀ : W₀.obj M₀ ⟶ P₀) (k₀ : P₀ ⟶ X₀.obj (S₀f.obj M₀))
    (hq₀ : σ₀.hom.app M₀ = q₀ ≫ k₀)
    (q₁ : W₁.obj M₁ ⟶ P₁) (k₁ : P₁ ⟶ X₁.obj (S₁f.obj M₁))
    (hq₁ : σ₁.hom.app M₁ = q₁ ≫ k₁)
    (A1 : σ₀.hom.app M₀ ≫ χ.hom.app (S₀f.obj M₀) = ξ.hom.app M₀ ≫ X₁.map (κ₀.hom.app M₀))
    (A2 : ω.hom.app M₀ ≫ σ₁.hom.app (Bf.obj M₀) = ξ.hom.app M₀ ≫ X₁.map (κ₁.hom.app M₀))
    (A3 : ω.hom.app M₀ ≫ τ₁.hom.app (Bf.obj M₀) = τ₀.hom.app M₀ ≫ Tt.map (χ.hom.app M₀))
    (H : κ₀.hom.app M₀ ≫ Bf.map a₀ ≫ β ≫ m = κ₁.hom.app M₀ ≫ S₁f.map (β ≫ m) ≫ a₁) :
    (τ₀.inv.app M₀ ≫ q₀ ≫ k₀ ≫ X₀.map a₀) ≫ ((χ.hom.app M₀ ≫ X₁.map β) ≫ X₁.map m) =
      Tt.map ((χ.hom.app M₀ ≫ X₁.map β) ≫ X₁.map m) ≫
        (τ₁.inv.app M₁ ≫ q₁ ≫ k₁ ≫ X₁.map a₁) := by
  have e3 : Tt.map (χ.hom.app M₀) ≫ τ₁.inv.app (Bf.obj M₀) = τ₀.inv.app M₀ ≫ ω.hom.app M₀ := by
    rw [← cancel_epi (τ₀.hom.app M₀), ← reassoc_of% A3]
    simp
  have nχ : X₀.map a₀ ≫ χ.hom.app M₀ = χ.hom.app (S₀f.obj M₀) ≫ X₁.map (Bf.map a₀) :=
    χ.hom.naturality a₀
  have nτ : Tt.map (X₁.map (β ≫ m)) ≫ τ₁.inv.app M₁ =
      τ₁.inv.app (Bf.obj M₀) ≫ W₁.map (β ≫ m) :=
    τ₁.inv.naturality (β ≫ m)
  have nσ : W₁.map (β ≫ m) ≫ σ₁.hom.app M₁ =
      σ₁.hom.app (Bf.obj M₀) ≫ X₁.map (S₁f.map (β ≫ m)) :=
    σ₁.hom.naturality (β ≫ m)
  calc (τ₀.inv.app M₀ ≫ q₀ ≫ k₀ ≫ X₀.map a₀) ≫ ((χ.hom.app M₀ ≫ X₁.map β) ≫ X₁.map m) =
        τ₀.inv.app M₀ ≫ (σ₀.hom.app M₀ ≫ χ.hom.app (S₀f.obj M₀)) ≫
          X₁.map (Bf.map a₀ ≫ β ≫ m) := by
        rw [hq₀]
        simp only [Category.assoc, Functor.map_comp]
        rw [reassoc_of% nχ]
    _ = τ₀.inv.app M₀ ≫ ξ.hom.app M₀ ≫ X₁.map (κ₀.hom.app M₀ ≫ Bf.map a₀ ≫ β ≫ m) := by
        rw [A1, Functor.map_comp X₁ (κ₀.hom.app M₀)]
        simp only [Category.assoc]
    _ = τ₀.inv.app M₀ ≫ (ξ.hom.app M₀ ≫ X₁.map (κ₁.hom.app M₀)) ≫
          X₁.map (S₁f.map (β ≫ m)) ≫ X₁.map a₁ := by
        rw [H]
        simp only [Category.assoc, Functor.map_comp]
    _ = (Tt.map (χ.hom.app M₀) ≫ τ₁.inv.app (Bf.obj M₀)) ≫ σ₁.hom.app (Bf.obj M₀) ≫
          X₁.map (S₁f.map (β ≫ m)) ≫ X₁.map a₁ := by
        rw [← A2, e3]
        simp only [Category.assoc]
    _ = Tt.map ((χ.hom.app M₀ ≫ X₁.map β) ≫ X₁.map m) ≫
          (τ₁.inv.app M₁ ≫ q₁ ≫ k₁ ≫ X₁.map a₁) := by
        rw [← reassoc_of% hq₁, Category.assoc, ← reassoc_of% nσ, ← reassoc_of% nτ]
        simp only [Category.assoc, Functor.map_comp]

end Transport

section Coherence

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- Transport of actions along a change of point. Let `t : Pt ⟶ Pt` move points `x₀ : Pt ⟶ S₀`
and `x₁ : Pt ⟶ S₁` with `x₁ ≫ b = x₀`, compatibly with endomorphisms `s₀`, `s₁` with
`s₁ ≫ b = b ≫ s₀ = c`. If `β ≫ m : L(b)^* M₀ ⟶ M₁` intertwines actions `a₀ : L(s₀)^* M₀ ⟶ M₀`
and `a₁ : L(s₁)^* M₁ ⟶ M₁` up to the identifications of `L(c)^* M₀`, then the induced map of
pullbacks to `Pt` intertwines the transported actions `L(t)^* L(xᵢ)^* Mᵢ ⟶ L(xᵢ)^* Mᵢ` of
`pointStalkAction`. -/
theorem transport_comp_eq_map_comp_transport {Pt S₀ S₁ : Scheme.{u}} {t : Pt ⟶ Pt}
    {x₀ : Pt ⟶ S₀} {x₁ : Pt ⟶ S₁} {s₀ : S₀ ⟶ S₀} {s₁ : S₁ ⟶ S₁} {b c : S₁ ⟶ S₀}
    (hx : x₁ ≫ b = x₀) (h₀ : x₀ ≫ s₀ = t ≫ x₀) (h₁ : x₁ ≫ s₁ = t ≫ x₁) (eS : s₁ ≫ b = c)
    (eS' : b ≫ s₀ = c)
    {M₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology S₀) Ab.{u + 1})
      (condensedRingObj Λ S₀))}
    {N M₁ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology S₁) Ab.{u + 1})
      (condensedRingObj Λ S₁))}
    (a₀ : L((s₀)^*⟦Λ⟧).obj M₀ ⟶ M₀) (a₁ : L((s₁)^*⟦Λ⟧).obj M₁ ⟶ M₁)
    (β : L((b)^*⟦Λ⟧).obj M₀ ⟶ N) (m : N ⟶ M₁)
    (H : (leftDerivedUpperStarCompOfEq Λ eS').hom.app M₀ ≫ L((b)^*⟦Λ⟧).map a₀ ≫ β ≫ m =
      (leftDerivedUpperStarCompOfEq Λ eS).hom.app M₀ ≫ L((s₁)^*⟦Λ⟧).map (β ≫ m) ≫ a₁) :
    ((leftDerivedUpperStarComp Λ t x₀).inv.app M₀ ≫
        eqToHom (congrArg (fun y : Pt ⟶ S₀ => (L((y)^*⟦Λ⟧)).obj M₀) h₀.symm) ≫
        ((leftDerivedUpperStarComp Λ x₀ s₀).hom.app M₀ ≫ L((x₀)^*⟦Λ⟧).map a₀)) ≫
      (((leftDerivedUpperStarCompOfEq Λ hx).hom.app M₀ ≫ L((x₁)^*⟦Λ⟧).map β) ≫
        L((x₁)^*⟦Λ⟧).map m) =
    L((t)^*⟦Λ⟧).map (((leftDerivedUpperStarCompOfEq Λ hx).hom.app M₀ ≫
        L((x₁)^*⟦Λ⟧).map β) ≫ L((x₁)^*⟦Λ⟧).map m) ≫
      ((leftDerivedUpperStarComp Λ t x₁).inv.app M₁ ≫
        eqToHom (congrArg (fun y : Pt ⟶ S₁ => (L((y)^*⟦Λ⟧)).obj M₁) h₁.symm) ≫
        ((leftDerivedUpperStarComp Λ x₁ s₁).hom.app M₁ ≫ L((x₁)^*⟦Λ⟧).map a₁)) := by
  have hw : (t ≫ x₁) ≫ b = t ≫ x₀ := by rw [Category.assoc, hx]
  have hξ : x₁ ≫ c = t ≫ x₀ := by rw [← eS, ← Category.assoc, h₁, Category.assoc, hx]
  exact transport_comp_eq_map_comp_transport_aux (leftDerivedUpperStarComp Λ t x₀)
    (leftDerivedUpperStarComp Λ t x₁) (leftDerivedUpperStarCompOfEq Λ h₀)
    (leftDerivedUpperStarCompOfEq Λ h₁) (leftDerivedUpperStarCompOfEq Λ hx)
    (leftDerivedUpperStarCompOfEq Λ eS') (leftDerivedUpperStarCompOfEq Λ eS)
    (leftDerivedUpperStarCompOfEq Λ hw) (leftDerivedUpperStarCompOfEq Λ hξ) a₀ a₁ β m _ _
    (leftDerivedUpperStarCompOfEq_hom_app_eq Λ h₀ M₀) _ _
    (leftDerivedUpperStarCompOfEq_hom_app_eq Λ h₁ M₁)
    (leftDerivedUpperStarCompOfEq_hom_app_assoc Λ hx eS' h₀ hξ M₀)
    (leftDerivedUpperStarCompOfEq_hom_app_assoc Λ h₁ eS hw hξ M₀)
    (leftDerivedUpperStarCompOfEq_hom_app_assoc Λ (rfl : t ≫ x₁ = t ≫ x₁) hx hw
      (rfl : t ≫ x₀ = t ≫ x₀) M₀) H

/-- A map `γ` of the pullbacks to a point of complexes on the strict special fibres of two charts
intertwines the stalk actions of `pointStalkAction` as soon as it intertwines the transported
actions on the pullbacks. -/
theorem pointStalkAction_comp_pointComplexMap_of_transport {k : Type u} [Field k] {A A' : Type u} [CommRing A]
    [CommRing A'] {ι : A →+* endStrictRing k} {ι' : A' →+* endStrictRing k} {X X' : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) (f' : X' ⟶ Spec (.of A'))
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f))))
    (C' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι' f')) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι' f'))))
    (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
    (act' : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι' = ι'),
      L((strictChartSpecialGalois f' σ hσ)^*⟦Λ⟧).obj C' ⟶ C')
    {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f)
    (x' : Spec (.of F) ⟶ strictChartSpecial ι' f')
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (hσ' : (strictRingGalois σ).comp ι' = ι') (τ : F →+* F)
    (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x)
    (hx' : x' ≫ strictChartSpecialGalois f' σ hσ' = Spec.map (CommRingCat.ofHom τ) ≫ x')
    (γ : L((x)^*⟦Λ⟧).obj C ⟶ L((x')^*⟦Λ⟧).obj C')
    (h : ((leftDerivedUpperStarComp Λ (Spec.map (CommRingCat.ofHom τ)) x).inv.app C ≫
        eqToHom (congrArg (fun y : Spec (.of F) ⟶ strictChartSpecial ι f => (L((y)^*⟦Λ⟧)).obj C)
          hx.symm) ≫
        ((leftDerivedUpperStarComp Λ x (strictChartSpecialGalois f σ hσ)).hom.app C ≫
          L((x)^*⟦Λ⟧).map (act σ hσ))) ≫ γ =
      L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map γ ≫
        ((leftDerivedUpperStarComp Λ (Spec.map (CommRingCat.ofHom τ)) x').inv.app C' ≫
          eqToHom (congrArg
            (fun y : Spec (.of F) ⟶ strictChartSpecial ι' f' => (L((y)^*⟦Λ⟧)).obj C') hx'.symm) ≫
          ((leftDerivedUpperStarComp Λ x' (strictChartSpecialGalois f' σ hσ')).hom.app C' ≫
            L((x')^*⟦Λ⟧).map (act' σ hσ')))) :
    pointStalkAction Λ f C act x σ hσ τ hx ≫ pointComplexMap Λ γ =
      pointComplexMap Λ γ ≫ pointStalkAction Λ f' C' act' x' σ hσ' τ hx' := by
  unfold pointStalkAction pointComplexMap
  exact map_homEquiv_comp_map_eq (derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F))))
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ)))).hom
    (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor γ _ _ h

end Coherence

section Stalks

variable {k : Type u} [Field k] {A₀ A₁ : Type u} [CommRing A₀] [CommRing A₁] (r : A₀ →+* A₁)
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A₀)) (ι₀ : A₀ →+* endStrictRing k)
  (ι₁ : A₁ →+* endStrictRing k) (h : ι₁.comp r = ι₀)
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The comparison of stalk complexes through a base change `t` of the vanishing-cycles triangle
intertwines the stalk actions of `σ` when the third component of `t`, followed by the map of
vanishing cycles of `e`, intertwines the actions of `σ` on the vanishing cycles, up to the
identifications of `L(c)^*` for `c = s₁ ≫ b = b ≫ s₀`. -/
theorem pointStalkAction_comp_chartBaseChangeTransformMap
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (t : ChartBaseChangeExchange r f ι₀ ι₁ h Λ B) (S₀ : VanishingCyclesMaps ι₀ f)
    (S₁ : VanishingCyclesMaps ι₁ (chartBaseChangeMap r f))
    {B₁ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (chartBaseChange r f)) Ab.{u + 1})
      (condensedRingObj Λ (chartBaseChange r f)))}
    (e : chartBaseChangePullback r f Λ B ⟶ B₁)
    {x₀ : Spec (.of (strictResidueRing k)) ⟶ strictChartSpecial ι₀ f}
    (x₁ : Spec (.of (strictResidueRing k)) ⟶ strictChartSpecial ι₁ (chartBaseChangeMap r f))
    (hx : x₁ ≫ strictChartBaseChangeSpecial r f ι₀ ι₁ h = x₀)
    (σ : Gal(endGenericClosure k/endField k)) (hσ₀ : (strictRingGalois σ).comp ι₀ = ι₀)
    (hσ₁ : (strictRingGalois σ).comp ι₁ = ι₁) (τ : strictResidueRing k →+* strictResidueRing k)
    (hx₀ : x₀ ≫ strictChartSpecialGalois f σ hσ₀ = Spec.map (CommRingCat.ofHom τ) ≫ x₀)
    (hx₁ : x₁ ≫ strictChartSpecialGalois (chartBaseChangeMap r f) σ hσ₁ =
      Spec.map (CommRingCat.ofHom τ) ≫ x₁)
    {c : strictChartSpecial ι₁ (chartBaseChangeMap r f) ⟶ strictChartSpecial ι₀ f}
    (eS : strictChartSpecialGalois (chartBaseChangeMap r f) σ hσ₁ ≫
      strictChartBaseChangeSpecial r f ι₀ ι₁ h = c)
    (eS' : strictChartBaseChangeSpecial r f ι₀ ι₁ h ≫ strictChartSpecialGalois f σ hσ₀ = c)
    (H : (leftDerivedUpperStarCompOfEq Λ eS').hom.app (vanishingCycles Λ (ι := ι₀) f B) ≫
        L((strictChartBaseChangeSpecial r f ι₀ ι₁ h)^*⟦Λ⟧).map (S₀.act Λ B σ hσ₀) ≫ t.hom₃ ≫
          S₁.map Λ (L((strictChartProjection ι₁ (chartBaseChangeMap r f))^*⟦Λ⟧).map e) =
      (leftDerivedUpperStarCompOfEq Λ eS).hom.app (vanishingCycles Λ (ι := ι₀) f B) ≫
        L((strictChartSpecialGalois (chartBaseChangeMap r f) σ hσ₁)^*⟦Λ⟧).map (t.hom₃ ≫
          S₁.map Λ (L((strictChartProjection ι₁ (chartBaseChangeMap r f))^*⟦Λ⟧).map e)) ≫
        S₁.act Λ B₁ σ hσ₁) :
    pointStalkAction Λ f (vanishingCycles Λ (ι := ι₀) f B) (S₀.act Λ B) x₀ σ hσ₀ τ hx₀ ≫
        chartBaseChangeTransformMap r f ι₀ ι₁ h Λ B t S₁ e x₁ hx =
      chartBaseChangeTransformMap r f ι₀ ι₁ h Λ B t S₁ e x₁ hx ≫
        pointStalkAction Λ (chartBaseChangeMap r f)
          (vanishingCycles Λ (ι := ι₁) (chartBaseChangeMap r f) B₁) (S₁.act Λ B₁) x₁ σ hσ₁ τ
          hx₁ := by
  unfold chartBaseChangeTransformMap chartBaseChangeStalkMap
  apply_syntactic pointStalkAction_comp_pointComplexMap_of_transport
  apply_syntactic transport_comp_eq_map_comp_transport Λ hx hx₀ hx₁ eS eS'
  exact H

end Stalks

end Langlands.Henniart.Laumon
