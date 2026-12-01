import Langlands.Correspondence.Laumon.VanishingCyclesTriangleReductionStatement
import Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeTriangle
import Langlands.Correspondence.Laumon.VanishingCyclesSequence

/-!
# The vanishing-cycles system from its part over `Ω_s`

This module proves `VanishingCyclesTriangleReductionStatement`: given maps on the chosen
vanishing cycles `Φ(K)` of a strict chart that satisfy `IsFunctorial`, `IsEquivariant` and
`IsCoefficientCompatible` (`VanishingCyclesMapsStatement`), and the comparison of the nearby
cycles formed with `Ω_s` and with `Ω_a` (`NearbyGenericFibreComparisonStatement`),
`VanishingCyclesTriangleStatement` holds.

The generic-fibre comparison `Φ(K) ⟶ Φ_a(K)` is chosen as the third component of a morphism of
vanishing-cycles triangles over the identity of `Li^* K` and the comparison
`Ψ(K) ⟶ Ψ_a(K)`; it exists by the axioms of a pretriangulated category, since the comparison
carries the specialization map of `Ω_s` to that of `Ω_a`. That morphism of triangles is an
isomorphism, and the remaining clauses of `IsGenericCompatible` follow by conjugating the
morphisms of triangles of `IsFunctorial`, `IsEquivariant` and `IsCoefficientCompatible` with
these isomorphisms.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section Conj

variable {D : Type*} [Category D] [HasShift D ℤ]

/-- A morphism of triangles `θ : T₁ ⟶ T₂` conjugated by morphisms of triangles `ψ₁ : T₁ ⟶ U₁`
(an isomorphism) and `ψ₂ : T₂ ⟶ U₂`: for given first two components `a₁`, `a₂` compatible with
`θ` under `ψ₁` and `ψ₂`, there is a morphism `U₁ ⟶ U₂` with these components whose third
component is compatible with that of `θ`. -/
theorem Triangle.exists_hom_of_isIso_conj {T₁ T₂ U₁ U₂ : Triangle D} (ψ₁ : T₁ ⟶ U₁) [IsIso ψ₁]
    (ψ₂ : T₂ ⟶ U₂) (θ : T₁ ⟶ T₂) (a₁ : U₁.obj₁ ⟶ U₂.obj₁) (a₂ : U₁.obj₂ ⟶ U₂.obj₂)
    (h₁ : ψ₁.hom₁ ≫ a₁ = θ.hom₁ ≫ ψ₂.hom₁) (h₂ : ψ₁.hom₂ ≫ a₂ = θ.hom₂ ≫ ψ₂.hom₂) :
    ∃ θ' : U₁ ⟶ U₂, θ'.hom₁ = a₁ ∧ θ'.hom₂ = a₂ ∧ ψ₁.hom₃ ≫ θ'.hom₃ = θ.hom₃ ≫ ψ₂.hom₃ := by
  refine ⟨inv ψ₁ ≫ θ ≫ ψ₂, ?_, ?_, ?_⟩
  · rw [comp_hom₁, comp_hom₁, ← h₁, ← Category.assoc, ← comp_hom₁, IsIso.inv_hom_id, id_hom₁,
      Category.id_comp]
  · rw [comp_hom₂, comp_hom₂, ← h₂, ← Category.assoc, ← comp_hom₂, IsIso.inv_hom_id, id_hom₂,
      Category.id_comp]
  · rw [comp_hom₃, comp_hom₃, ← Category.assoc, ← comp_hom₃, IsIso.hom_inv_id, id_hom₃,
      Category.id_comp]

end Conj

/-- A comparison `ι_D⁻¹ ≫ P ≫ Ψ_a(ι_C)` built from a natural transformation
`P : Ψ ⋙ E_D ⟶ E_C ⋙ Ψ_a` and isomorphisms `E_C ≅ 𝟭`, `E_D ≅ 𝟭` is natural. -/
theorem comparison_naturality_of_natTrans {C D : Type*} [Category C] [Category D]
    (Ψ Ψa : C ⥤ D) (EC : C ⥤ C) (ED : D ⥤ D) (ιC : EC ≅ 𝟭 C) (ιD : ED ≅ 𝟭 D)
    (P : Ψ ⋙ ED ⟶ EC ⋙ Ψa) {K K' : C} (g : K ⟶ K') :
    (ιD.inv.app (Ψ.obj K) ≫ P.app K ≫ Ψa.map (ιC.hom.app K)) ≫ Ψa.map g =
      Ψ.map g ≫ ιD.inv.app (Ψ.obj K') ≫ P.app K' ≫ Ψa.map (ιC.hom.app K') := by
  have h₁ := ιC.hom.naturality g
  have h₂ := P.naturality g
  have h₃ := ιD.inv.naturality (Ψ.map g)
  simp only [Functor.id_map, Functor.comp_map] at h₁ h₂ h₃
  rw [Category.assoc, Category.assoc, ← Ψa.map_comp, ← h₁, Ψa.map_comp, ← Category.assoc (P.app K),
    ← h₂]
  simp only [Category.assoc]
  rw [← Category.assoc (ιD.inv.app (Ψ.obj K)), ← h₃, Category.assoc]

/-- Components of natural transformations that agree up to `HEq`, between functors that agree, agree
up to `HEq`. -/
theorem app_heq_of_heq {C D : Type*} [Category C] [Category D] {F₁ G₁ F₂ G₂ : C ⥤ D}
    (α : F₁ ⟶ G₁) (β : F₂ ⟶ G₂) (hF : F₁ = F₂) (hG : G₁ = G₂) (h : HEq α β) (K : C) :
    HEq (α.app K) (β.app K) := by
  subst hF hG
  cases h
  rfl

variable {k : Type u} [Field k]

theorem nearbyGenericFibreComparison_naturality
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {A : Type u} [CommRing A] (ι : A →+* endStrictRing k) {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A))
    {K K' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))} (g : K ⟶ K') :
    nearbyGenericFibreComparison Λ ι f K ≫ ((algebraicTraitNearbyModel ι f).nearbyCycles Λ).map g =
      ((traitNearbyModel ι f).nearbyCycles Λ).map g ≫ nearbyGenericFibreComparison Λ ι f K' :=
  comparison_naturality_of_natTrans ((traitNearbyModel ι f).nearbyCycles Λ)
    ((algebraicTraitNearbyModel ι f).nearbyCycles Λ) L((𝟙 (strictChart ι f))^*⟦Λ⟧)
    L((𝟙 (strictChartSpecial ι f))^*⟦Λ⟧) (leftDerivedUpperStarId Λ (strictChart ι f))
    (leftDerivedUpperStarId Λ (strictChartSpecial ι f))
    ((algebraicGenericFibreHom ι f).pullbackExchange Λ) g


section Generic

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- A morphism of distinguished triangles whose first two components are isomorphisms is an
isomorphism. -/
theorem Triangle.isIso_of_isIso₁₂ {T₁ T₂ : Triangle D} (θ : T₁ ⟶ T₂) (h₁ : T₁ ∈ distTriang D)
    (h₂ : T₂ ∈ distTriang D) (e₁ : IsIso θ.hom₁) (e₂ : IsIso θ.hom₂) : IsIso θ :=
  Triangle.isIso_of_isIsos θ e₁ e₂ (isIso₃_of_isIso₁₂ θ h₁ h₂ e₁ e₂)

end Generic

section ConjThird

variable {D : Type*} [Category D] [HasShift D ℤ]

/-- `Triangle.exists_hom_of_isIso_conj` with the third components of `ψ₁`, `θ` and `ψ₂` given by
equations. -/
theorem Triangle.exists_hom_of_isIso_conj' {T₁ T₂ U₁ U₂ : Triangle D} (ψ₁ : T₁ ⟶ U₁) [IsIso ψ₁]
    (ψ₂ : T₂ ⟶ U₂) (θ : T₁ ⟶ T₂) (a₁ : U₁.obj₁ ⟶ U₂.obj₁) (a₂ : U₁.obj₂ ⟶ U₂.obj₂)
    (h₁ : ψ₁.hom₁ ≫ a₁ = θ.hom₁ ≫ ψ₂.hom₁) (h₂ : ψ₁.hom₂ ≫ a₂ = θ.hom₂ ≫ ψ₂.hom₂)
    {p : T₁.obj₃ ⟶ U₁.obj₃} {q : T₁.obj₃ ⟶ T₂.obj₃} {r : T₂.obj₃ ⟶ U₂.obj₃}
    (hp : ψ₁.hom₃ = p) (hq : θ.hom₃ = q) (hr : ψ₂.hom₃ = r) :
    ∃ θ' : U₁ ⟶ U₂, θ'.hom₁ = a₁ ∧ θ'.hom₂ = a₂ ∧ p ≫ θ'.hom₃ = q ≫ r := by
  subst hp hq hr
  exact Triangle.exists_hom_of_isIso_conj ψ₁ ψ₂ θ a₁ a₂ h₁ h₂

omit [HasShift D ℤ] in
/-- `m ≫ x = y ≫ n` when `m` and `n` are identities and `x = y`. -/
theorem comp_eq_comp_of_eq_id {P Q : D} {m : P ⟶ P} {n : Q ⟶ Q} {x y : P ⟶ Q}
    (hm : m = 𝟙 P) (hn : n = 𝟙 Q) (hxy : x = y) : m ≫ x = y ≫ n := by
  rw [hm, hn, hxy, Category.id_comp, Category.comp_id]

omit [HasShift D ℤ] in
/-- A commutative square transported along equations of its four sides. -/
theorem comp_eq_comp_of_eq {P Q Q' R : D} {m m' : P ⟶ Q} {x x' : Q ⟶ R} {y y' : P ⟶ Q'}
    {n n' : Q' ⟶ R} (hm : m = m') (hx : x = x') (hy : y = y') (hn : n = n')
    (h : m' ≫ x' = y' ≫ n') : m ≫ x = y ≫ n := by
  subst hm hx hy hn
  exact h

end ConjThird

variable {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  {f : X ⟶ Spec (.of A)}

section Chart

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The specialization square of `NearbyGenericFibreComparisonStatement` extends to a morphism of
vanishing-cycles triangles over the identity and the nearby-cycles comparison. -/
theorem exists_chartVanishingTriangle_hom_algebraic
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f))))
    (hK : chartSpecialization Λ f K ≫ nearbyGenericFibreComparison Λ ι f K =
      algebraicChartSpecialization Λ f K) :
    ∃ θ : chartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K,
      θ.hom₁ = 𝟙 _ ∧ θ.hom₂ = nearbyGenericFibreComparison Λ ι f K :=
  exists_triangle_hom_of_comm (T₁ := chartVanishingTriangle Λ f K)
    (T₂ := algebraicChartVanishingTriangle Λ f K) (chosenCoconeTriangle_distinguished _)
    (chosenCoconeTriangle_distinguished _) (𝟙 _) (nearbyGenericFibreComparison Λ ι f K)
    (hK.trans (Category.id_comp _).symm)

/-- A morphism of vanishing-cycles triangles over the identity and an invertible nearby-cycles
comparison is an isomorphism. -/
theorem isIso_chartVanishingTriangle_hom_algebraic
    {K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))}
    (θ : chartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K)
    (h₁ : θ.hom₁ = 𝟙 _) (h₂ : θ.hom₂ = nearbyGenericFibreComparison Λ ι f K)
    (hN : IsIso (nearbyGenericFibreComparison Λ ι f K)) : IsIso θ :=
  Triangle.isIso_of_isIso₁₂ θ (chosenCoconeTriangle_distinguished _)
    (chosenCoconeTriangle_distinguished _) (by rw [h₁]; exact IsIso.id _) (by rw [h₂]; exact hN)

end Chart

namespace VanishingCyclesMaps

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- Third clause of `IsGenericCompatible`: the conjugate of `Φ(g)` by generic-fibre comparisons
that come from morphisms of triangles. -/
theorem exists_algebraicChartVanishingTriangle_map (S : VanishingCyclesMaps ι f)
    (hF : S.IsFunctorial)
    {K K' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
        (condensedRingObj Λ (strictChart ι f)))} (g : K ⟶ K')
    (θ : chartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K) [IsIso θ]
    (h₁ : θ.hom₁ = 𝟙 _) (h₂ : θ.hom₂ = nearbyGenericFibreComparison Λ ι f K)
    (h₃ : θ.hom₃ = S.generic Λ K)
    (θ' : chartVanishingTriangle Λ f K' ⟶ algebraicChartVanishingTriangle Λ f K')
    (h₁' : θ'.hom₁ = 𝟙 _) (h₂' : θ'.hom₂ = nearbyGenericFibreComparison Λ ι f K')
    (h₃' : θ'.hom₃ = S.generic Λ K') :
    ∃ θ : algebraicChartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K',
      θ.hom₁ = L(((algebraicTraitNearbyModel ι f).i)^*⟦Λ⟧).map g ∧
        θ.hom₂ = ((algebraicTraitNearbyModel ι f).nearbyCycles Λ).map g ∧
        S.map Λ g ≫ S.generic Λ K' = S.generic Λ K ≫ θ.hom₃ := by
  obtain ⟨φ, φ₁, φ₂, φ₃⟩ := hF.1 Λ g
  obtain ⟨ψ, ψ₁, ψ₂, ψ₃⟩ := Triangle.exists_hom_of_isIso_conj' θ θ' φ
    (L(((algebraicTraitNearbyModel ι f).i)^*⟦Λ⟧).map g)
    (((algebraicTraitNearbyModel ι f).nearbyCycles Λ).map g)
    (by rw [h₁, h₁', φ₁]; exact (Category.id_comp _).trans (Category.comp_id _).symm)
    (by rw [h₂, h₂', φ₂]; exact nearbyGenericFibreComparison_naturality Λ ι f g) h₃ φ₃ h₃'
  exact ⟨ψ, ψ₁, ψ₂, ψ₃.symm⟩

/-- Fourth clause of `IsGenericCompatible`: the conjugate of `φ_σ` by the generic-fibre
comparison. -/
theorem exists_algebraicChartVanishingTriangle_act (S : VanishingCyclesMaps ι f)
    (hE : S.IsEquivariant)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (τ : algebraicGenericClosure k →+* algebraicGenericClosure k)
    (hτ : τ.comp (algebraMap (endGenericClosure k) (algebraicGenericClosure k)) =
      (algebraMap (endGenericClosure k) (algebraicGenericClosure k)).comp σ.toRingHom)
    (hG : L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map
        (nearbyGenericFibreComparison Λ ι f (strictChartPullback Λ ι f B)) ≫
          algebraicNearbyCyclesAction Λ f B σ hσ τ hτ =
        nearbyCyclesAction Λ f B σ hσ ≫
          nearbyGenericFibreComparison Λ ι f (strictChartPullback Λ ι f B))
    (θ : chartVanishingTriangle Λ f (strictChartPullback Λ ι f B) ⟶
      algebraicChartVanishingTriangle Λ f (strictChartPullback Λ ι f B)) [IsIso θ]
    (h₁ : θ.hom₁ = 𝟙 _)
    (h₂ : θ.hom₂ = nearbyGenericFibreComparison Λ ι f (strictChartPullback Λ ι f B))
    (h₃ : θ.hom₃ = S.generic Λ (strictChartPullback Λ ι f B)) :
    ∃ θ : (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)).mapTriangle.obj
          (algebraicChartVanishingTriangle Λ f (strictChartPullback Λ ι f B)) ⟶
        algebraicChartVanishingTriangle Λ f (strictChartPullback Λ ι f B),
      θ.hom₁ = specialFibreAction Λ f B σ hσ ∧
        θ.hom₂ = algebraicNearbyCyclesAction Λ f B σ hσ τ hτ ∧
        L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map
            (S.generic Λ (strictChartPullback Λ ι f B)) ≫ θ.hom₃ =
          S.act Λ B σ hσ ≫ S.generic Λ (strictChartPullback Λ ι f B) := by
  obtain ⟨φ, φ₁, φ₂, φ₃⟩ := (hE.1 Λ B).1 σ hσ
  have e : L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map θ.hom₁ = 𝟙 _ := by
    rw [h₁]
    exact (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)).map_id _
  exact Triangle.exists_hom_of_isIso_conj'
    ((L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)).mapTriangle.map θ) θ φ
    (specialFibreAction Λ f B σ hσ) (algebraicNearbyCyclesAction Λ f B σ hσ τ hτ)
    (by
      rw [Functor.mapTriangle_map_hom₁, e, φ₁, h₁]
      exact (Category.id_comp _).trans (Category.comp_id _).symm)
    (by rw [Functor.mapTriangle_map_hom₂, h₂, φ₂]; exact hG)
    (congrArg (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)).map h₃) φ₃ h₃

/-- Fifth clause of `IsGenericCompatible`: the conjugate of the coefficient comparison by the
generic-fibre comparisons. -/
theorem exists_algebraicChartVanishingTriangle_coeff (S : VanishingCyclesMaps ι f)
    (hC : S.IsCoefficientCompatible)
    {Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ'] [IsCommMonObj Λ']
    (a : Λ ⟶ Λ') [IsMonHom a]
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
        (condensedRingObj Λ (strictChart ι f))))
    (hG : (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map
          (nearbyGenericFibreComparison Λ ι f K) ≫
        (algebraicTraitNearbyModel ι f).extendScalarsComparison a K =
      chartNearbyCyclesCoefficientMap f a K ≫
        nearbyGenericFibreComparison Λ' ι f
          ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj K))
    (θ : chartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K) [IsIso θ]
    (h₁ : θ.hom₁ = 𝟙 _) (h₂ : θ.hom₂ = nearbyGenericFibreComparison Λ ι f K)
    (h₃ : θ.hom₃ = S.generic Λ K)
    (θ' : chartVanishingTriangle Λ' f
        ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj K) ⟶
      algebraicChartVanishingTriangle Λ' f
        ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj K))
    (h₁' : θ'.hom₁ = 𝟙 _)
    (h₂' : θ'.hom₂ = nearbyGenericFibreComparison Λ' ι f
      ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj K))
    (h₃' : θ'.hom₃ = S.generic Λ' ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj K)) :
    ∃ θ : (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).mapTriangle.obj
          (algebraicChartVanishingTriangle Λ f K) ⟶
        algebraicChartVanishingTriangle Λ' f ((L(Mod.extendScalars
            (coefficientMap a (strictChart ι f)))).obj K),
      θ.hom₁ = (derivedUpperStarExtendScalarsIso a (algebraicTraitNearbyModel ι f).i).hom.app K ∧
        θ.hom₂ = (algebraicTraitNearbyModel ι f).extendScalarsComparison a K ∧
        (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map (S.generic Λ K) ≫
            θ.hom₃ =
          S.coeff a K ≫ S.generic Λ' ((L(Mod.extendScalars
              (coefficientMap a (strictChart ι f)))).obj K) := by
  obtain ⟨φ, φ₁, φ₂, φ₃⟩ := hC.1 a K
  have e : (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map θ.hom₁ =
      𝟙 _ := by
    rw [h₁]
    exact (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map_id _
  -- the two pullback isomorphisms agree as isomorphisms of functors, so their components agree
  have hX : (derivedUpperStarExtendScalarsIso a (algebraicTraitNearbyModel ι f).i).hom.app K =
      (derivedUpperStarExtendScalarsIso a (traitNearbyModel ι f).i).hom.app K :=
    eq_of_heq (app_heq_of_heq
      (derivedUpperStarExtendScalarsIso a (algebraicTraitNearbyModel ι f).i).hom
      (derivedUpperStarExtendScalarsIso a (traitNearbyModel ι f).i).hom rfl rfl HEq.rfl K)
  exact Triangle.exists_hom_of_isIso_conj'
    ((L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).mapTriangle.map θ) θ' φ
    ((derivedUpperStarExtendScalarsIso a (algebraicTraitNearbyModel ι f).i).hom.app K)
    ((algebraicTraitNearbyModel ι f).extendScalarsComparison a K)
    (comp_eq_comp_of_eq_id e h₁' (hX.trans φ₁.symm))
    (comp_eq_comp_of_eq (congrArg (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map h₂) rfl φ₂ h₂' hG)
    (congrArg (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map h₃) φ₃ h₃'

/-- Second clause of `IsGenericCompatible` for generic-fibre comparisons that come from morphisms
of triangles: they are invertible. -/
theorem isGenericCompatible_isIso (hNG : NearbyGenericFibreComparisonStatement.{u})
    (S : VanishingCyclesMaps ι f)
    (hθ : ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
      [IsCommMonObj Λ] (K : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))),
      ∃ θ : chartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K,
        θ.hom₁ = 𝟙 _ ∧ θ.hom₂ = nearbyGenericFibreComparison Λ ι f K ∧
          θ.hom₃ = S.generic Λ K) :
    ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
    [IsCommMonObj Λ] (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))), IsIso (S.generic Λ K) := by
  intro Λ _ _ K
  obtain ⟨θ, h₁, h₂, h₃⟩ := hθ Λ K
  have := isIso_chartVanishingTriangle_hom_algebraic Λ θ h₁ h₂ (((hNG k).2 Λ A ι X f).1 K)
  exact h₃ ▸ inferInstance

/-- Third clause of `IsGenericCompatible` for generic-fibre comparisons that come from morphisms
of triangles. -/
theorem isGenericCompatible_map (hNG : NearbyGenericFibreComparisonStatement.{u})
    (S : VanishingCyclesMaps ι f) (hF : S.IsFunctorial)
    (hθ : ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
      [IsCommMonObj Λ] (K : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))),
      ∃ θ : chartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K,
        θ.hom₁ = 𝟙 _ ∧ θ.hom₂ = nearbyGenericFibreComparison Λ ι f K ∧
          θ.hom₃ = S.generic Λ K) :
    ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
    [IsCommMonObj Λ] {K K' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))} (g : K ⟶ K'),
    ∃ θ : algebraicChartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K',
      θ.hom₁ = L(((algebraicTraitNearbyModel ι f).i)^*⟦Λ⟧).map g ∧
        θ.hom₂ = ((algebraicTraitNearbyModel ι f).nearbyCycles Λ).map g ∧
        S.map Λ g ≫ S.generic Λ K' = S.generic Λ K ≫ θ.hom₃ := by
  intro Λ _ _ K K' g
  obtain ⟨θ, h₁, h₂, h₃⟩ := hθ Λ K
  obtain ⟨θ', h₁', h₂', h₃'⟩ := hθ Λ K'
  have := isIso_chartVanishingTriangle_hom_algebraic Λ θ h₁ h₂ (((hNG k).2 Λ A ι X f).1 K)
  exact exists_algebraicChartVanishingTriangle_map Λ S hF g θ h₁ h₂ h₃ θ' h₁' h₂' h₃'

/-- Fourth clause of `IsGenericCompatible` for generic-fibre comparisons that come from morphisms
of triangles. -/
theorem isGenericCompatible_act (hNG : NearbyGenericFibreComparisonStatement.{u})
    (S : VanishingCyclesMaps ι f) (hE : S.IsEquivariant)
    (hθ : ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
      [IsCommMonObj Λ] (K : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))),
      ∃ θ : chartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K,
        θ.hom₁ = 𝟙 _ ∧ θ.hom₂ = nearbyGenericFibreComparison Λ ι f K ∧
          θ.hom₃ = S.generic Λ K) :
    ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
    [IsCommMonObj Λ] (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)))
          (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι)
    (τ : algebraicGenericClosure k →+* algebraicGenericClosure k)
    (hτ : τ.comp (algebraMap (endGenericClosure k) (algebraicGenericClosure k)) =
      (algebraMap (endGenericClosure k) (algebraicGenericClosure k)).comp σ.toRingHom),
    ∃ θ : (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)).mapTriangle.obj
          (algebraicChartVanishingTriangle Λ f (strictChartPullback Λ ι f B)) ⟶
        algebraicChartVanishingTriangle Λ f (strictChartPullback Λ ι f B),
      θ.hom₁ = specialFibreAction Λ f B σ hσ ∧
        θ.hom₂ = algebraicNearbyCyclesAction Λ f B σ hσ τ hτ ∧
        L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map
            (S.generic Λ (strictChartPullback Λ ι f B)) ≫ θ.hom₃ =
          S.act Λ B σ hσ ≫ S.generic Λ (strictChartPullback Λ ι f B) := by
  intro Λ _ _ B σ hσ τ hτ
  obtain ⟨θ, h₁, h₂, h₃⟩ := hθ Λ (strictChartPullback Λ ι f B)
  have := isIso_chartVanishingTriangle_hom_algebraic Λ θ h₁ h₂
    (((hNG k).2 Λ A ι X f).1 (strictChartPullback Λ ι f B))
  exact exists_algebraicChartVanishingTriangle_act Λ S hE B σ hσ τ hτ
    (((hNG k).2 Λ A ι X f).2.1 B σ hσ τ hτ) θ h₁ h₂ h₃

/-- Fifth clause of `IsGenericCompatible` for generic-fibre comparisons that come from morphisms
of triangles. -/
theorem isGenericCompatible_coeff (hNG : NearbyGenericFibreComparisonStatement.{u})
    (S : VanishingCyclesMaps ι f) (hC : S.IsCoefficientCompatible)
    (hθ : ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
      [IsCommMonObj Λ] (K : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))),
      ∃ θ : chartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K,
        θ.hom₁ = 𝟙 _ ∧ θ.hom₂ = nearbyGenericFibreComparison Λ ι f K ∧
          θ.hom₃ = S.generic Λ K) :
    ∀ {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ]
    [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))),
    ∃ θ : (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).mapTriangle.obj
          (algebraicChartVanishingTriangle Λ f K) ⟶
        algebraicChartVanishingTriangle Λ' f ((L(Mod.extendScalars
            (coefficientMap a (strictChart ι f)))).obj K),
      θ.hom₁ = (derivedUpperStarExtendScalarsIso a (algebraicTraitNearbyModel ι f).i).hom.app K ∧
        θ.hom₂ = (algebraicTraitNearbyModel ι f).extendScalarsComparison a K ∧
        (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map (S.generic Λ K) ≫
            θ.hom₃ =
          S.coeff a K ≫ S.generic Λ' ((L(Mod.extendScalars
              (coefficientMap a (strictChart ι f)))).obj K) := by
  intro Λ Λ' _ _ _ _ a _ K
  obtain ⟨θ, h₁, h₂, h₃⟩ := hθ Λ K
  obtain ⟨θ', h₁', h₂', h₃'⟩ :=
    hθ Λ' ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj K)
  have := isIso_chartVanishingTriangle_hom_algebraic Λ θ h₁ h₂ (((hNG k).2 Λ A ι X f).1 K)
  exact exists_algebraicChartVanishingTriangle_coeff Λ S hC a K
    (((hNG k).2 Λ A ι X f).2.2.2 Λ' a K) θ h₁ h₂ h₃ θ' h₁' h₂' h₃'

/-- A system of maps whose generic-fibre comparisons are the third components of morphisms of
triangles over the identity and the generic-fibre comparison of nearby cycles is compatible with
the generic fibre, once its other maps are compatible and `NearbyGenericFibreComparisonStatement`
holds. -/
theorem isGenericCompatible_of (hNG : NearbyGenericFibreComparisonStatement.{u})
    (S : VanishingCyclesMaps ι f) (hF : S.IsFunctorial) (hE : S.IsEquivariant)
    (hC : S.IsCoefficientCompatible)
    (hθ : ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
      [IsCommMonObj Λ] (K : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))),
      ∃ θ : chartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K,
        θ.hom₁ = 𝟙 _ ∧ θ.hom₂ = nearbyGenericFibreComparison Λ ι f K ∧
          θ.hom₃ = S.generic Λ K) :
    S.IsGenericCompatible :=
  ⟨hθ, isGenericCompatible_isIso hNG S hθ, isGenericCompatible_map hNG S hF hθ,
    isGenericCompatible_act hNG S hE hθ, isGenericCompatible_coeff hNG S hC hθ⟩

end VanishingCyclesMaps

/-- **The vanishing-cycles triangle and its system of maps from the part over `Ω_s`**:
`VanishingCyclesMapsStatement` and `NearbyGenericFibreComparisonStatement` imply
`VanishingCyclesTriangleStatement`. -/
theorem vanishingCyclesTriangleReduction : VanishingCyclesTriangleReductionStatement.{u} := by
  intro hM hNG k _ A _ ι X f
  refine ⟨fun Λ _ _ K => chartVanishingTriangle_distinguished_exact Λ f K, ?_⟩
  obtain ⟨S, hF, hE, hC⟩ := hM k A ι X f
  have hθ : ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
      [IsCommMonObj Λ] (K : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))),
      ∃ θ : chartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K,
        θ.hom₁ = 𝟙 _ ∧ θ.hom₂ = nearbyGenericFibreComparison Λ ι f K :=
    fun Λ _ _ K => exists_chartVanishingTriangle_hom_algebraic Λ K
      (((hNG k).2 Λ A ι X f).2.2.1 K)
  let S' : VanishingCyclesMaps ι f :=
    { map := S.map
      act := S.act
      coeff := S.coeff
      generic := fun Λ _ _ K => (Classical.choose (hθ Λ K)).hom₃ }
  have hF' : S'.IsFunctorial := hF
  have hE' : S'.IsEquivariant := hE
  have hC' : S'.IsCoefficientCompatible := hC
  exact ⟨S', hF', hE', hC', VanishingCyclesMaps.isGenericCompatible_of hNG S' hF' hE' hC'
    (fun Λ _ _ K => ⟨Classical.choose (hθ Λ K), (Classical.choose_spec (hθ Λ K)).1,
      (Classical.choose_spec (hθ Λ K)).2, rfl⟩)⟩

end Langlands.Henniart.Laumon
