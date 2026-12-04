import Langlands.Correspondence.Laumon.LocalFourierInverse
import Langlands.Correspondence.Laumon.VanishingStalkFromNearby
import Langlands.Correspondence.Laumon.FieldMonodromyLadicProof

/-!
# Lisse lifts of the local Fourier transforms

Laumon defines the local Fourier transforms `F^(e,e')` as Galois representations on stalks of
vanishing cycles and identifies them with lisse sheaves on the punctured traits through the
equivalence between lisse `ℚ̄_ℓ`-sheaves on the generic point of a henselian trait and continuous
ℓ-adic representations (1987, (2.1.2), p. 152, and Définition (2.4.2.3), p. 163). This module
makes that identification functorial: it constructs, from the full faithfulness and essential
surjectivity of the monodromy functor of a field (`ladicFieldMonodromyStatement`), a functor to
arithmetic lisse sheaves lifting the raw local Fourier stalks of a compatible system
(`IsLocalFourierLisseLift`), on any family of inputs whose stalks are continuous finite-model
representations.

## Main results

* `exists_fieldMonodromy_lift`: over a field `K` with separable closure `Ω`, a functorial family
  of `Γ ℚ̄_ℓ`-modules with intertwining endomorphisms, each a continuous finite-model
  representation, is the monodromy of a functor to arithmetic lisse sheaves on `Spec K`.
* `localFourierStalkMap_id`, `localFourierStalkMap_comp`, `localFourierStalkAction_comp_stalkMap`:
  the stalk maps of a compatible system are functorial and intertwine its Galois actions.
* `exists_isLocalFourierLisseLift`: lisse lifts of a local Fourier phase on every family of
  inputs with continuous finite-model stalks; `localFourierLisseLift` is a chosen one.
* `nonempty_iso_of_isLocalFourierLisseLift`: two lisse lifts of the same phase on the same inputs
  are isomorphic functors.
-/

noncomputable section

universe u v w

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

namespace Langlands.Henniart.Laumon

open LocalNumerical

section Abstract

variable {C D E : Type*} [Category C] [Category D] [Category E]

/-- Naturality of the actions `R(adj.homEquiv (cT_S ≫ LT(ε) ≫ T))` formed from semilinear
transports `T` (as in `pointStalkAction`) for a map `h` intertwining the transports. -/
theorem stalkAction_naturality_aux {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (R : C ⥤ E)
    {LT : D ⥤ D} (cT : F ≅ F ⋙ LT) {St St' : D} (h : St ⟶ St')
    (T : LT.obj St ⟶ St) (T' : LT.obj St' ⟶ St') (hT : T ≫ h = LT.map h ≫ T') :
    R.map (adj.homEquiv _ _ (cT.hom.app (G.obj St) ≫ LT.map (adj.counit.app St) ≫ T)) ≫
        R.map (G.map h) =
      R.map (G.map h) ≫
        R.map (adj.homEquiv _ _ (cT.hom.app (G.obj St') ≫ LT.map (adj.counit.app St') ≫ T')) := by
  rw [← R.map_comp, ← R.map_comp, ← adj.homEquiv_naturality_right,
    ← adj.homEquiv_naturality_left]
  congr 1
  have n1 := cT.hom.naturality (G.map h)
  have n2 := adj.counit.naturality h
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at n1 n2
  rw [Category.assoc, Category.assoc, hT, reassoc_of% n1, ← LT.map_comp_assoc,
    ← LT.map_comp_assoc, n2]

/-- Naturality of a semilinear transport `cPx⁻¹ ≫ E ≫ cxs ≫ Lx(A)` (as in `pointStalkAction`)
for a map `g` intertwining the maps `A` and compatible with the transports `E`. -/
theorem transport_naturality_aux {Lx : C ⥤ D} {LP : D ⥤ D} {Ls : C ⥤ C} {LPx Lxs : C ⥤ D}
    (cPx : LPx ≅ Lx ⋙ LP) (cxs : Lxs ≅ Ls ⋙ Lx) {K K' : C} (g : K ⟶ K')
    (E₁ : LPx.obj K ⟶ Lxs.obj K) (E₂ : LPx.obj K' ⟶ Lxs.obj K')
    (hE : E₁ ≫ Lxs.map g = LPx.map g ≫ E₂)
    (A₁ : Ls.obj K ⟶ K) (A₂ : Ls.obj K' ⟶ K') (hA : Ls.map g ≫ A₂ = A₁ ≫ g) :
    (cPx.inv.app K ≫ E₁ ≫ cxs.hom.app K ≫ Lx.map A₁) ≫ Lx.map g =
      LP.map (Lx.map g) ≫ cPx.inv.app K' ≫ E₂ ≫ cxs.hom.app K' ≫ Lx.map A₂ := by
  have n1 := cxs.hom.naturality g
  have n2 := cPx.inv.naturality g
  dsimp only [Functor.comp_obj, Functor.comp_map] at n1 n2
  rw [Category.assoc, Category.assoc, Category.assoc, ← Lx.map_comp, ← hA, Lx.map_comp,
    ← reassoc_of% n1, reassoc_of% hE, ← reassoc_of% n2]

/-- Applying a functor to both sides of an equation `a ≫ b = a' ≫ b'`. -/
theorem map_comp_map_eq_aux (R : C ⥤ D) {X Y Y' Z : C} {a : X ⟶ Y} {b : Y ⟶ Z} {a' : X ⟶ Y'}
    {b' : Y' ⟶ Z} (h : a ≫ b = a' ≫ b') : R.map a ≫ R.map b = R.map a' ≫ R.map b' := by
  rw [← R.map_comp, h, R.map_comp]

/-- Maps `Q (s (P g))` built from functors `P`, `Q` and a map `s` preserving identities preserve
identities. -/
theorem map_s_map_id_aux (P : C ⥤ D) {o : D → E} {E' : Type*} [Category E'] (Q : E ⥤ E')
    (s : ∀ {K K' : D}, (K ⟶ K') → (o K ⟶ o K')) (s_id : ∀ K, s (𝟙 K) = 𝟙 (o K)) (X : C) :
    Q.map (s (P.map (𝟙 X))) = 𝟙 _ := by
  rw [P.map_id, s_id, Q.map_id]

/-- Maps `Q (s (P g))` built from functors `P`, `Q` and a map `s` preserving compositions preserve
compositions. -/
theorem map_s_map_comp_aux (P : C ⥤ D) {o : D → E} {E' : Type*} [Category E'] (Q : E ⥤ E')
    (s : ∀ {K K' : D}, (K ⟶ K') → (o K ⟶ o K'))
    (s_comp : ∀ {K K' K'' : D} (g : K ⟶ K') (h : K' ⟶ K''), s (g ≫ h) = s g ≫ s h)
    {X Y Z : C} (g : X ⟶ Y) (h : Y ⟶ Z) :
    Q.map (s (P.map (g ≫ h))) = Q.map (s (P.map g)) ≫ Q.map (s (P.map h)) := by
  rw [P.map_comp, s_comp, Q.map_comp]

section Nested

variable {A₀ A₁ A₂ B₀ B₁ B₂ B₃ B₄ : Type*} [Category A₀] [Category A₁] [Category A₂]
  [Category B₀] [Category B₁] [Category B₂] [Category B₃] [Category B₄]

/-- Maps `Q₄ (Q₃ (Q₂ (Q₁ (s (P₂ (P₁ g))))))` built from functors and a map `s` preserving
identities preserve identities. -/
theorem nested_map_id_aux (P₁ : A₀ ⥤ A₁) (P₂ : A₁ ⥤ A₂) {o : A₂ → B₀}
    (s : ∀ {K K' : A₂}, (K ⟶ K') → (o K ⟶ o K')) (s_id : ∀ K, s (𝟙 K) = 𝟙 (o K))
    (Q₁ : B₀ ⥤ B₁) (Q₂ : B₁ ⥤ B₂) (Q₃ : B₂ ⥤ B₃) (Q₄ : B₃ ⥤ B₄) (X : A₀) :
    Q₄.map (Q₃.map (Q₂.map (Q₁.map (s (P₂.map (P₁.map (𝟙 X))))))) = 𝟙 _ := by
  rw [P₁.map_id, P₂.map_id, s_id, Q₁.map_id, Q₂.map_id, Q₃.map_id, Q₄.map_id]

/-- Maps `Q₄ (Q₃ (Q₂ (Q₁ (s (P₂ (P₁ g))))))` built from functors and a map `s` preserving
compositions preserve compositions. -/
theorem nested_map_comp_aux (P₁ : A₀ ⥤ A₁) (P₂ : A₁ ⥤ A₂) {o : A₂ → B₀}
    (s : ∀ {K K' : A₂}, (K ⟶ K') → (o K ⟶ o K'))
    (s_comp : ∀ {K K' K'' : A₂} (g : K ⟶ K') (h : K' ⟶ K''), s (g ≫ h) = s g ≫ s h)
    (Q₁ : B₀ ⥤ B₁) (Q₂ : B₁ ⥤ B₂) (Q₃ : B₂ ⥤ B₃) (Q₄ : B₃ ⥤ B₄) {X Y Z : A₀} (g : X ⟶ Y)
    (h : Y ⟶ Z) :
    Q₄.map (Q₃.map (Q₂.map (Q₁.map (s (P₂.map (P₁.map (g ≫ h))))))) =
      Q₄.map (Q₃.map (Q₂.map (Q₁.map (s (P₂.map (P₁.map g)))))) ≫
        Q₄.map (Q₃.map (Q₂.map (Q₁.map (s (P₂.map (P₁.map h)))))) := by
  rw [P₁.map_comp, P₂.map_comp, s_comp, Q₁.map_comp, Q₂.map_comp, Q₃.map_comp, Q₄.map_comp]

end Nested

end Abstract

section PointStalk

variable {k : Type u} [Field k] (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
  [MonObj Λ] [IsCommMonObj Λ]

/-- Transport along an equality of points commutes with the derived pullback of a map. -/
theorem eqToHom_comp_leftDerivedUpperStar_map {F : Type u} [CommRing F] {Y : Scheme.{u}}
    {y₁ y₂ : Spec (.of F) ⟶ Y} (h : y₁ = y₂)
    {C C' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ Y))} (g : C ⟶ C') :
    eqToHom (congrArg (fun y : Spec (.of F) ⟶ Y => (L((y)^*⟦Λ⟧)).obj C) h) ≫
        L((y₂)^*⟦Λ⟧).map g =
      L((y₁)^*⟦Λ⟧).map g ≫
        eqToHom (congrArg (fun y : Spec (.of F) ⟶ Y => (L((y)^*⟦Λ⟧)).obj C') h) := by
  subst h
  simp

variable {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

/-- The action on stalk coefficient complexes (`pointStalkAction`) is natural for a map of
complexes intertwining the action maps. -/
theorem pointStalkAction_comp_pointComplexMap
    {C C' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f)))}
    (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
    (act' : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C' ⟶ C')
    (g : C ⟶ C') {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (τ : F →+* F) (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x)
    (hg : L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map g ≫ act' σ hσ = act σ hσ ≫ g) :
    pointStalkAction Λ f C act x σ hσ τ hx ≫ pointComplexMap Λ (L((x)^*⟦Λ⟧).map g) =
      pointComplexMap Λ (L((x)^*⟦Λ⟧).map g) ≫ pointStalkAction Λ f C' act' x σ hσ τ hx :=
  pointStalkAction_naturality Λ x σ hσ τ hx act act' g hg.symm

end PointStalk

section FieldLift

variable (ℓ : ℕ) [Fact ℓ.Prime] (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω]
  [IsSepClosure K Ω]

/-- The stalk map of a morphism of lisse sheaves is the linear map underlying its image under the
monodromy functor. -/
theorem lisseStalkMap_eq_homEquiv {G H : ProEtale.LisseSheaf ℓ (Spec (.of K))} (g : G ⟶ H)
    (v : ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint K Ω) G) :
    lisseStalkMap ℓ K Ω g v =
      FiniteRepresentation.homEquiv _ _ ((fieldMonodromyFunctor ℓ K Ω).map g) v :=
  rfl

/-- The stalk map of a preimage, under the fully faithful monodromy functor, of a morphism of
representations is the underlying linear map of that morphism. -/
theorem lisseStalkMap_preimage [(fieldMonodromyFunctor ℓ K Ω).Full]
    {G H : ProEtale.LisseSheaf ℓ (Spec (.of K))}
    (f : (fieldMonodromyFunctor ℓ K Ω).obj G ⟶ (fieldMonodromyFunctor ℓ K Ω).obj H)
    (v : ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint K Ω) G) :
    lisseStalkMap ℓ K Ω ((fieldMonodromyFunctor ℓ K Ω).preimage f) v =
      FiniteRepresentation.homEquiv _ _ f v := by
  rw [lisseStalkMap_eq_homEquiv, Functor.map_preimage]

/-- **Lisse lifts of stalk functors over a field.** Let `M` assign to each object of a category
`C` a `Γ ℚ̄_ℓ`-module with a family of endomorphisms indexed by `Gal(Ω/K)`, and to each morphism a
map `m g`, functorially and intertwining the families. If each `M X` is a continuous finite-model
representation (`IsContinuousFiniteModelStalk`), then there are a functor `F` to the arithmetic
lisse sheaves on `Spec K` and `ℚ̄_ℓ`-linear identifications of the monodromy of `F X` with `M X`,
intertwining the actions and carrying the stalk maps of `F` to the maps `m g`. -/
theorem exists_fieldMonodromy_lift {C : Type v} [Category.{w} C]
    (M : C → ModuleCat.{u + 1} (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)))
    (act : ∀ X, Gal(Ω/K) → (M X ⟶ M X)) (m : ∀ {X Y : C}, (X ⟶ Y) → (M X ⟶ M Y))
    (m_id : ∀ X, m (𝟙 X) = 𝟙 _)
    (m_comp : ∀ {X Y Z : C} (g : X ⟶ Y) (h : Y ⟶ Z), m (g ≫ h) = m g ≫ m h)
    (m_act : ∀ {X Y : C} (g : X ⟶ Y) σ, act X σ ≫ m g = m g ≫ act Y σ)
    (hM : ∀ X, IsContinuousFiniteModelStalk ℓ (M X) (act X)) :
    ∃ (F : C ⥤ ProEtale.LisseSheaf ℓ (Spec (.of K)))
      (θ : ∀ X, fieldMonodromyRepresentation ℓ K Ω (F.obj X) ≃ₗ[PadicAlgCl ℓ]
        (localFourierStalkScalars ℓ).obj (M X)),
      (∀ X, IsLocalFourierStalkIdentification ℓ (act X)
        (fieldMonodromyRepresentation ℓ K Ω (F.obj X)) (θ X)) ∧
      ∀ (X Y : C) (g : X ⟶ Y) x,
        θ Y (lisseStalkMap ℓ K Ω (F.map g) x) =
          ((localFourierStalkScalars ℓ).map (m g)).hom (θ X x) := by
  classical
  obtain ⟨-, hfull, hfaith, hreach, -⟩ := (ladicFieldMonodromyStatement.{u, u + 1}).1 ℓ K Ω
  choose V hVc hVf e he hact using hM
  choose W hW using fun X => hreach (V X) (hVc X) (hVf X)
  let eL : ∀ X, V X ≃ₗ[PadicAlgCl ℓ] (localFourierStalkScalars ℓ).obj (M X) := fun X =>
    { toFun := e X
      invFun := (e X).symm
      map_add' := (e X).map_add
      map_smul' := he X
      left_inv := (e X).left_inv
      right_inv := (e X).right_inv }
  let θ : ∀ X, fieldMonodromyRepresentation ℓ K Ω (W X) ≃ₗ[PadicAlgCl ℓ]
      (localFourierStalkScalars ℓ).obj (M X) := fun X =>
    (hW X).some.toLinearEquiv.trans (eL X)
  have hθ : ∀ X, IsLocalFourierStalkIdentification ℓ (act X)
      (fieldMonodromyRepresentation ℓ K Ω (W X)) (θ X) := by
    intro X σ v
    change e X ((hW X).some ((fieldMonodromyRepresentation ℓ K Ω (W X)).representation σ v)) =
      (act X σ).hom (e X ((hW X).some v))
    rw [← hact X σ]
    congr 1
    exact LinearMap.congr_fun ((hW X).some.toIntertwiningMap.isIntertwining' σ) v
  have := hfull
  have := hfaith
  have ht : ∀ {X Y : C} (g : X ⟶ Y) (σ : Gal(Ω/K)) v,
      ((θ Y).symm.toLinearMap ∘ₗ ((localFourierStalkScalars ℓ).map (m g)).hom ∘ₗ
          (θ X).toLinearMap) ((fieldMonodromyRepresentation ℓ K Ω (W X)).representation σ v) =
        (fieldMonodromyRepresentation ℓ K Ω (W Y)).representation σ
          (((θ Y).symm.toLinearMap ∘ₗ ((localFourierStalkScalars ℓ).map (m g)).hom ∘ₗ
            (θ X).toLinearMap) v) := by
    intro X Y g σ v
    apply (θ Y).injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rw [hθ Y σ, LinearEquiv.apply_symm_apply, hθ X σ]
    exact congrArg (fun f => f.hom (θ X v)) (m_act g σ)
  let t : ∀ {X Y : C}, (X ⟶ Y) →
      ((fieldMonodromyFunctor ℓ K Ω).obj (W X) ⟶ (fieldMonodromyFunctor ℓ K Ω).obj (W Y)) :=
    fun {X Y} g => (FiniteRepresentation.homEquiv _ _).symm
      (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
        ((θ Y).symm.toLinearMap ∘ₗ ((localFourierStalkScalars ℓ).map (m g)).hom ∘ₗ
          (θ X).toLinearMap) (ht g))
  have ht_apply : ∀ {X Y : C} (g : X ⟶ Y) v,
      FiniteRepresentation.homEquiv _ _ (t g) v =
        (θ Y).symm (((localFourierStalkScalars ℓ).map (m g)).hom (θ X v)) := fun _ _ => rfl
  refine ⟨{ obj := W
            map := fun g => (fieldMonodromyFunctor ℓ K Ω).preimage (t g)
            map_id := fun X => ?_
            map_comp := fun g h => ?_ }, θ, hθ, ?_⟩
  · apply (fieldMonodromyFunctor ℓ K Ω).map_injective
    rw [Functor.map_preimage, CategoryTheory.Functor.map_id]
    apply (FiniteRepresentation.homEquiv _ _).injective
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_)
    change FiniteRepresentation.homEquiv _ _ (t (𝟙 X)) v = v
    rw [ht_apply, m_id, CategoryTheory.Functor.map_id]
    exact (θ X).symm_apply_apply v
  · apply (fieldMonodromyFunctor ℓ K Ω).map_injective
    rw [Functor.map_preimage, Functor.map_comp, Functor.map_preimage, Functor.map_preimage]
    apply (FiniteRepresentation.homEquiv _ _).injective
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_)
    change FiniteRepresentation.homEquiv _ _ (t (g ≫ h)) v =
      FiniteRepresentation.homEquiv _ _ (t h) (FiniteRepresentation.homEquiv _ _ (t g) v)
    rw [ht_apply, ht_apply, ht_apply, m_comp, Functor.map_comp, LinearEquiv.apply_symm_apply]
    rfl
  · intro X Y g x
    have h1 : lisseStalkMap ℓ K Ω ((fieldMonodromyFunctor ℓ K Ω).preimage (t g)) x =
        (θ Y).symm (((localFourierStalkScalars ℓ).map (m g)).hom (θ X x)) := by
      rw [lisseStalkMap_preimage]
      exact ht_apply g x
    exact (congrArg (θ Y) h1).trans ((θ Y).apply_symm_apply _)

/-- **Isomorphisms of functors to lisse sheaves over a field.** Two functors `F`, `F'` from a
category `C` to the arithmetic lisse sheaves on `Spec K` are isomorphic if there are
`ℚ̄_ℓ`-linear isomorphisms `e X` between the monodromy representations of `F X` and `F' X` that
intertwine the actions of `Gal(Ω/K)` and are natural for the stalk maps of `F` and `F'`. -/
theorem nonempty_iso_of_monodromy_equiv {C : Type v} [Category.{w} C]
    (F F' : C ⥤ ProEtale.LisseSheaf ℓ (Spec (.of K)))
    (e : ∀ X, fieldMonodromyRepresentation ℓ K Ω (F.obj X) ≃ₗ[PadicAlgCl ℓ]
      fieldMonodromyRepresentation ℓ K Ω (F'.obj X))
    (he : ∀ X σ v, e X ((fieldMonodromyRepresentation ℓ K Ω (F.obj X)).representation σ v) =
      (fieldMonodromyRepresentation ℓ K Ω (F'.obj X)).representation σ (e X v))
    (hnat : ∀ (X Y : C) (g : X ⟶ Y) v,
      e Y (lisseStalkMap ℓ K Ω (F.map g) v) = lisseStalkMap ℓ K Ω (F'.map g) (e X v)) :
    Nonempty (F ≅ F') := by
  obtain ⟨-, hfull, hfaith, -⟩ := (ladicFieldMonodromyStatement.{u, u + 1}).1 ℓ K Ω
  have := hfull
  have := hfaith
  let r : ∀ X, (fieldMonodromyFunctor ℓ K Ω).obj (F.obj X) ≅
      (fieldMonodromyFunctor ℓ K Ω).obj (F'.obj X) := fun X =>
    FiniteRepresentation.isoOfEquiv
      (Representation.Equiv.mk (e X) (fun σ => LinearMap.ext (he X σ)))
  refine ⟨NatIso.ofComponents (fun X => (fieldMonodromyFunctor ℓ K Ω).preimageIso (r X))
    (fun {X Y} g => ?_)⟩
  apply (fieldMonodromyFunctor ℓ K Ω).map_injective
  rw [Functor.map_comp, Functor.map_comp, Functor.preimageIso_hom, Functor.preimageIso_hom,
    Functor.map_preimage, Functor.map_preimage]
  apply (FiniteRepresentation.homEquiv _ _).injective
  exact Representation.IntertwiningMap.ext (LinearMap.ext fun v => hnat X Y g v)

/-- **Uniqueness of lifts over a field.** Two functors to arithmetic lisse sheaves on `Spec K`
whose monodromy representations are identified with the same family of modules `M X`, compatibly
with the same endomorphisms `act X σ` and the same maps `m g`, are isomorphic. -/
theorem nonempty_iso_of_fieldMonodromy_lift {C : Type v} [Category.{w} C]
    {M : C → ModuleCat.{u + 1} (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ))}
    {act : ∀ X, Gal(Ω/K) → (M X ⟶ M X)} {m : ∀ {X Y : C}, (X ⟶ Y) → (M X ⟶ M Y)}
    {F F' : C ⥤ ProEtale.LisseSheaf ℓ (Spec (.of K))}
    (θ : ∀ X, fieldMonodromyRepresentation ℓ K Ω (F.obj X) ≃ₗ[PadicAlgCl ℓ]
      (localFourierStalkScalars ℓ).obj (M X))
    (θ' : ∀ X, fieldMonodromyRepresentation ℓ K Ω (F'.obj X) ≃ₗ[PadicAlgCl ℓ]
      (localFourierStalkScalars ℓ).obj (M X))
    (hθ : ∀ X, IsLocalFourierStalkIdentification ℓ (act X)
      (fieldMonodromyRepresentation ℓ K Ω (F.obj X)) (θ X))
    (hθ' : ∀ X, IsLocalFourierStalkIdentification ℓ (act X)
      (fieldMonodromyRepresentation ℓ K Ω (F'.obj X)) (θ' X))
    (hmap : ∀ (X Y : C) (g : X ⟶ Y) x,
      θ Y (lisseStalkMap ℓ K Ω (F.map g) x) = ((localFourierStalkScalars ℓ).map (m g)).hom (θ X x))
    (hmap' : ∀ (X Y : C) (g : X ⟶ Y) x,
      θ' Y (lisseStalkMap ℓ K Ω (F'.map g) x) =
        ((localFourierStalkScalars ℓ).map (m g)).hom (θ' X x)) :
    Nonempty (F ≅ F') :=
  nonempty_iso_of_monodromy_equiv ℓ K Ω F F' (fun X => (θ X).trans (θ' X).symm)
    (fun X σ v => (θ' X).injective (by
      rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, hθ X σ v, hθ' X σ,
        LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]))
    (fun X Y g v => (θ' Y).injective
      (((θ' Y).apply_symm_apply _).trans ((hmap X Y g v).trans
        ((congrArg (fun w => ((localFourierStalkScalars ℓ).map (m g)).hom w)
          ((θ' X).apply_symm_apply (θ X v))).symm.trans (hmap' X Y g _).symm))))

end FieldLift

section LocalFourier

variable {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "DΛ[" X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))
local notation "η" => puncturedEnd k FourierEnd.zero

/-- The maps of degree-zero input complexes preserve identities. -/
theorem localFourierLisseInputMap_id {e : FourierEnd} (V : LocalFourierEndLisse k ℓ e) :
    localFourierLisseInputMap ℓ (𝟙 V) = 𝟙 _ :=
  map_s_map_id_aux (ProEtale.adicSheafEquivCondensedMod ℓ _).functor
    (DerivedCategory.singleFunctor _ 0) (fun g => g) (fun _ => rfl) V.obj

/-- The maps of degree-zero input complexes preserve compositions. -/
theorem localFourierLisseInputMap_comp {e : FourierEnd} {V V' V'' : LocalFourierEndLisse k ℓ e}
    (g : V ⟶ V') (h : V' ⟶ V'') :
    localFourierLisseInputMap ℓ (g ≫ h) =
      localFourierLisseInputMap ℓ g ≫ localFourierLisseInputMap ℓ h :=
  map_s_map_comp_aux (ProEtale.adicSheafEquivCondensedMod ℓ _).functor
    (DerivedCategory.singleFunctor _ 0) (fun g => g) (fun _ _ => rfl) g.hom h.hom

variable [Fintype k] [Fact (ringChar k ≠ ℓ)] (ψ : AddChar k (PadicAlgCl ℓ))
  (φ : LocalFourierPhase) (S : LocalFourierSystem k)

/-- The stalk maps of a compatible system preserve identities. -/
theorem localFourierStalkMap_id (C : DΛ[η]) : localFourierStalkMap ℓ ψ φ S (𝟙 C) = 𝟙 _ :=
  nested_map_id_aux _ _ (S.1.map Λ) (S.2.1.2.1 Λ) _ _ _ _ C

/-- The stalk maps of a compatible system preserve compositions. -/
theorem localFourierStalkMap_comp {C C' C'' : DΛ[η]} (g : C ⟶ C') (h : C' ⟶ C'') :
    localFourierStalkMap ℓ ψ φ S (g ≫ h) =
      localFourierStalkMap ℓ ψ φ S g ≫ localFourierStalkMap ℓ ψ φ S h :=
  nested_map_comp_aux _ _ (S.1.map Λ) (S.2.1.2.2 Λ) _ _ _ _ g h

/-- The stalk maps of a compatible system intertwine its arithmetic Galois actions. -/
theorem localFourierStalkAction_comp_stalkMap {C C' : DΛ[η]} (g : C ⟶ C')
    (σ : Gal(endGenericClosure k/endField k)) :
    localFourierStalkAction ℓ ψ φ S C σ ≫ localFourierStalkMap ℓ ψ φ S g =
      localFourierStalkMap ℓ ψ φ S g ≫ localFourierStalkAction ℓ ψ φ S C' σ :=
  map_comp_map_eq_aux (DerivedCategory.homologyFunctor _ 1)
    (pointStalkAction_comp_pointComplexMap Λ (localFourierChart k) _ _
      (S.1.map Λ (L((strictChartProjection (endStrictRingHom k) (localFourierChart k))^*⟦Λ⟧).map
        ((localFourierKernel ℓ ψ φ).map g)))
      (localFourierStrictPoint k) σ (strictRingGalois_comp_endStrictRingHom σ) _ _
      (S.2.2.1.2 Λ ((localFourierKernel ℓ ψ φ).map g) σ
        (strictRingGalois_comp_endStrictRingHom σ)))

/-- **Lisse lifts of local Fourier stalks.** Let `I` be a functor to the arithmetic lisse sheaves
at the end `e₁` such that, for every object `X`, the raw Fourier stalk of the phase `φ` on the
input `I X`, with the arithmetic Galois action of the system `S`, is a continuous finite-model
representation (`IsContinuousFiniteModelStalk`). Then there is a functor `F` to the arithmetic
lisse sheaves at any end `e₂` lifting the phase `φ` on the inputs `I`
(`IsLocalFourierLisseLift`). -/
theorem exists_isLocalFourierLisseLift {e₁ : FourierEnd} (e₂ : FourierEnd) {C : Type v}
    [Category.{w} C] (I : C ⥤ LocalFourierEndLisse k ℓ e₁)
    (hI : ∀ X, IsContinuousFiniteModelStalk ℓ
      (localFourierStalk ℓ ψ φ (localFourierInput ℓ (I.obj X)))
      (localFourierStalkAction ℓ ψ φ S (localFourierInput ℓ (I.obj X)))) :
    ∃ F : C ⥤ LocalFourierEndLisse k ℓ e₂, IsLocalFourierLisseLift ℓ ψ φ S I F := by
  obtain ⟨F, θ, hθ, hmap⟩ := exists_fieldMonodromy_lift ℓ (endField k) (endGenericClosure k)
    (fun X => localFourierStalk ℓ ψ φ (localFourierInput ℓ (I.obj X)))
    (fun X => localFourierStalkAction ℓ ψ φ S (localFourierInput ℓ (I.obj X)))
    (fun g => localFourierStalkMap ℓ ψ φ S (localFourierLisseInputMap ℓ (I.map g)))
    (fun X => by
      rw [I.map_id]
      exact (congrArg (localFourierStalkMap ℓ ψ φ S) (localFourierLisseInputMap_id ℓ _)).trans
        (localFourierStalkMap_id ℓ ψ φ S _))
    (fun g h => by
      rw [I.map_comp]
      exact (congrArg (localFourierStalkMap ℓ ψ φ S) (localFourierLisseInputMap_comp ℓ _ _)).trans
        (localFourierStalkMap_comp ℓ ψ φ S _ _))
    (fun g σ => localFourierStalkAction_comp_stalkMap ℓ ψ φ S _ σ) hI
  exact ⟨F, θ, hθ, hmap⟩

/-- A lisse lift of the local Fourier phase `φ` on the inputs `I`, for the system `S`, chosen
among those given by `exists_isLocalFourierLisseLift`; by
`nonempty_iso_of_isLocalFourierLisseLift`, every other lift is isomorphic to it. -/
def localFourierLisseLift {e₁ : FourierEnd} (e₂ : FourierEnd) {C : Type v} [Category.{w} C]
    (I : C ⥤ LocalFourierEndLisse k ℓ e₁)
    (hI : ∀ X, IsContinuousFiniteModelStalk ℓ
      (localFourierStalk ℓ ψ φ (localFourierInput ℓ (I.obj X)))
      (localFourierStalkAction ℓ ψ φ S (localFourierInput ℓ (I.obj X)))) :
    C ⥤ LocalFourierEndLisse k ℓ e₂ :=
  (exists_isLocalFourierLisseLift ℓ ψ φ S e₂ I hI).choose

/-- The chosen functor `localFourierLisseLift` lifts the phase `φ` on the inputs `I`. -/
theorem isLocalFourierLisseLift_localFourierLisseLift {e₁ : FourierEnd} (e₂ : FourierEnd)
    {C : Type v} [Category.{w} C] (I : C ⥤ LocalFourierEndLisse k ℓ e₁)
    (hI : ∀ X, IsContinuousFiniteModelStalk ℓ
      (localFourierStalk ℓ ψ φ (localFourierInput ℓ (I.obj X)))
      (localFourierStalkAction ℓ ψ φ S (localFourierInput ℓ (I.obj X)))) :
    IsLocalFourierLisseLift ℓ ψ φ S I (localFourierLisseLift ℓ ψ φ S e₂ I hI) :=
  (exists_isLocalFourierLisseLift ℓ ψ φ S e₂ I hI).choose_spec

/-- **Uniqueness of lisse lifts.** Two lisse lifts of the same phase `φ` on the same inputs `I`,
for the same system `S`, are isomorphic functors. -/
theorem nonempty_iso_of_isLocalFourierLisseLift {e₁ e₂ : FourierEnd} {C : Type v}
    [Category.{w} C] {I : C ⥤ LocalFourierEndLisse k ℓ e₁}
    {F F' : C ⥤ LocalFourierEndLisse k ℓ e₂} (hF : IsLocalFourierLisseLift ℓ ψ φ S I F)
    (hF' : IsLocalFourierLisseLift ℓ ψ φ S I F') : Nonempty (F ≅ F') := by
  obtain ⟨θ, hθ, hmap⟩ := hF
  obtain ⟨θ', hθ', hmap'⟩ := hF'
  exact nonempty_iso_of_fieldMonodromy_lift ℓ (endField k) (endGenericClosure k) θ θ' hθ hθ'
    hmap hmap'

end LocalFourier

end Langlands.Henniart.Laumon
