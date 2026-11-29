import Langlands.Correspondence.Laumon.NearbySpecialization
import Langlands.Tactic.ExactModProofs

/-!
# Naturality of specialization on the strict charts

The theorem `nearbySpecializationNaturality` proves `NearbySpecializationNaturalityStatement`.

On the strict chart the specialization map is the restriction to the special fibre of the unit of
`Lj^* ⊣ Rj_*` (`chartSpecialization_eq`). Each clause of the statement is a theorem of its own:
`chartSpecialization_naturality`, `chartSpecialization_unit`,
`chartSpecialization_pullbackExchange`, `chartSpecialization_pushforwardExchange`,
`nearbySpecialization_nearbyCyclesAction` and `chartSpecialization_extendScalars`. They follow
from lemmas on adjunctions and mates in arbitrary categories, applied with the exchange
transformations and the comparison isomorphisms replaced by variables that satisfy their
defining equations.

The types of the clause theorems for the exchange transformations and the arithmetic action agree
with the clauses of the statement up to the proofs nested in them, and the final theorem passes
from one to the other with `exact_mod_proofs`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section Abstract

private lemma map_comp_map_inv_aux {C D E : Type*} [Category C] [Category D] [Category E]
    (I : D ⥤ E) (R : C ⥤ D) {K : D} {Y : C} (u : K ⟶ R.obj Y) (e : Y ≅ Y)
    (he : e.hom = 𝟙 Y) : I.map (u ≫ R.map e.inv) = I.map u := by
  have : e.inv = 𝟙 Y :=
    calc e.inv = e.inv ≫ e.hom := by rw [he, Category.comp_id]
      _ = 𝟙 Y := e.inv_hom_id
  rw [this, CategoryTheory.Functor.map_id, Category.comp_id]

private lemma map_unit_naturality_aux {C D E : Type*} [Category C] [Category D] [Category E]
    {F : D ⥤ C} {G : C ⥤ D} (adj : F ⊣ G) (I : D ⥤ E) {K K' : D} (g : K ⟶ K') :
    I.map (adj.unit.app K) ≫ I.map (G.map (F.map g)) = I.map g ≫ I.map (adj.unit.app K') := by
  rw [← I.map_comp, ← I.map_comp]
  exact congrArg I.map (adj.unit_naturality g)

private lemma map_comp_map_hom_inv_aux {C D E : Type*} [Category C] [Category D] [Category E]
    (I : D ⥤ E) (R : C ⥤ D) {K : D} {Y Z : C} (u : K ⟶ R.obj Y) (e : Y ≅ Z) :
    I.map (u ≫ R.map (e.hom ≫ e.inv)) = I.map u := by
  rw [e.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]

private lemma pullbackExchange_aux {DT₂ DT₁ DG₂ DG₁ DS₂ DS₁ : Type*} [Category DT₂]
    [Category DT₁] [Category DG₂] [Category DG₁] [Category DS₂] [Category DS₁]
    {Lj₂ : DT₂ ⥤ DG₂} {Rj₂ : DG₂ ⥤ DT₂} {Lj₁ : DT₁ ⥤ DG₁} {Rj₁ : DG₁ ⥤ DT₁}
    {Lt : DT₂ ⥤ DT₁} {Lg : DG₂ ⥤ DG₁} {Li₂ : DT₂ ⥤ DS₂} {Li₁ : DT₁ ⥤ DS₁} {La' : DS₂ ⥤ DS₁}
    (Ψ₂ : DT₂ ⥤ DS₂) (Ψ₁ : DT₁ ⥤ DS₁) (ψ : Li₂ ⋙ La' ≅ Lt ⋙ Li₁) (α : Ψ₂ ⋙ La' ⟶ Lt ⋙ Ψ₁)
    (adj₂ : Lj₂ ⊣ Rj₂) (adj₁ : Lj₁ ⊣ Rj₁)
    (hΨ₂ : Ψ₂ = Lj₂ ⋙ Rj₂ ⋙ Li₂) (hΨ₁ : Ψ₁ = Lj₁ ⋙ Rj₁ ⋙ Li₁)
    (θ : Lt ⋙ Lj₁ ≅ Lj₂ ⋙ Lg) (θε : Lj₂ ⋙ Lg ≅ Lt ⋙ Lj₁) (hθε : θε = θ.symm)
    (hα : HEq α (Functor.whiskerLeft (Lj₂ ⋙ Rj₂) ψ.hom ≫
      Functor.whiskerRight (Functor.whiskerLeft Lj₂ (mateEquiv adj₂ adj₁ θ.hom) ≫
        Functor.whiskerRight θε.hom Rj₁) Li₁ :
          (Lj₂ ⋙ Rj₂ ⋙ Li₂) ⋙ La' ⟶ Lt ⋙ Lj₁ ⋙ Rj₁ ⋙ Li₁))
    (σ₂ : ∀ K, Li₂.obj K ⟶ Ψ₂.obj K)
    (hσ₂ : ∀ K, HEq (σ₂ K) (Li₂.map (adj₂.unit.app K) : Li₂.obj K ⟶ (Lj₂ ⋙ Rj₂ ⋙ Li₂).obj K))
    (σ₁ : ∀ K, Li₁.obj K ⟶ Ψ₁.obj K)
    (hσ₁ : ∀ K, HEq (σ₁ K) (Li₁.map (adj₁.unit.app K) : Li₁.obj K ⟶ (Lj₁ ⋙ Rj₁ ⋙ Li₁).obj K))
    (K : DT₂) :
    La'.map (σ₂ K) ≫ α.app K = ψ.hom.app K ≫ σ₁ (Lt.obj K) := by
  subst hΨ₂ hΨ₁ hθε
  obtain rfl := eq_of_heq hα
  obtain rfl : σ₂ = fun K ↦ Li₂.map (adj₂.unit.app K) := funext fun K ↦ eq_of_heq (hσ₂ K)
  obtain rfl : σ₁ = fun K ↦ Li₁.map (adj₁.unit.app K) := funext fun K ↦ eq_of_heq (hσ₁ K)
  have nat := ψ.hom.naturality (adj₂.unit.app K)
  simp only [Functor.comp_map] at nat
  have hu := unit_mateEquiv adj₂ adj₁ θ.hom K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  simp only [Functor.comp_obj, Functor.id_obj] at nat hu ⊢
  rw [reassoc_of% nat, ← Li₁.map_comp, reassoc_of% hu, ← Rj₁.map_comp, Iso.symm_hom,
    Iso.hom_inv_id_app]
  simp

private lemma pushforwardExchange_aux {DY DX DY' DX' : Type*} [Category DY] [Category DX]
    [Category DY'] [Category DX'] {F : DY ⥤ DX} {R : DX ⥤ DY} {F' : DY' ⥤ DX'}
    {R' : DX' ⥤ DY'} (adj : F ⊣ R) (adj' : F' ⊣ R') {I₂ Ψ₂ : DY ⥤ DY'} {I₁ Ψ₁ : DX ⥤ DX'}
    (α : Ψ₂ ⋙ F' ⟶ F ⋙ Ψ₁) (χ : R ⋙ Ψ₂ ⟶ Ψ₁ ⋙ R') (hχ : χ = mateEquiv adj adj' α)
    (β : I₂ ⋙ F' ⟶ F ⋙ I₁) (σ₂ : ∀ K, I₂.obj K ⟶ Ψ₂.obj K)
    (σ₁ : ∀ E, I₁.obj E ⟶ Ψ₁.obj E)
    (hσ₁ : ∀ {E E' : DX} (g : E ⟶ E'), σ₁ E ≫ Ψ₁.map g = I₁.map g ≫ σ₁ E')
    (h : ∀ K, F'.map (σ₂ K) ≫ α.app K = β.app K ≫ σ₁ (F.obj K))
    (μ : R ⋙ I₂ ⟶ I₁ ⋙ R') (hμ : μ = mateEquiv adj adj' β) (E : DX) :
    σ₂ (R.obj E) ≫ χ.app E = μ.app E ≫ R'.map (σ₁ E) := by
  subst hχ hμ
  apply (adj'.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc, mateEquiv_counit, adj'.counit_naturality,
    reassoc_of% (mateEquiv_counit adj adj' β E), reassoc_of% (h (R.obj E)), hσ₁]
  rfl

private lemma comp_comp_aux {C : Type*} [Category C] {P Q R S T V : C} {x : P ⟶ Q}
    {y : Q ⟶ R} {z : R ⟶ T} {u : P ⟶ S} {v : S ⟶ R} {w : S ⟶ V} {t : V ⟶ T}
    (hxy : x ≫ y = u ≫ v) (hvz : v ≫ z = w ≫ t) : x ≫ y ≫ z = u ≫ w ≫ t := by
  rw [← Category.assoc, hxy, Category.assoc, hvz]

private lemma coefficient_aux {DT DG DS DT' DG' DS' : Type*} [Category DT] [Category DG]
    [Category DS] [Category DT'] [Category DG'] [Category DS']
    {Lj : DT ⥤ DG} {Rj : DG ⥤ DT} {Lj' : DT' ⥤ DG'} {Rj' : DG' ⥤ DT'}
    {Li : DT ⥤ DS} {Li' : DT' ⥤ DS'} {TT : DT ⥤ DT'} {TG : DG ⥤ DG'} {TS : DS ⥤ DS'}
    (Ψ : DT ⥤ DS) (Ψ' : DT' ⥤ DS') (ιi : Li ⋙ TS ≅ TT ⋙ Li')
    (adj : Lj ⊣ Rj) (adj' : Lj' ⊣ Rj') (hΨ : Ψ = Lj ⋙ Rj ⋙ Li) (hΨ' : Ψ' = Lj' ⋙ Rj' ⋙ Li')
    (ιj : Lj ⋙ TG ≅ TT ⋙ Lj') (ιε : Lj ⋙ TG ≅ TT ⋙ Lj') (hιε : ιε = ιj)
    (π : Rj ⋙ TT ⟶ TG ⋙ Rj') (hπ : π = mateEquiv adj adj' ιj.inv)
    (σ : ∀ K, Li.obj K ⟶ Ψ.obj K)
    (hσ : ∀ K, HEq (σ K) (Li.map (adj.unit.app K) : Li.obj K ⟶ (Lj ⋙ Rj ⋙ Li).obj K))
    (σ' : ∀ K, Li'.obj K ⟶ Ψ'.obj K)
    (hσ' : ∀ K, HEq (σ' K) (Li'.map (adj'.unit.app K) : Li'.obj K ⟶ (Lj' ⋙ Rj' ⋙ Li').obj K))
    (K : DT) (c : TS.obj (Ψ.obj K) ⟶ Ψ'.obj (TT.obj K))
    (hc : HEq c (ιi.hom.app (Rj.obj (Lj.obj K)) ≫ Li'.map (π.app (Lj.obj K)) ≫
        Li'.map (Rj'.map (ιε.hom.app K)) :
          TS.obj ((Lj ⋙ Rj ⋙ Li).obj K) ⟶ (Lj' ⋙ Rj' ⋙ Li').obj (TT.obj K))) :
    TS.map (σ K) ≫ c = ιi.hom.app K ≫ σ' (TT.obj K) := by
  subst hΨ hΨ' hιε hπ
  obtain rfl := eq_of_heq hc
  obtain rfl : σ = fun K ↦ Li.map (adj.unit.app K) := funext fun K ↦ eq_of_heq (hσ K)
  obtain rfl : σ' = fun K ↦ Li'.map (adj'.unit.app K) := funext fun K ↦ eq_of_heq (hσ' K)
  have nat := ιi.hom.naturality (adj.unit.app K)
  simp only [Functor.comp_map] at nat
  have hu := unit_mateEquiv adj adj' ιε.inv K
  simp only [Functor.comp_obj, Functor.id_obj] at nat hu ⊢
  rw [reassoc_of% nat, ← Li'.map_comp, ← Li'.map_comp, ← Category.assoc, hu]
  simp

end Abstract

variable {k : Type u} [Field k]
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

/-- On the chart, specialization is the restriction to the special fibre of the unit of
`Lj^* ⊣ Rj_*`. -/
theorem chartSpecialization_eq
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :
    chartSpecialization Λ f K =
      L(((traitNearbyModel ι f).i)^*⟦Λ⟧).map
        ((derivedUpperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j).unit.app K) :=
  map_comp_map_inv_aux _ _ _ _
    (leftDerivedUpperStarCompOfEq_hom_app_comp_map_leftDerivedUpperStarId_self Λ
      (Category.comp_id (traitNearbyModel ι f).j) K)

/-- Specialization on the chart is natural in the complex. -/
theorem chartSpecialization_naturality
    {K K' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))} (g : K ⟶ K') :
    chartSpecialization Λ f K ≫ ((traitNearbyModel ι f).nearbyCycles Λ).map g =
      L(((traitNearbyModel ι f).i)^*⟦Λ⟧).map g ≫ chartSpecialization Λ f K' := by
  rw [chartSpecialization_eq, chartSpecialization_eq]
  exact map_unit_naturality_aux (derivedUpperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j)
    L(((traitNearbyModel ι f).i)^*⟦Λ⟧) g

/-- At the tensor unit, specialization on the chart is the specialization unit of the model. -/
theorem chartSpecialization_unit :
    (traitNearbyModel ι f).unit Λ =
      (leftDerivedUpperStarUnitIso Λ (traitNearbyModel ι f).i).inv ≫
        chartSpecialization Λ f (𝟙_ _) := by
  rw [chartSpecialization_eq]
  exact congrArg (_ ≫ ·) (map_comp_map_hom_inv_aux _ _ _
    (leftDerivedUpperStarUnitIso Λ (traitNearbyModel ι f).j))

/-- Specialization on the charts commutes with the pullback exchange of a morphism of models. -/
theorem chartSpecialization_pullbackExchange {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂]
    {ι₁ : A₁ →+* endStrictRing k} {ι₂ : A₂ →+* endStrictRing k} {X₁ X₂ : Scheme.{u}}
    (f₁ : X₁ ⟶ Spec (.of A₁)) (f₂ : X₂ ⟶ Spec (.of A₂))
    {a : strictChart ι₁ f₁ ⟶ strictChart ι₂ f₂}
    {a' : strictChartSpecial ι₁ f₁ ⟶ strictChartSpecial ι₂ f₂}
    (φ : (traitNearbyModel ι₁ f₁).Hom (traitNearbyModel ι₂ f₂) a a') (hφ : φ.total = a)
    (sq : CommSq (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
      (strictChart ι₂ f₂)) Ab.{u + 1}) (condensedRingObj Λ (strictChart ι₂ f₂)))) :
    L((a')^*⟦Λ⟧).map (chartSpecialization Λ f₂ K) ≫ (φ.pullbackExchange Λ).app K =
      (pullbackSquareComparison Λ sq).hom.app K ≫
        chartSpecialization Λ f₁ (L((a)^*⟦Λ⟧).obj K) := by
  obtain ⟨t, g, hj, hi, hε⟩ := φ
  change t = a at hφ
  subst a
  generalize hα : NearbyCyclesModel.Hom.pullbackExchange Λ
    (⟨t, g, hj, hi, hε⟩ : (traitNearbyModel ι₁ f₁).Hom (traitNearbyModel ι₂ f₂) t a') = α
  generalize hψ : pullbackSquareComparison Λ sq = ψ
  have h := pullbackExchange_aux
      ((traitNearbyModel ι₂ f₂).nearbyCycles Λ) ((traitNearbyModel ι₁ f₁).nearbyCycles Λ) ψ α
      (derivedUpperStarLowerStarAdjunction Λ (traitNearbyModel ι₂ f₂).j)
      (derivedUpperStarLowerStarAdjunction Λ (traitNearbyModel ι₁ f₁).j) rfl rfl
      (pullbackSquareComparison Λ ⟨hj⟩)
      (pullbackSquareComparison Λ ⟨hε.symm⟩) (pullbackSquareComparison_flip Λ ⟨hj⟩)
      (by subst hα hψ; exact HEq.rfl)
      (chartSpecialization Λ f₂) (fun K ↦ heq_of_eq (chartSpecialization_eq Λ f₂ K))
      (chartSpecialization Λ f₁) (fun K ↦ heq_of_eq (chartSpecialization_eq Λ f₁ K)) K
  exact h

/-- The pushforward exchange statement with the exchange transformations and the comparison of
the square abstracted, so that only their defining equations are used. -/
private theorem chartSpecialization_pushforwardExchange_core {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂]
    {ι₁ : A₁ →+* endStrictRing k} {ι₂ : A₂ →+* endStrictRing k} {X₁ X₂ : Scheme.{u}}
    (f₁ : X₁ ⟶ Spec (.of A₁)) (f₂ : X₂ ⟶ Spec (.of A₂))
    {a : strictChart ι₁ f₁ ⟶ strictChart ι₂ f₂}
    {a' : strictChartSpecial ι₁ f₁ ⟶ strictChartSpecial ι₂ f₂}
    (φ : (traitNearbyModel ι₁ f₁).Hom (traitNearbyModel ι₂ f₂) a a') (hφ : φ.total = a)
    (sq : CommSq (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
      (strictChart ι₁ f₁)) Ab.{u + 1}) (condensedRingObj Λ (strictChart ι₁ f₁))))
    (χ : _) (hχ' : χ = φ.pushforwardExchange Λ) (α : _) (hα : α = φ.pullbackExchange Λ)
    (ψ : _) (hψ : ψ = pullbackSquareComparison Λ sq)
    (μ : _) (hμ : μ = mateEquiv (derivedUpperStarLowerStarAdjunction Λ a)
      (derivedUpperStarLowerStarAdjunction Λ a') ψ.hom) :
    chartSpecialization Λ f₂ (R((a)_*⟦Λ⟧).obj K) ≫ χ.app K =
      μ.app K ≫ R((a')_*⟦Λ⟧).map (chartSpecialization Λ f₁ K) := by
  have hχ : χ = mateEquiv (derivedUpperStarLowerStarAdjunction Λ a)
      (derivedUpperStarLowerStarAdjunction Λ a') α := by
    subst hχ' hα
    rfl
  have h3a : ∀ K, L((a')^*⟦Λ⟧).map (chartSpecialization Λ f₂ K) ≫ α.app K =
      ψ.hom.app K ≫ chartSpecialization Λ f₁ (L((a)^*⟦Λ⟧).obj K) := by
    subst hα hψ
    exact chartSpecialization_pullbackExchange Λ f₁ f₂ φ hφ sq
  exact pushforwardExchange_aux (derivedUpperStarLowerStarAdjunction Λ a)
    (derivedUpperStarLowerStarAdjunction Λ a') α χ hχ ψ.hom (chartSpecialization Λ f₂)
    (chartSpecialization Λ f₁) (fun g ↦ chartSpecialization_naturality Λ f₁ g) h3a μ hμ K

/-- Specialization on the charts commutes with the pushforward exchange of a morphism of models. -/
theorem chartSpecialization_pushforwardExchange {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂]
    {ι₁ : A₁ →+* endStrictRing k} {ι₂ : A₂ →+* endStrictRing k} {X₁ X₂ : Scheme.{u}}
    (f₁ : X₁ ⟶ Spec (.of A₁)) (f₂ : X₂ ⟶ Spec (.of A₂))
    {a : strictChart ι₁ f₁ ⟶ strictChart ι₂ f₂}
    {a' : strictChartSpecial ι₁ f₁ ⟶ strictChartSpecial ι₂ f₂}
    (φ : (traitNearbyModel ι₁ f₁).Hom (traitNearbyModel ι₂ f₂) a a') (hφ : φ.total = a)
    (sq : CommSq (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
      (strictChart ι₁ f₁)) Ab.{u + 1}) (condensedRingObj Λ (strictChart ι₁ f₁)))) :
    chartSpecialization Λ f₂ (R((a)_*⟦Λ⟧).obj K) ≫ (φ.pushforwardExchange Λ).app K =
      (mateEquiv (derivedUpperStarLowerStarAdjunction Λ a)
          (derivedUpperStarLowerStarAdjunction Λ a')
          (pullbackSquareComparison Λ sq).hom).app K ≫
        R((a')_*⟦Λ⟧).map (chartSpecialization Λ f₁ K) :=
  chartSpecialization_pushforwardExchange_core Λ f₁ f₂ φ hφ sq K _ rfl _ rfl _ rfl _ rfl

/-- The arithmetic action statement with the action and the comparison of the square of special
fibres abstracted, so that only their defining equations are used. -/
private theorem nearbySpecialization_nearbyCyclesAction_core
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (act : _) (hact : act = nearbyCyclesAction Λ f B σ hσ)
    (ψ : _) (hψ : ψ = pullbackSquareComparison Λ (traitNearbyModelGalois f σ hσ).commSq_i) :
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (nearbySpecialization Λ f B) ≫ act =
      ψ.hom.app _ ≫
        L(((traitNearbyModel ι f).i)^*⟦Λ⟧).map
          ((leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection σ hσ)).inv.app B) ≫
        nearbySpecialization Λ f B := by
  obtain ⟨α, hα⟩ : ∃ α, (traitNearbyModelGalois f σ hσ).pullbackExchange Λ = α := ⟨_, rfl⟩
  have hact' : act = α.app (strictChartPullback Λ ι f B) ≫
      ((traitNearbyModel ι f).nearbyCycles Λ).map
        ((leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection σ hσ)).inv.app B) := by
    subst hact hα
    rfl
  subst hact'
  have h1 := pullbackExchange_aux
      ((traitNearbyModel ι f).nearbyCycles Λ) ((traitNearbyModel ι f).nearbyCycles Λ) ψ α
      (derivedUpperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j)
      (derivedUpperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j) rfl rfl
      (pullbackSquareComparison Λ ⟨(traitNearbyModelGalois f σ hσ).comm_j⟩)
      (pullbackSquareComparison Λ ⟨(traitNearbyModelGalois f σ hσ).comm_ε.symm⟩)
      (pullbackSquareComparison_flip Λ ⟨(traitNearbyModelGalois f σ hσ).comm_j⟩)
      (by subst hα hψ; exact HEq.rfl)
      (chartSpecialization Λ f) (fun K ↦ heq_of_eq (chartSpecialization_eq Λ f K))
      (chartSpecialization Λ f) (fun K ↦ heq_of_eq (chartSpecialization_eq Λ f K))
      (strictChartPullback Λ ι f B)
  have h2 := chartSpecialization_naturality Λ f
    ((leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection σ hσ)).inv.app B)
  exact comp_comp_aux h1 h2

/-- Specialization is compatible with the arithmetic action of `σ` on the nearby cycles. -/
theorem nearbySpecialization_nearbyCyclesAction
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι) :
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (nearbySpecialization Λ f B) ≫
        nearbyCyclesAction Λ f B σ hσ =
      (pullbackSquareComparison Λ (traitNearbyModelGalois f σ hσ).commSq_i).hom.app _ ≫
        L(((traitNearbyModel ι f).i)^*⟦Λ⟧).map
          ((leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection σ hσ)).inv.app B) ≫
        nearbySpecialization Λ f B :=
  nearbySpecialization_nearbyCyclesAction_core Λ f B σ hσ _ rfl _ rfl

section Coefficients

variable {Λ} {Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ'] [IsCommMonObj Λ']
  (a : Λ ⟶ Λ') [IsMonHom a]

/-- The coefficient statement with the comparison isomorphisms, the push comparison and the
coefficient map of the nearby cycles abstracted, so that only their defining equations are used. -/
private theorem chartSpecialization_extendScalars_core
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f))))
    (ιi : _) (hιi : ιi = derivedUpperStarExtendScalarsIso a (traitNearbyModel ι f).i)
    (ιε : _) (hιε : ιε = derivedUpperStarExtendScalarsIso a (traitNearbyModel ι f).ε)
    (π : _) (hπ : π = derivedUpperStarExtendScalarsPushHom a (traitNearbyModel ι f).j)
    (cm : _) (hcm : cm = chartNearbyCyclesCoefficientMap f a K) :
    (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map
        (chartSpecialization Λ f K) ≫ cm =
      ιi.hom.app K ≫
        chartSpecialization Λ' f ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj K) := by
  have hcm' : cm = ιi.hom.app
        (R(((traitNearbyModel ι f).j)_*⟦Λ⟧).obj (L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).obj K)) ≫
      L(((traitNearbyModel ι f).i)^*⟦Λ'⟧).map (π.app (L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).obj K)) ≫
      L(((traitNearbyModel ι f).i)^*⟦Λ'⟧).map
        (R(((traitNearbyModel ι f).j)_*⟦Λ'⟧).map (ιε.hom.app K)) := by
    subst hcm hιi hιε hπ
    rfl
  have hιε' : ιε = derivedUpperStarExtendScalarsIso a (traitNearbyModel ι f).j := by
    subst hιε
    rfl
  have hπ' : π = mateEquiv (derivedUpperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j)
      (derivedUpperStarLowerStarAdjunction Λ' (traitNearbyModel ι f).j)
      (derivedUpperStarExtendScalarsIso a (traitNearbyModel ι f).j).inv := by
    subst hπ
    rfl
  exact coefficient_aux ((traitNearbyModel ι f).nearbyCycles Λ)
    ((traitNearbyModel ι f).nearbyCycles Λ') ιi
    (derivedUpperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j)
    (derivedUpperStarLowerStarAdjunction Λ' (traitNearbyModel ι f).j) rfl rfl
    (derivedUpperStarExtendScalarsIso a (traitNearbyModel ι f).j) ιε hιε' π hπ'
    (chartSpecialization Λ f) (fun K ↦ heq_of_eq (chartSpecialization_eq Λ f K))
    (chartSpecialization Λ' f) (fun K ↦ heq_of_eq (chartSpecialization_eq Λ' f K))
    K cm (heq_of_eq hcm')

/-- Specialization on the chart is compatible with derived extension of coefficients. -/
theorem chartSpecialization_extendScalars
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :
    (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map
        (chartSpecialization Λ f K) ≫ chartNearbyCyclesCoefficientMap f a K =
      (derivedUpperStarExtendScalarsIso a (traitNearbyModel ι f).i).hom.app K ≫
        chartSpecialization Λ' f ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj K) :=
  chartSpecialization_extendScalars_core f a K _ rfl _ rfl _ rfl _ rfl

end Coefficients

/-- Specialization on the strict charts is natural in the complex and compatible with the tensor
unit, the exchange transformations of morphisms of models, the arithmetic action, and derived
extension of coefficients. -/
theorem nearbySpecializationNaturality : NearbySpecializationNaturalityStatement.{u} := by
  intro Λ _ _ k _
  refine ⟨fun _ _ _ _ f _ _ g ↦ chartSpecialization_naturality Λ f g,
    fun _ _ _ _ f ↦ chartSpecialization_unit Λ f, ?_, ?_,
    fun _ _ _ a _ _ _ _ _ f K ↦ chartSpecialization_extendScalars f a K⟩
  · intro A₁ A₂ _ _ ι₁ ι₂ X₁ X₂ f₁ f₂ a a' φ hφ sq
    constructor
    · exact_mod_proofs chartSpecialization_pullbackExchange Λ f₁ f₂ φ hφ sq
    · exact_mod_proofs chartSpecialization_pushforwardExchange Λ f₁ f₂ φ hφ sq
  · intro A _ ι X f B σ hσ
    exact_mod_proofs nearbySpecialization_nearbyCyclesAction Λ f B σ hσ

end Langlands.Henniart.Laumon
