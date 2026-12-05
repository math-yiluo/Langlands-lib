import Langlands.Correspondence.Laumon.DeckBaseChange
import Langlands.Correspondence.Laumon.DerivedPullbackCoherence
import Langlands.Correspondence.Laumon.PointStalkGalois
import Langlands.Tactic.AbstractDefinitionalEquality
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.DualizingFieldChange.Tensor

/-!
# Restriction of a direct image to a point

The restriction along a point over another point uses the adjunction counit. If a
map into the direct image intertwines the actions through base change, the
restriction also intertwines the actions on the stalk complexes.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open Lean Meta Elab _root_.Lean.Elab.Tactic in
/-- Check an application of an abstract adjunction lemma separately from the scheme identities. -/
local elab "exact_aux " e:term : tactic => withMainContext do
  let g ← getMainGoal
  let gt ← instantiateMVars (← g.getType)
  let v ← Term.elabTermEnsuringType e gt
  Term.synthesizeSyntheticMVarsNoPostponing
  let v ← instantiateMVars v
  if v.hasExprMVar then throwError "exact_aux: the term has unassigned metavariables"
  g.assign (← mkAuxTheorem gt v)
  replaceMainGoal []

section Adjunction

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D]
  {L : C₂ ⥤ C₁} {R : C₁ ⥤ C₂} (adj : L ⊣ R)
  {P₁ : C₁ ⥤ D} {P₂ : C₂ ⥤ D} (θ : P₂ ≅ L ⋙ P₁)
  {M M' : C₁} {N N' : C₂}

/-- Naturality of the map from the pullback of a direct image to the further pullback of
the original object along the adjunction counit. -/
theorem pullback_counit_naturality
    (m : N ⟶ R.obj M) (m' : N' ⟶ R.obj M') (α : M ⟶ M') (β : N ⟶ N')
    (hm : m ≫ R.map α = β ≫ m') :
    (P₂.map m ≫ θ.hom.app (R.obj M) ≫ P₁.map (adj.counit.app M)) ≫ P₁.map α =
      P₂.map β ≫ P₂.map m' ≫ θ.hom.app (R.obj M') ≫ P₁.map (adj.counit.app M') := by
  have hε := adj.counit.naturality α
  simp only [Functor.comp_map, Functor.id_map] at hε
  have hθ := θ.hom.naturality (R.map α)
  simp only [Functor.comp_map] at hθ
  simp only [Category.assoc]
  rw [← P₁.map_comp, ← hε, P₁.map_comp, ← reassoc_of% hθ,
    ← P₂.map_comp_assoc, hm, P₂.map_comp_assoc]

/-- Compatibility of adjoint transposition and pullback with an intertwining equation
through the exchange morphism of an adjunction. -/
private theorem pullback_counit_intertwines
    {A₁ : C₁ ⥤ C₁} {A₂ : C₂ ⥤ C₂} {H : D ⥤ D}
    (ρ₁ : A₁ ⋙ P₁ ≅ P₁ ⋙ H) (ρ₂ : A₂ ⋙ P₂ ≅ P₂ ⋙ H) (ρ : A₂ ⋙ L ≅ L ⋙ A₁)
    (hθ : θ.hom.app (A₂.obj N) ≫ P₁.map (ρ.hom.app N) ≫ ρ₁.hom.app (L.obj N) =
      ρ₂.hom.app N ≫ H.map (θ.hom.app N))
    (m : N ⟶ R.obj M) (α : A₁.obj M ⟶ M) (β : A₂.obj N ⟶ N)
    (b : A₂.obj (R.obj M) ⟶ R.obj (A₁.obj M))
    (hb : L.map b ≫ adj.counit.app (A₁.obj M) =
      ρ.hom.app (R.obj M) ≫ A₁.map (adj.counit.app M))
    (hm : A₂.map m ≫ b ≫ R.map α = β ≫ m) :
    let r := P₂.map m ≫ θ.hom.app (R.obj M) ≫ P₁.map (adj.counit.app M)
    H.map r ≫ ρ₁.inv.app M ≫ P₁.map α = ρ₂.inv.app N ≫ P₂.map β ≫ r := by
  let m₀ := L.map m ≫ adj.counit.app M
  have hε := adj.counit.naturality α
  simp only [Functor.comp_map, Functor.id_map] at hε
  have hρ := ρ.hom.naturality m
  simp only [Functor.comp_map] at hρ
  have hm₀ : ρ.hom.app N ≫ A₁.map m₀ ≫ α = L.map β ≫ m₀ := by
    dsimp only [m₀]
    rw [← L.map_comp_assoc, ← hm]
    simp only [Functor.map_comp, Category.assoc]
    rw [hε, reassoc_of% hb, ← reassoc_of% hρ]
  have hn := θ.hom.naturality m
  simp only [Functor.comp_map] at hn
  have hr : P₂.map m ≫ θ.hom.app (R.obj M) ≫ P₁.map (adj.counit.app M) =
      θ.hom.app N ≫ P₁.map m₀ := by
    rw [reassoc_of% hn, ← P₁.map_comp]
  have hn₁ := ρ₁.hom.naturality m₀
  simp only [Functor.comp_map] at hn₁
  have hn₂ := θ.hom.naturality β
  simp only [Functor.comp_map] at hn₂
  dsimp only
  rw [hr, ← cancel_epi (ρ₂.hom.app N)]
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [← reassoc_of% hθ, ← reassoc_of% hn₁, Iso.hom_inv_id_app_assoc,
    ← P₁.map_comp, ← P₁.map_comp, hm₀, P₁.map_comp, ← reassoc_of% hn₂]

/-- Transposing the transport morphism along the adjunction for sections carries
an intertwining equation on the point to one on the sections. -/
private theorem sections_intertwines {E : Type*} [Category E]
    {P : E ⥤ D} {Q : D ⥤ E} (a : P ⊣ Q) (H : D ⥤ D) (ϕ : P ≅ P ⋙ H)
    {C C' : D} (r : C ⟶ C') (s : H.obj C ⟶ C) (s' : H.obj C' ⟶ C')
    (h : H.map r ≫ s' = s ≫ r) :
    Q.map r ≫ a.homEquiv _ _ (ϕ.hom.app _ ≫ H.map (a.counit.app C') ≫ s') =
      a.homEquiv _ _ (ϕ.hom.app _ ≫ H.map (a.counit.app C) ≫ s) ≫ Q.map r := by
  rw [← a.homEquiv_naturality_left, ← a.homEquiv_naturality_right]
  congr 1
  have hϕ := ϕ.hom.naturality (Q.map r)
  have hε := a.counit.naturality r
  simp only [Functor.comp_map, Functor.id_map] at hϕ hε
  rw [reassoc_of% hϕ, ← H.map_comp_assoc, hε, H.map_comp_assoc, h]
  simp only [Category.assoc]

end Adjunction

section Schemes

variable {k A : Type u} [Field k] [CommRing A] {ι : A →+* endStrictRing k}
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

set_option hygiene false in
local notation "𝔻(" X ")" =>
  DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))

local notation "sections" => Functor.rightDerivedFunctor (condensedRingCoefficientSections Λ specZ)

variable {F : Type u} [CommRing F]

local notation "P" => Spec (CommRingCat.of F)
local notation "z" => toSpecZ P

/-- The map on sections induced by a map from the pullback along an endomorphism of a point. -/
def pointSectionsAction (d : P ⟶ P) {C : 𝔻(P)}
    (s : L((d)^*⟦Λ⟧).obj C ⟶ C) :=
  let adj := derivedUpperStarLowerStarAdjunction Λ z
  (sections).map (adj.homEquiv _ _
    ((leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ d)).hom.app _
      ≫ L((d)^*⟦Λ⟧).map (adj.counit.app C) ≫ s))

/-- An intertwining map on the point induces an intertwining map on its stalk complex. -/
theorem pointSectionsAction_naturality (d : P ⟶ P) {C C' : 𝔻(P)}
    (r : C ⟶ C') (s : L((d)^*⟦Λ⟧).obj C ⟶ C) (s' : L((d)^*⟦Λ⟧).obj C' ⟶ C')
    (h : L((d)^*⟦Λ⟧).map r ≫ s' = s ≫ r) :
    (sections).map (R((z)_*⟦Λ⟧).map r) ≫ pointSectionsAction Λ d s' =
      pointSectionsAction Λ d s ≫ (sections).map (R((z)_*⟦Λ⟧).map r) := by
  simp only [pointSectionsAction, ← Functor.map_comp]
  apply congrArg (sections).map
  exact_aux sections_intertwines (derivedUpperStarLowerStarAdjunction Λ z)
    L((d)^*⟦Λ⟧) (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ d)) r s s' h

/-- The point action is the map on sections induced by the semilinear transport. -/
theorem pointStalkAction_eq_sectionsAction
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) (C : 𝔻(strictChartSpecial ι f))
    (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
    (x : P ⟶ strictChartSpecial ι f) (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) (τ : F →+* F)
    (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x) :
    pointStalkAction Λ f C act x σ hσ τ hx =
      pointSectionsAction Λ (Spec.map (CommRingCat.ofHom τ))
        (pointStalkSemilinearTransport Λ C act x σ hσ τ hx) :=
  pointStalkAction_eq_transport Λ C act x σ hσ τ hx

end Schemes

section Iso

variable {C D : Type*} [Category C] [Category D]

/-- Replace an isomorphism by the inverse of the isomorphism it is the inverse of. -/
private theorem eq_inv_app_comp_of_eq_symm {F G : C ⥤ D} {K : C} {E : D} {e : F ≅ G}
    {e' : G ≅ F} {t : F.obj K ⟶ E} {m : G.obj K ⟶ E}
    (ht : t = e.hom.app K ≫ m) (he : e = e'.symm) : t = e'.inv.app K ≫ m := by
  subst he
  exact ht

/-- Two endomorphisms intertwined by a morphism after replacing them by equal ones. -/
private theorem comp_eq_comp_of_eq_of_eq {X Y : D} {f : X ⟶ Y} {a₁ b₁ : Y ⟶ Y}
    {a₂ b₂ : X ⟶ X} (e₁ : a₁ = b₁) (e₂ : a₂ = b₂) (n : f ≫ b₁ = b₂ ≫ f) :
    f ≫ a₁ = a₂ ≫ f := by
  subst e₁ e₂
  exact n

end Iso

section Schemes

variable {k A : Type u} [Field k] [CommRing A] {ι : A →+* endStrictRing k}
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

set_option hygiene false in
local notation "𝔻(" X ")" =>
  DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))

local notation "sections" => Functor.rightDerivedFunctor (condensedRingCoefficientSections Λ specZ)

variable {F : Type u} [CommRing F]

local notation "P" => Spec (CommRingCat.of F)
local notation "z" => toSpecZ P

open Lean Meta Elab _root_.Lean.Elab.Tactic in
/-- Check an equation between transports with the derived pullbacks, their compositors and the
pullback comparisons as parameters. -/
local elab "exact_transport " e:term : tactic => withMainContext do
  let g ← getMainGoal
  let value ← Term.elabTerm e none
  Term.synthesizeSyntheticMVarsNoPostponing
  let proof ← Langlands.Tactic.applyWithOpaque #[``CategoryTheory.Functor.leftDerivedFunctor,
    ``CategoryTheory.Functor.rightDerivedFunctor,
    ``AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarComp,
    ``AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    ``Langlands.Henniart.Laumon.pointStalkSemilinearTransport,
    ``Langlands.Henniart.Laumon.pointStalkSemilinearTransport_eq,
    ``AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison_flip] value
    (← g.getType)
  g.assign proof
  replaceMainGoal []

/-- The semilinear transport is the inverse comparison of the square `Spec τ ≫ x = x ≫ s_σ`
followed by the pullback of the action. -/
theorem pointStalkSemilinearTransport_eq_inv
    {X : Scheme.{u}} {f : X ⟶ Spec (.of A)} (C : 𝔻(strictChartSpecial ι f))
    (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
    (x : P ⟶ strictChartSpecial ι f) (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) (τ : F →+* F)
    (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x)
    (sq : CommSq (Spec.map (CommRingCat.ofHom τ)) x x (strictChartSpecialGalois f σ hσ)) :
    pointStalkSemilinearTransport Λ C act x σ hσ τ hx =
      (pullbackSquareComparison Λ sq).inv.app C ≫ L((x)^*⟦Λ⟧).map (act σ hσ) := by
  exact_transport eq_inv_app_comp_of_eq_symm
    (F := L((x)^*⟦Λ⟧) ⋙ L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧)) (K := C)
    (E := L((x)^*⟦Λ⟧).obj C)
    (pointStalkSemilinearTransport_eq Λ C act x σ hσ τ hx) (pullbackSquareComparison_flip Λ sq)

/-- The point action in terms of the pullback comparison of its commuting square. -/
theorem pointStalkAction_eq_pullbackComparison
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) (C : 𝔻(strictChartSpecial ι f))
    (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
    (x : P ⟶ strictChartSpecial ι f) (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) (τ : F →+* F)
    (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x)
    (sq : CommSq (Spec.map (CommRingCat.ofHom τ)) x x (strictChartSpecialGalois f σ hσ)) :
    pointStalkAction Λ f C act x σ hσ τ hx =
      pointSectionsAction Λ (Spec.map (CommRingCat.ofHom τ))
        ((pullbackSquareComparison Λ sq).inv.app C ≫ L((x)^*⟦Λ⟧).map (act σ hσ)) :=
  (pointStalkAction_eq_sectionsAction Λ f C act x σ hσ τ hx).trans
    (congrArg (pointSectionsAction Λ (Spec.map (CommRingCat.ofHom τ)))
      (pointStalkSemilinearTransport_eq_inv Λ C act x σ hσ τ hx sq))

set_option maxHeartbeats 500000 in
/-- The pullback counit preserves the transports defined by commuting squares of schemes. -/
private theorem pullback_counit_intertwines_of_commSq
    {Y₁ Y₂ : Scheme.{u}} {C₁ : 𝔻(Y₁)} {C₂ : 𝔻(Y₂)} {d : P ⟶ P}
    {γ₁ : Y₁ ⟶ Y₁} {γ₂ : Y₂ ⟶ Y₂} {x₁ : P ⟶ Y₁} {x₂ : P ⟶ Y₂}
    {c : Y₁ ⟶ Y₂} (hc : x₁ ≫ c = x₂)
    (s₁ : CommSq d x₁ x₁ γ₁) (s₂ : CommSq d x₂ x₂ γ₂) (sq : CommSq γ₁ c c γ₂)
    (m : C₂ ⟶ R((c)_*⟦Λ⟧).obj C₁)
    (α : L((γ₁)^*⟦Λ⟧).obj C₁ ⟶ C₁) (β : L((γ₂)^*⟦Λ⟧).obj C₂ ⟶ C₂)
    (hm : L((γ₂)^*⟦Λ⟧).map m ≫ (baseChangeMap Λ sq).app C₁ ≫ R((c)_*⟦Λ⟧).map α = β ≫ m)
    (r : L((x₂)^*⟦Λ⟧).obj C₂ ⟶ L((x₁)^*⟦Λ⟧).obj C₁)
    (hr : r = L((x₂)^*⟦Λ⟧).map m ≫ (leftDerivedUpperStarCompOfEq Λ hc).hom.app _ ≫
      L((x₁)^*⟦Λ⟧).map ((derivedUpperStarLowerStarAdjunction Λ c).counit.app C₁)) :
    L((d)^*⟦Λ⟧).map r ≫ (pullbackSquareComparison Λ s₁).inv.app C₁ ≫ L((x₁)^*⟦Λ⟧).map α =
      (pullbackSquareComparison Λ s₂).inv.app C₂ ≫ L((x₂)^*⟦Λ⟧).map β ≫ r := by
  subst r
  have hp := pullbackSquareComparison_hom_app_paste_of_eq Λ s₁ sq hc hc s₂ C₂
  have hb := map_baseChangeMap_app_comp_counit_ambient Λ sq C₁
  exact_aux pullback_counit_intertwines (derivedUpperStarLowerStarAdjunction Λ c)
    (leftDerivedUpperStarCompOfEq Λ hc) (pullbackSquareComparison Λ s₁)
    (pullbackSquareComparison Λ s₂) (pullbackSquareComparison Λ sq) hp m α β
    ((baseChangeMap Λ sq).app C₁) hb hm

set_option maxHeartbeats 500000 in
/-- The restriction of a direct image to the stalk at a point above the target point
intertwines the point actions when the original map intertwines the actions through base
change. -/
theorem pointStalkRestriction_intertwines
    {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A)} {f₂ : X₂ ⟶ Spec (.of A)}
    {C₁ : 𝔻(strictChartSpecial ι f₁)} {C₂ : 𝔻(strictChartSpecial ι f₂)}
    (act₁ : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧).obj C₁ ⟶ C₁)
    (act₂ : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f₂ σ hσ)^*⟦Λ⟧).obj C₂ ⟶ C₂)
    (x₁ : P ⟶ strictChartSpecial ι f₁) (x₂ : P ⟶ strictChartSpecial ι f₂)
    (c : strictChartSpecial ι f₁ ⟶ strictChartSpecial ι f₂) (hc : x₁ ≫ c = x₂)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (τ : F →+* F)
    (h₁ : x₁ ≫ strictChartSpecialGalois f₁ σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x₁)
    (h₂ : x₂ ≫ strictChartSpecialGalois f₂ σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x₂)
    (sq : CommSq (strictChartSpecialGalois f₁ σ hσ) c c (strictChartSpecialGalois f₂ σ hσ))
    (m : C₂ ⟶ R((c)_*⟦Λ⟧).obj C₁)
    (hm : L((strictChartSpecialGalois f₂ σ hσ)^*⟦Λ⟧).map m ≫ (baseChangeMap Λ sq).app C₁ ≫
        R((c)_*⟦Λ⟧).map (act₁ σ hσ) = act₂ σ hσ ≫ m) :
    let r : L((x₂)^*⟦Λ⟧).obj C₂ ⟶ L((x₁)^*⟦Λ⟧).obj C₁ :=
      L((x₂)^*⟦Λ⟧).map m ≫ (leftDerivedUpperStarCompOfEq Λ hc).hom.app _ ≫
      L((x₁)^*⟦Λ⟧).map ((derivedUpperStarLowerStarAdjunction Λ c).counit.app C₁)
    (sections).map (R((z)_*⟦Λ⟧).map r) ≫ pointStalkAction Λ f₁ C₁ act₁ x₁ σ hσ τ h₁ =
      pointStalkAction Λ f₂ C₂ act₂ x₂ σ hσ τ h₂ ≫ (sections).map (R((z)_*⟦Λ⟧).map r) := by
  intro r
  have s₁ : CommSq (Spec.map (CommRingCat.ofHom τ)) x₁ x₁ (strictChartSpecialGalois f₁ σ hσ) :=
    ⟨h₁.symm⟩
  have s₂ : CommSq (Spec.map (CommRingCat.ofHom τ)) x₂ x₂ (strictChartSpecialGalois f₂ σ hσ) :=
    ⟨h₂.symm⟩
  have h := pullback_counit_intertwines_of_commSq Λ hc s₁ s₂ sq m (act₁ σ hσ) (act₂ σ hσ) hm r rfl
  have e₁ := pointStalkAction_eq_pullbackComparison Λ f₁ C₁ act₁ x₁ σ hσ τ h₁ s₁
  have e₂ := pointStalkAction_eq_pullbackComparison Λ f₂ C₂ act₂ x₂ σ hσ τ h₂ s₂
  have n := pointSectionsAction_naturality Λ (Spec.map (CommRingCat.ofHom τ)) r
    ((pullbackSquareComparison Λ s₂).inv.app C₂ ≫ L((x₂)^*⟦Λ⟧).map (act₂ σ hσ))
    ((pullbackSquareComparison Λ s₁).inv.app C₁ ≫ L((x₁)^*⟦Λ⟧).map (act₁ σ hσ))
    (h.trans (Category.assoc _ _ _).symm)
  exact_aux comp_eq_comp_of_eq_of_eq e₁ e₂ n

end Schemes

end Langlands.Henniart.Laumon
