import Langlands.Correspondence.Laumon.NearbyCyclesGaloisChart
import Langlands.Correspondence.Laumon.NearbyCyclesGaloisCoherence

/-!
# The laws of the arithmetic Galois action on nearby cycles
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section Abstract

variable {C D E : Type*} [Category C] [Category D] [Category E]

/-- Cancelling the `eqToHom` between the exchange map and the transported composition
isomorphism. -/
theorem exchange_eqToHom_aux (Ψ : C ⥤ D) {P₀ P₁ : D} {a b K : C} (e₁ : P₀ = P₁) (e₂ : a = b)
    (x : P₁ ⟶ Ψ.obj a) (c : b ⟶ K) (i : a ⟶ K) (hc : eqToHom e₂ ≫ c = i) :
    (eqToHom e₁ ≫ x ≫ eqToHom (congrArg Ψ.obj e₂)) ≫ Ψ.map c = eqToHom e₁ ≫ x ≫ Ψ.map i := by
  subst e₂ hc
  simp

/-- The diagram chase behind the unit law, for arbitrary morphisms. -/
theorem exchange_unit_aux (Ψ : C ⥤ D) {P₀ P₁ : D} {a b K : C} (e₁ : P₀ = P₁) (e₂ : a = b)
    (u : P₁ ⟶ Ψ.obj K) (j : K ⟶ a) (c : b ⟶ K) (i : a ⟶ K) (hc : eqToHom e₂ ≫ c = i)
    (hj : j ≫ i = 𝟙 K) :
    (eqToHom e₁ ≫ (u ≫ Ψ.map j) ≫ eqToHom (congrArg Ψ.obj e₂)) ≫ Ψ.map c = eqToHom e₁ ≫ u := by
  rw [exchange_eqToHom_aux Ψ e₁ e₂ _ c i hc, Category.assoc, ← Ψ.map_comp, hj, Ψ.map_id,
    Category.comp_id]

/-- The diagram chase behind the composition law, for arbitrary morphisms. -/
theorem exchange_comp_aux (Ψ : C ⥤ D) (Ls : D ⥤ D) (Lg : C ⥤ C) (α : Ψ ⋙ Ls ⟶ Lg ⋙ Ψ)
    {P Q : D} {K K' L : C} (x : P ⟶ Ψ.obj L) (y : L ⟶ Lg.obj K') (z : P ⟶ Ls.obj Q)
    (w : Q ⟶ Ψ.obj K') (m : K' ⟶ K) (n : Lg.obj K ⟶ K) (o : L ⟶ K)
    (hc : x ≫ Ψ.map y = z ≫ Ls.map w ≫ α.app K') (ha : y ≫ Lg.map m ≫ n = o) :
    x ≫ Ψ.map o = z ≫ Ls.map (w ≫ Ψ.map m) ≫ α.app K ≫ Ψ.map n := by
  have hn := α.naturality m
  dsimp only [Functor.comp_obj, Functor.comp_map] at hn
  subst ha
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hc, reassoc_of% hn]

/-- The diagram chase behind the naturality, for arbitrary functors. -/
theorem exchange_naturality_aux (Ψ : C ⥤ D) (Ls : D ⥤ D) (Lg : C ⥤ C) (Lp : E ⥤ C)
    (α : Ψ ⋙ Ls ⟶ Lg ⋙ Ψ) (c : Lp ⋙ Lg ⟶ Lp) {B B' : E} (g : B ⟶ B') :
    (α.app (Lp.obj B) ≫ Ψ.map (c.app B)) ≫ Ψ.map (Lp.map g) =
      Ls.map (Ψ.map (Lp.map g)) ≫ α.app (Lp.obj B') ≫ Ψ.map (c.app B') := by
  have h₁ := α.naturality (Lp.map g)
  have h₂ := c.naturality g
  dsimp only [Functor.comp_obj, Functor.comp_map] at h₁ h₂
  rw [Category.assoc, ← Ψ.map_comp, ← h₂, Ψ.map_comp, reassoc_of% h₁]

/-! The following lemmas restate the diagram chases in the shape of the action
`N = α_P ≫ Ψ(c)` of a pullback exchange `α : Ψ ⋙ Ls ⟶ Lg ⋙ Ψ` at an object `P`, followed by
`Ψ` of a morphism `c : Lg P ⟶ P`; their hypotheses have the shapes of the corresponding laws of
derived pullbacks and pullback exchanges. The objects `P`, `Q = Ψ P` and the morphism `c` are
separate arguments, related to the other data by equations, so that the lemmas can be applied to
terms written with abbreviations of these objects. -/

/-- The unit law of an action `N = α_P ≫ Ψ(c)` whose exchange is that of an identity. -/
theorem nearbyCycles_unit_aux (Ψ : C ⥤ D) (Ls L₁' : D ⥤ D) (Lg L₁ : C ⥤ C)
    (α : Ψ ⋙ Ls ⟶ Lg ⋙ Ψ) (β : Ψ ⋙ L₁' ⟶ L₁ ⋙ Ψ) (i' : L₁' ≅ 𝟭 D) (i : L₁ ≅ 𝟭 C) (P : C)
    (Q : D) (hQ : Ψ.obj P = Q) (c : Lg.obj P ⟶ P) (N : Ls.obj Q ⟶ Q)
    (hN : HEq N (CategoryStruct.comp (X := Ls.obj (Ψ.obj P)) (Y := Ψ.obj (Lg.obj P))
      (Z := Ψ.obj P) (α.app P) (Ψ.map c)))
    (e₁ : Ls.obj (Ψ.obj P) = L₁'.obj (Ψ.obj P)) (e₂ : Ψ.obj (L₁.obj P) = Ψ.obj (Lg.obj P))
    (e₃ : L₁.obj P = Lg.obj P)
    (hα : α.app P = eqToHom e₁ ≫ β.app P ≫ eqToHom e₂)
    (hβ : β.app P = i'.hom.app (Ψ.obj P) ≫ Ψ.map (i.inv.app P))
    (hc : eqToHom e₃ ≫ c = i.hom.app P) (e₀ : Ls.obj Q = L₁'.obj Q) :
    N = eqToHom e₀ ≫ i'.hom.app Q := by
  subst hQ
  obtain rfl := eq_of_heq hN
  rw [hα, hβ]
  exact exchange_unit_aux Ψ e₁ e₃ (i'.hom.app (Ψ.obj P)) (i.inv.app P) c (i.hom.app P) hc
    (Iso.inv_hom_id_app i P)

/-- The agreement of an action `N = α_P ≫ Ψ(c)` with an endomorphism `G` of `Ψ P` satisfying
`i'_{Ψ P} ≫ G = β_P ≫ Ψ(i_P)` (the defining property of the action of an automorphism over the
identities, with exchange `β`), when the exchanges `α` and `β` agree. The functor `Ψ'` is `Ψ`
and `G'` is `G`, possibly written differently. -/
theorem nearbyCycles_inertia_aux (Ψ : C ⥤ D) {Ψ' : C ⥤ D} {Ls L₁' : D ⥤ D}
    {Lg L₁ : C ⥤ C} (α : Ψ ⋙ Ls ⟶ Lg ⋙ Ψ) (β : Ψ' ⋙ L₁' ⟶ L₁ ⋙ Ψ') (hΨ : Ψ = Ψ') (i' : L₁' ≅ 𝟭 D)
    (i : L₁ ≅ 𝟭 C) (P : C) (Q : D) (hQ : Ψ.obj P = Q) (c : Lg.obj P ⟶ P) (N : Ls.obj Q ⟶ Q)
    (G : Q ⟶ Q) (G' : Ψ'.obj P ⟶ Ψ'.obj P) (hGG : HEq G G')
    (hN : HEq N (CategoryStruct.comp (X := Ls.obj (Ψ.obj P)) (Y := Ψ.obj (Lg.obj P))
      (Z := Ψ.obj P) (α.app P) (Ψ.map c)))
    (hG : CategoryStruct.comp (X := L₁'.obj (Ψ'.obj P)) (Y := Ψ'.obj P) (Z := Ψ'.obj P)
        (i'.hom.app (Ψ'.obj P)) G' =
      CategoryStruct.comp (X := L₁'.obj (Ψ'.obj P)) (Y := Ψ'.obj (L₁.obj P)) (Z := Ψ'.obj P)
        (β.app P) (Ψ'.map (i.hom.app P)))
    {e₁ : Ls.obj (Ψ.obj P) = L₁'.obj (Ψ'.obj P)} {e₂ : Ψ'.obj (L₁.obj P) = Ψ.obj (Lg.obj P)}
    (hα : α.app P = eqToHom e₁ ≫ β.app P ≫ eqToHom e₂) {e₃ : L₁.obj P = Lg.obj P}
    (hc : eqToHom e₃ ≫ c = i.hom.app P) (e₀ : Ls.obj Q = L₁'.obj Q) :
    N = eqToHom e₀ ≫ i'.hom.app Q ≫ G := by
  subst hΨ hQ
  obtain rfl := eq_of_heq hN
  obtain rfl := eq_of_heq hGG
  rw [hG, hα]
  exact exchange_eqToHom_aux Ψ e₁ e₃ (β.app P) c (i.hom.app P) hc

/-- The composition law of actions `N = α_P ≫ Ψ(c)`, from the composition law of the
exchanges and the associativity `cg_P ≫ Lg(c') ≫ c = cc` of the morphisms `c`. -/
theorem nearbyCycles_comp_aux (Ψ : C ⥤ D) {Ls Ls' Lss : D ⥤ D} {Lg Lg' Lgg : C ⥤ C}
    (α : Ψ ⋙ Ls ⟶ Lg ⋙ Ψ) (α' : Ψ ⋙ Ls' ⟶ Lg' ⋙ Ψ) (αα : Ψ ⋙ Lss ⟶ Lgg ⋙ Ψ)
    (cs : Lss ≅ Ls' ⋙ Ls) (cg : Lgg ≅ Lg' ⋙ Lg) (P : C) (Q : D) (hQ : Ψ.obj P = Q)
    (c : Lg.obj P ⟶ P) (c' : Lg'.obj P ⟶ P) (cc : Lgg.obj P ⟶ P)
    (N : Ls.obj Q ⟶ Q) (N' : Ls'.obj Q ⟶ Q) (NN : Lss.obj Q ⟶ Q)
    (hN : HEq N (CategoryStruct.comp (X := Ls.obj (Ψ.obj P)) (Y := Ψ.obj (Lg.obj P))
      (Z := Ψ.obj P) (α.app P) (Ψ.map c)))
    (hN' : HEq N' (CategoryStruct.comp (X := Ls'.obj (Ψ.obj P)) (Y := Ψ.obj (Lg'.obj P))
      (Z := Ψ.obj P) (α'.app P) (Ψ.map c')))
    (hNN : HEq NN (CategoryStruct.comp (X := Lss.obj (Ψ.obj P)) (Y := Ψ.obj (Lgg.obj P))
      (Z := Ψ.obj P) (αα.app P) (Ψ.map cc)))
    (hc : αα.app P ≫ Ψ.map (cg.hom.app P) =
      cs.hom.app (Ψ.obj P) ≫ Ls.map (α'.app P) ≫ α.app (Lg'.obj P))
    (ha : cg.hom.app P ≫ Lg.map c' ≫ c = cc) :
    NN = cs.hom.app Q ≫ Ls.map N' ≫ N := by
  subst hQ
  obtain rfl := eq_of_heq hN
  obtain rfl := eq_of_heq hN'
  obtain rfl := eq_of_heq hNN
  exact exchange_comp_aux Ψ Ls Lg α (αα.app P) (cg.hom.app P) (cs.hom.app (Ψ.obj P)) (α'.app P)
    c' c cc hc ha

/-- The naturality of actions `N = α_P ≫ Ψ(c)` with `P = Lp B` and `c = p⁻¹_B`. -/
theorem nearbyCycles_naturality_aux (Ψ : C ⥤ D) (Ls : D ⥤ D) (Lg : C ⥤ C) (Lp : E ⥤ C)
    (α : Ψ ⋙ Ls ⟶ Lg ⋙ Ψ) (pg : Lp ≅ Lp ⋙ Lg) {B B' : E} (g : B ⟶ B') (P P' : C)
    (hP : Lp.obj B = P) (hP' : Lp.obj B' = P') (c : Lg.obj P ⟶ P) (c' : Lg.obj P' ⟶ P')
    (hc : HEq c (pg.inv.app B)) (hc' : HEq c' (pg.inv.app B'))
    (N : Ls.obj (Ψ.obj (Lp.obj B)) ⟶ Ψ.obj (Lp.obj B))
    (N' : Ls.obj (Ψ.obj (Lp.obj B')) ⟶ Ψ.obj (Lp.obj B'))
    (hN : HEq N (CategoryStruct.comp (X := Ls.obj (Ψ.obj P)) (Y := Ψ.obj (Lg.obj P))
      (Z := Ψ.obj P) (α.app P) (Ψ.map c)))
    (hN' : HEq N' (CategoryStruct.comp (X := Ls.obj (Ψ.obj P')) (Y := Ψ.obj (Lg.obj P'))
      (Z := Ψ.obj P') (α.app P') (Ψ.map c'))) :
    N ≫ Ψ.map (Lp.map g) = Ls.map (Ψ.map (Lp.map g)) ≫ N' := by
  subst hP hP'
  obtain rfl := eq_of_heq hc
  obtain rfl := eq_of_heq hc'
  obtain rfl := eq_of_heq hN
  obtain rfl := eq_of_heq hN'
  exact exchange_naturality_aux Ψ Ls Lg Lp α pg.inv g

end Abstract

section Galois

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}

theorem strictRingGalois_comp_of_eq_one {σ : Gal(endGenericClosure k/endField k)} (h : σ = 1) :
    (strictRingGalois σ).comp ι = ι := by
  subst h
  rw [strictRingGalois_one, RingHom.id_comp]

theorem strictRingGalois_inv_comp (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) : (strictRingGalois σ⁻¹).comp ι = ι :=
  calc (strictRingGalois σ⁻¹).comp ι
      = (strictRingGalois σ⁻¹).comp ((strictRingGalois σ).comp ι) := by rw [hσ]
    _ = ((strictRingGalois σ⁻¹).comp (strictRingGalois σ)).comp ι :=
        (RingHom.comp_assoc _ _ _).symm
    _ = (strictRingGalois (σ⁻¹ * σ)).comp ι :=
        congrArg (fun g => RingHom.comp g ι) (strictRingGalois_mul σ⁻¹ σ).symm
    _ = ι := strictRingGalois_comp_of_eq_one (inv_mul_cancel σ)

theorem strictChartGalois_eq_id_of_eq_one {σ : Gal(endGenericClosure k/endField k)} (h : σ = 1)
    (hσ : (strictRingGalois σ).comp ι = ι) : strictChartGalois f σ hσ = 𝟙 _ := by
  subst h
  exact strictChartGalois_one hσ

theorem traitNearbyGenericGalois_eq_id_of_eq_one {σ : Gal(endGenericClosure k/endField k)}
    (h : σ = 1) (hσ : (strictRingGalois σ).comp ι = ι) : traitNearbyGenericGalois f σ hσ = 𝟙 _ := by
  subst h
  exact traitNearbyGenericGalois_one hσ

theorem isIso_strictChartGalois (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) : IsIso (strictChartGalois f σ hσ) :=
  ⟨⟨strictChartGalois f σ⁻¹ (strictRingGalois_inv_comp σ hσ),
    (strictChartGalois_mul σ σ⁻¹ hσ _ (strictRingGalois_comp_of_eq_one (mul_inv_cancel σ))).trans
      (strictChartGalois_eq_id_of_eq_one (mul_inv_cancel σ) _),
    (strictChartGalois_mul σ⁻¹ σ _ hσ (strictRingGalois_comp_of_eq_one (inv_mul_cancel σ))).trans
      (strictChartGalois_eq_id_of_eq_one (inv_mul_cancel σ) _)⟩⟩

theorem isIso_traitNearbyGenericGalois (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) : IsIso (traitNearbyGenericGalois f σ hσ) :=
  ⟨⟨traitNearbyGenericGalois f σ⁻¹ (strictRingGalois_inv_comp σ hσ),
    (traitNearbyGenericGalois_mul σ σ⁻¹ hσ _
      (strictRingGalois_comp_of_eq_one (mul_inv_cancel σ))).trans
      (traitNearbyGenericGalois_eq_id_of_eq_one (mul_inv_cancel σ) _),
    (traitNearbyGenericGalois_mul σ⁻¹ σ _ hσ
      (strictRingGalois_comp_of_eq_one (inv_mul_cancel σ))).trans
      (traitNearbyGenericGalois_eq_id_of_eq_one (inv_mul_cancel σ) _)⟩⟩

end Galois

section Models

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X X' : Scheme.{u}}

/-- `pullbackExchange_app_eq_of_eq_id` for a morphism of models `ψ` over the identities whose
model `M'` is the model `M` of `φ`, possibly written differently. -/
theorem pullbackExchange_app_eq_of_eq_id_of_eq {M M' : NearbyCyclesModel X X'} (hM : M = M')
    {f : X ⟶ X} {f' : X' ⟶ X'} (φ : M.Hom M f f') (ψ : M'.Hom M' (𝟙 X) (𝟙 X'))
    (hf : f = 𝟙 X) (hf' : f' = 𝟙 X') (ht : HEq φ.total ψ.total) (hg : HEq φ.generic ψ.generic)
    (A : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    (φ.pullbackExchange Λ).app A =
      eqToHom (by subst hM; rw [hf'] : L((f')^*⟦Λ⟧).obj ((M.nearbyCycles Λ).obj A) =
          L((𝟙 X')^*⟦Λ⟧).obj ((M'.nearbyCycles Λ).obj A)) ≫
        (ψ.pullbackExchange Λ).app A ≫
        eqToHom (by subst hM; rw [hf] : (M'.nearbyCycles Λ).obj (L((𝟙 X)^*⟦Λ⟧).obj A) =
          (M.nearbyCycles Λ).obj (L((f)^*⟦Λ⟧).obj A)) := by
  subst hM
  exact pullbackExchange_app_eq_of_eq_id Λ φ ψ hf hf' (eq_of_heq ht) (eq_of_heq hg) A

/-- The defining property of the action of a morphism of models over the identities: composed
with `L(𝟙)^* ≅ 𝟭`, it is the pullback exchange followed by `L(𝟙)^* ≅ 𝟭`. -/
theorem autAction_spec {M : NearbyCyclesModel X X'} (σ : M.Hom M (𝟙 X) (𝟙 X'))
    (A : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    (leftDerivedUpperStarId Λ X').hom.app ((M.nearbyCycles Λ).obj A) ≫ σ.autAction Λ A =
      (σ.pullbackExchange Λ).app A ≫
        (M.nearbyCycles Λ).map ((leftDerivedUpperStarId Λ X).hom.app A) := by
  unfold NearbyCyclesModel.Hom.autAction
  exact Iso.hom_inv_id_app_assoc (leftDerivedUpperStarId Λ X') ((M.nearbyCycles Λ).obj A) _

end Models

section Action

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  {f : X ⟶ Spec (.of A)}

theorem isIso_nearbyCyclesAction
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι) :
    IsIso (nearbyCyclesAction Λ f B σ hσ) := by
  have : IsIso (traitNearbyModelGalois f σ hσ).total := isIso_strictChartGalois σ hσ
  have : IsIso (traitNearbyModelGalois f σ hσ).generic := isIso_traitNearbyGenericGalois σ hσ
  have : IsIso ((traitNearbyModelGalois f σ hσ).pullbackExchange Λ) :=
    NearbyCyclesModel.Hom.isIso_pullbackExchange_of_isIso Λ _
  unfold nearbyCyclesAction
  infer_instance

set_option maxHeartbeats 50000 in
theorem nearbyCyclesAction_one
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (h1 : (strictRingGalois (1 : Gal(endGenericClosure k/endField k))).comp ι = ι) :
    nearbyCyclesAction Λ f B (1 : Gal(endGenericClosure k/endField k)) h1 =
      eqToHom (congrArg (fun g => (L((g)^*⟦Λ⟧)).obj (chartNearbyCycles Λ ι f B))
          (strictChartSpecialGalois_one h1)) ≫
        (leftDerivedUpperStarId Λ _).hom.app _ := by
  have hφ := pullbackExchange_app_eq_of_eq_id Λ
    (traitNearbyModelGalois f (1 : Gal(endGenericClosure k/endField k)) h1)
    (NearbyCyclesModel.Hom.id (traitNearbyModel ι f)) (strictChartGalois_one h1)
    (strictChartSpecialGalois_one h1) (strictChartGalois_one h1) (traitNearbyGenericGalois_one h1)
    (strictChartPullback Λ ι f B)
  have hβ := NearbyCyclesModel.Hom.id_pullbackExchange_app Λ (traitNearbyModel ι f)
    (strictChartPullback Λ ι f B)
  have hc := eqToHom_comp_leftDerivedUpperStarCompOfEq_inv_app Λ
    (strictChartGalois_one (ι := ι) (f := f) h1)
    (strictChartGalois_projection (ι := ι) (f := f) (1 : Gal(endGenericClosure k/endField k)) h1)
    B
  exact nearbyCycles_unit_aux ((traitNearbyModel ι f).nearbyCycles Λ)
    (L((strictChartSpecialGalois f (1 : Gal(endGenericClosure k/endField k)) h1)^*⟦Λ⟧))
    (L((𝟙 (strictChartSpecial ι f))^*⟦Λ⟧))
    (L((strictChartGalois f (1 : Gal(endGenericClosure k/endField k)) h1)^*⟦Λ⟧))
    (L((𝟙 (strictChart ι f))^*⟦Λ⟧))
    ((traitNearbyModelGalois f (1 : Gal(endGenericClosure k/endField k)) h1).pullbackExchange Λ)
    ((NearbyCyclesModel.Hom.id (traitNearbyModel ι f)).pullbackExchange Λ)
    (leftDerivedUpperStarId Λ (strictChartSpecial ι f)) (leftDerivedUpperStarId Λ (strictChart ι f))
    (strictChartPullback Λ ι f B) (chartNearbyCycles Λ ι f B) rfl
    ((leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection (ι := ι) (f := f)
      (1 : Gal(endGenericClosure k/endField k)) h1)).inv.app B)
    (nearbyCyclesAction Λ f B (1 : Gal(endGenericClosure k/endField k)) h1) HEq.rfl
    _ _ _ hφ hβ hc _

theorem nearbyCyclesAction_mul
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (σ σ' : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (hσ' : (strictRingGalois σ').comp ι = ι) (hσσ' : (strictRingGalois (σ * σ')).comp ι = ι) :
    nearbyCyclesAction Λ f B (σ * σ') hσσ' =
      (leftDerivedUpperStarCompOfEq Λ (strictChartSpecialGalois_mul σ σ' hσ hσ' hσσ')).hom.app _ ≫
        L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (nearbyCyclesAction Λ f B σ' hσ') ≫
        nearbyCyclesAction Λ f B σ hσ := by
  have hc := NearbyCyclesModel.Hom.pullbackExchange_comp_app_of_eq Λ
    (traitNearbyModelGalois f σ hσ) (traitNearbyModelGalois f σ' hσ')
    (traitNearbyModelGalois f (σ * σ') hσσ') (strictChartGalois_mul σ σ' hσ hσ' hσσ')
    (strictChartSpecialGalois_mul σ σ' hσ hσ' hσσ') (strictChartGalois_mul σ σ' hσ hσ' hσσ')
    (traitNearbyGenericGalois_mul σ σ' hσ hσ' hσσ') (strictChartPullback Λ ι f B)
  have ha := leftDerivedUpperStarCompOfEq_inv_app_assoc_of_heq Λ
    (strictChartGalois_mul (ι := ι) (f := f) σ σ' hσ hσ' hσσ')
    (strictChartGalois_projection (ι := ι) (f := f) σ' hσ')
    (strictChartGalois_projection (ι := ι) (f := f) (σ * σ') hσσ')
    (strictChartGalois_projection (ι := ι) (f := f) σ hσ) B (strictChartPullback Λ ι f B) rfl
    ((leftDerivedUpperStarCompOfEq Λ
      (strictChartGalois_projection (ι := ι) (f := f) σ' hσ')).inv.app B)
    ((leftDerivedUpperStarCompOfEq Λ
      (strictChartGalois_projection (ι := ι) (f := f) σ hσ)).inv.app B)
    ((leftDerivedUpperStarCompOfEq Λ
      (strictChartGalois_projection (ι := ι) (f := f) (σ * σ') hσσ')).inv.app B)
    HEq.rfl HEq.rfl HEq.rfl
  exact nearbyCycles_comp_aux ((traitNearbyModel ι f).nearbyCycles Λ)
    ((traitNearbyModelGalois f σ hσ).pullbackExchange Λ)
    ((traitNearbyModelGalois f σ' hσ').pullbackExchange Λ)
    ((traitNearbyModelGalois f (σ * σ') hσσ').pullbackExchange Λ)
    (leftDerivedUpperStarCompOfEq Λ (strictChartSpecialGalois_mul σ σ' hσ hσ' hσσ'))
    (leftDerivedUpperStarCompOfEq Λ (strictChartGalois_mul σ σ' hσ hσ' hσσ'))
    (strictChartPullback Λ ι f B) (chartNearbyCycles Λ ι f B) rfl
    ((leftDerivedUpperStarCompOfEq Λ
      (strictChartGalois_projection (ι := ι) (f := f) σ hσ)).inv.app B)
    ((leftDerivedUpperStarCompOfEq Λ
      (strictChartGalois_projection (ι := ι) (f := f) σ' hσ')).inv.app B)
    ((leftDerivedUpperStarCompOfEq Λ
      (strictChartGalois_projection (ι := ι) (f := f) (σ * σ') hσσ')).inv.app B)
    (nearbyCyclesAction Λ f B σ hσ) (nearbyCyclesAction Λ f B σ' hσ')
    (nearbyCyclesAction Λ f B (σ * σ') hσσ') HEq.rfl HEq.rfl HEq.rfl hc ha

set_option maxHeartbeats 50000 in
theorem nearbyCyclesAction_naturality
    {B B' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))} (g : B ⟶ B')
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι) :
    nearbyCyclesAction Λ f B σ hσ ≫ ((traitNearbyModel ι f).nearbyCycles Λ).map
        (L((strictChartProjection ι f)^*⟦Λ⟧).map g) =
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (((traitNearbyModel ι f).nearbyCycles Λ).map
        (L((strictChartProjection ι f)^*⟦Λ⟧).map g)) ≫ nearbyCyclesAction Λ f B' σ hσ :=
  nearbyCycles_naturality_aux ((traitNearbyModel ι f).nearbyCycles Λ)
    (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)) (L((strictChartGalois f σ hσ)^*⟦Λ⟧))
    (L((strictChartProjection ι f)^*⟦Λ⟧)) ((traitNearbyModelGalois f σ hσ).pullbackExchange Λ)
    (leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection (ι := ι) (f := f) σ hσ)) g
    (strictChartPullback Λ ι f B) (strictChartPullback Λ ι f B') rfl rfl
    ((leftDerivedUpperStarCompOfEq Λ
      (strictChartGalois_projection (ι := ι) (f := f) σ hσ)).inv.app B)
    ((leftDerivedUpperStarCompOfEq Λ
      (strictChartGalois_projection (ι := ι) (f := f) σ hσ)).inv.app B')
    HEq.rfl HEq.rfl
    (nearbyCyclesAction Λ f B σ hσ) (nearbyCyclesAction Λ f B' σ hσ) HEq.rfl HEq.rfl

theorem nearbyCyclesAction_of_mem_fixingSubgroup
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k)) (hI : σ ∈ (endUnramifiedField k).fixingSubgroup)
    (hσ : (strictRingGalois σ).comp ι = ι) :
    nearbyCyclesAction Λ f B σ hσ =
      eqToHom (congrArg (fun g => (L((g)^*⟦Λ⟧)).obj (chartNearbyCycles Λ ι f B))
          (strictChartSpecialGalois_of_mem_fixingSubgroup σ hI hσ)) ≫
        (leftDerivedUpperStarId Λ _).hom.app _ ≫
        (strictChartModel ι f).galoisLayerAction Λ (strictChartGenericPoint ι f)
          (endGenericClosure k) (inertiaGalois σ hI) (strictChartPullback Λ ι f B) := by
  have hc := eqToHom_comp_leftDerivedUpperStarCompOfEq_inv_app Λ
    (strictChartGalois_of_mem_fixingSubgroup (ι := ι) (f := f) σ hI hσ)
    (strictChartGalois_projection (ι := ι) (f := f) σ hσ) B
  exact nearbyCycles_inertia_aux ((traitNearbyModel ι f).nearbyCycles Λ)
    ((traitNearbyModelGalois f σ hσ).pullbackExchange Λ)
    (((strictChartModel ι f).galoisLayerAut (strictChartGenericPoint ι f)
      (endGenericClosure k) (inertiaGalois σ hI)).pullbackExchange Λ) rfl
    (leftDerivedUpperStarId Λ (strictChartSpecial ι f)) (leftDerivedUpperStarId Λ (strictChart ι f))
    (strictChartPullback Λ ι f B) (chartNearbyCycles Λ ι f B) rfl
    ((leftDerivedUpperStarCompOfEq Λ
      (strictChartGalois_projection (ι := ι) (f := f) σ hσ)).inv.app B)
    (nearbyCyclesAction Λ f B σ hσ)
    ((strictChartModel ι f).galoisLayerAction Λ (strictChartGenericPoint ι f)
      (endGenericClosure k) (inertiaGalois σ hI) (strictChartPullback Λ ι f B))
    (((strictChartModel ι f).galoisLayerAut (strictChartGenericPoint ι f)
      (endGenericClosure k) (inertiaGalois σ hI)).autAction Λ (strictChartPullback Λ ι f B))
    HEq.rfl HEq.rfl (autAction_spec Λ _ _)
    (pullbackExchange_app_eq_of_eq_id_of_eq Λ (by exact rfl) (traitNearbyModelGalois f σ hσ) _
      (strictChartGalois_of_mem_fixingSubgroup σ hI hσ)
      (strictChartSpecialGalois_of_mem_fixingSubgroup σ hI hσ)
      (by exact heq_of_eq (strictChartGalois_of_mem_fixingSubgroup σ hI hσ))
      (by exact heq_of_eq (traitNearbyGenericGalois_eq_pullbackAction σ hI hσ)) _)
    hc _

end Action

end Langlands.Henniart.Laumon
