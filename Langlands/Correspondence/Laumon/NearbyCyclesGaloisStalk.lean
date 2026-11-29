import Langlands.Correspondence.Laumon.NearbyCyclesGaloisAction

/-!
# The laws of the arithmetic Galois action on the stalks of nearby cycles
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

/-- The composition law of semilinear transports `T = θ_K ≫ Lx(A)` on `St = Lx K`, from the
pasting law of the pullback comparisons `θ` and the composition law `AA = cs_K ≫ Ls(A') ≫ A`
of the actions `A`. -/
theorem transport_comp_aux {Lx : C ⥤ D} {LT LT' LTT : D ⥤ D} {Ls Ls' Lss : C ⥤ C}
    (θ : Lx ⋙ LT ≅ Ls ⋙ Lx) (θ' : Lx ⋙ LT' ≅ Ls' ⋙ Lx) (θθ : Lx ⋙ LTT ≅ Lss ⋙ Lx)
    (cT : LTT ≅ LT' ⋙ LT) (cs : Lss ≅ Ls' ⋙ Ls) (K : C) (St : D) (hSt : Lx.obj K = St)
    (A : Ls.obj K ⟶ K) (A' : Ls'.obj K ⟶ K) (AA : Lss.obj K ⟶ K)
    (T : LT.obj St ⟶ St) (T' : LT'.obj St ⟶ St) (TT : LTT.obj St ⟶ St)
    (hT : HEq T (θ.hom.app K ≫ Lx.map A)) (hT' : HEq T' (θ'.hom.app K ≫ Lx.map A'))
    (hTT : HEq TT (θθ.hom.app K ≫ Lx.map AA))
    (hp : cT.hom.app (Lx.obj K) ≫ LT.map (θ'.hom.app K) ≫ θ.hom.app (Ls'.obj K) =
      θθ.hom.app K ≫ Lx.map (cs.hom.app K))
    (hA : AA = cs.hom.app K ≫ Ls.map A' ≫ A) :
    TT = cT.hom.app St ≫ LT.map T' ≫ T := by
  subst hSt
  obtain rfl := eq_of_heq hT
  obtain rfl := eq_of_heq hT'
  obtain rfl := eq_of_heq hTT
  subst hA
  have hn := θ.hom.naturality A'
  dsimp only [Functor.comp_obj, Functor.comp_map] at hn
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hn, reassoc_of% hp]

/-- The composition law of the actions `R(adj.homEquiv (cT_S ≫ LT(ε) ≫ T))` of semilinear
transports `T` on an object `St` with `S = G St`, from the composition law of the transports and
the associativity of the isomorphisms `cT`. -/
theorem stalkAction_comp_aux {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (R : C ⥤ E)
    {LT LT' LTT : D ⥤ D} (cT : F ≅ F ⋙ LT) (cT' : F ≅ F ⋙ LT') (cTT : F ≅ F ⋙ LTT)
    (ce : LTT ≅ LT' ⋙ LT) (S : C) (St : D) (hS : G.obj St = S)
    (T : LT.obj St ⟶ St) (T' : LT'.obj St ⟶ St) (TT : LTT.obj St ⟶ St)
    (m : LT.obj (F.obj S) ⟶ St) (m' : LT'.obj (F.obj S) ⟶ St) (mm : LTT.obj (F.obj S) ⟶ St)
    (hm : HEq m (LT.map (adj.counit.app St) ≫ T))
    (hm' : HEq m' (LT'.map (adj.counit.app St) ≫ T'))
    (hmm : HEq mm (LTT.map (adj.counit.app St) ≫ TT))
    (g g' gg : S ⟶ S) (hg : HEq g (adj.homEquiv S St (cT.hom.app S ≫ m)))
    (hg' : HEq g' (adj.homEquiv S St (cT'.hom.app S ≫ m')))
    (hgg : HEq gg (adj.homEquiv S St (cTT.hom.app S ≫ mm)))
    (a a' aa : R.obj S ⟶ R.obj S) (ha : a = R.map g) (ha' : a' = R.map g')
    (haa : aa = R.map gg) (hT : TT = ce.hom.app St ≫ LT.map T' ≫ T)
    (h : cTT.hom.app S ≫ ce.hom.app (F.obj S) = cT.hom.app S ≫ LT.map (cT'.hom.app S)) :
    aa = a' ≫ a := by
  subst hS ha ha' haa hT
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq hm'
  obtain rfl := eq_of_heq hmm
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hg'
  obtain rfl := eq_of_heq hgg
  rw [← R.map_comp]
  exact congrArg R.map (homEquiv_comp_aux adj cT.hom cT'.hom cTT.hom ce.hom h T T')

end Abstract

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

section Coherence

variable {W X Y Z : Scheme.{u}}

/-- `leftDerivedUpperStarCompOfEq_hom_app_assoc`, with the object `Lc^* K` of the second
isomorphism determined by the first one. -/
theorem leftDerivedUpperStarCompOfEq_hom_app_assoc' {a : W ⟶ X} {b : X ⟶ Y} {c : Y ⟶ Z}
    {ab : W ⟶ Y} {bc : X ⟶ Z} {abc : W ⟶ Z} (hab : a ≫ b = ab) (hbc : b ≫ c = bc)
    (h₁ : ab ≫ c = abc) (h₂ : a ≫ bc = abc)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj Λ Z))) :
    (leftDerivedUpperStarCompOfEq Λ h₁).hom.app K ≫
        (leftDerivedUpperStarCompOfEq Λ hab).hom.app _ =
      (leftDerivedUpperStarCompOfEq Λ h₂).hom.app K ≫
        L((a)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ hbc).hom.app K) :=
  leftDerivedUpperStarCompOfEq_hom_app_assoc Λ hab hbc h₁ h₂ K

/-- `homEquiv_eq_id_of_eq_id` for an object `S` equal to `Rπ_* St`, morphisms `m, g` equal
(heterogeneously) to `LT^*(ε_St) ≫ tr` and to the adjoint morphism, and a morphism `a` equal to
its image `a` under the derived coefficient sections. -/
theorem map_homEquiv_eq_id_of_eq_id_of_heq {T : Y ⟶ Y} (hT : T ≫ toSpecZ Y = toSpecZ Y) (eT : T = 𝟙 Y)
    {St : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ Y))}
    (S : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology specZ) Ab.{u + 1})
      (condensedRingObj Λ specZ))) (hS : R((toSpecZ Y)_*⟦Λ⟧).obj St = S)
    (tr : L((T)^*⟦Λ⟧).obj St ⟶ St)
    (htr : tr = eqToHom (by rw [eT] : L((T)^*⟦Λ⟧).obj St = L((𝟙 Y)^*⟦Λ⟧).obj St) ≫
      (leftDerivedUpperStarId Λ Y).hom.app St)
    (m : L((T)^*⟦Λ⟧).obj (L((toSpecZ Y)^*⟦Λ⟧).obj S) ⟶ St)
    (hm : HEq m (L((T)^*⟦Λ⟧).map
      ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y)).counit.app St) ≫ tr))
    (g : S ⟶ S)
    (hg : HEq g ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y)).homEquiv S St
      ((leftDerivedUpperStarCompOfEq Λ hT).hom.app S ≫ m)))
    (a : (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.obj S ⟶
      (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.obj S)
    (ha : a = (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map g) :
    a = 𝟙 _ := by
  subst hS ha
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq hg
  rw [homEquiv_eq_id_of_eq_id Λ hT eT tr htr]
  exact CategoryTheory.Functor.map_id _ _

end Coherence

section Stalk

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}
  (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj Λ X)))
  {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f)

theorem specMap_ofHom_comp_ofHom (τ τ' : F →+* F) :
    Spec.map (CommRingCat.ofHom τ) ≫ Spec.map (CommRingCat.ofHom τ') =
      Spec.map (CommRingCat.ofHom (τ.comp τ')) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem isIso_arithmeticNearbyStalkMove (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) : IsIso (arithmeticNearbyStalkMove Λ B x σ hσ) := by
  have := isIso_nearbyCyclesAction Λ (f := f) B σ hσ
  unfold arithmeticNearbyStalkMove
  exact IsIso.comp_isIso'
    ((leftDerivedUpperStarComp Λ x (strictChartSpecialGalois f σ hσ)).app _).isIso_hom
    (L((x)^*⟦Λ⟧).mapIso (asIso (nearbyCyclesAction Λ f B σ hσ))).isIso_hom

theorem specMap_ofHom_id : Spec.map (CommRingCat.ofHom (RingHom.id F)) = 𝟙 _ := by
  rw [CommRingCat.ofHom_id, Spec.map_id]

set_option maxHeartbeats 100000 in
/-- The transport is the pullback comparison of the square `x ≫ s_σ = Spec τ ≫ x` followed by
`Lx^*` of the action on the nearby cycles. -/
theorem arithmeticNearbyStalkTransport_eq (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) (τ : F →+* F)
    (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x) :
    arithmeticNearbyStalkTransport Λ B x σ hσ τ hx =
      (pullbackSquareComparison Λ (CommSq.mk hx)).hom.app (chartNearbyCycles Λ ι f B) ≫
        L((x)^*⟦Λ⟧).map (nearbyCyclesAction Λ f B σ hσ) := by
  rw [pullbackSquareComparison_hom_app]
  unfold arithmeticNearbyStalkTransport arithmeticNearbyStalkMove
  simp only [Category.assoc]
  rfl

set_option maxHeartbeats 100000 in
theorem arithmeticNearbyStalkTransport_mul (σ σ' : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) (hσ' : (strictRingGalois σ').comp ι = ι)
    (hσσ' : (strictRingGalois (σ * σ')).comp ι = ι) (τ τ' : F →+* F)
    (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x)
    (hx' : x ≫ strictChartSpecialGalois f σ' hσ' = Spec.map (CommRingCat.ofHom τ') ≫ x)
    (hxx' : x ≫ strictChartSpecialGalois f (σ * σ') hσσ' =
      Spec.map (CommRingCat.ofHom (τ.comp τ')) ≫ x)
    (e : Spec.map (CommRingCat.ofHom τ) ≫ Spec.map (CommRingCat.ofHom τ') =
      Spec.map (CommRingCat.ofHom (τ.comp τ'))) :
    arithmeticNearbyStalkTransport Λ B x (σ * σ') hσσ' (τ.comp τ') hxx' =
      (leftDerivedUpperStarCompOfEq Λ e).hom.app _ ≫
        L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map
          (arithmeticNearbyStalkTransport Λ B x σ' hσ' τ' hx') ≫
        arithmeticNearbyStalkTransport Λ B x σ hσ τ hx :=
  transport_comp_aux (pullbackSquareComparison Λ (CommSq.mk hx))
    (pullbackSquareComparison Λ (CommSq.mk hx')) (pullbackSquareComparison Λ (CommSq.mk hxx'))
    (leftDerivedUpperStarCompOfEq Λ e)
    (leftDerivedUpperStarCompOfEq Λ (strictChartSpecialGalois_mul σ σ' hσ hσ' hσσ'))
    (chartNearbyCycles Λ ι f B) (arithmeticNearbyStalk Λ B x) rfl
    (nearbyCyclesAction Λ f B σ hσ) (nearbyCyclesAction Λ f B σ' hσ')
    (nearbyCyclesAction Λ f B (σ * σ') hσσ')
    (arithmeticNearbyStalkTransport Λ B x σ hσ τ hx)
    (arithmeticNearbyStalkTransport Λ B x σ' hσ' τ' hx')
    (arithmeticNearbyStalkTransport Λ B x (σ * σ') hσσ' (τ.comp τ') hxx')
    (heq_of_eq (arithmeticNearbyStalkTransport_eq Λ B x σ hσ τ hx))
    (heq_of_eq (arithmeticNearbyStalkTransport_eq Λ B x σ' hσ' τ' hx'))
    (heq_of_eq (arithmeticNearbyStalkTransport_eq Λ B x (σ * σ') hσσ' (τ.comp τ') hxx'))
    (pullbackSquareComparison_hom_app_paste_of_eq Λ _ _ e
      (strictChartSpecialGalois_mul σ σ' hσ hσ' hσσ') _ _)
    (nearbyCyclesAction_mul Λ B σ σ' hσ hσ' hσσ')

set_option maxHeartbeats 100000 in
theorem arithmeticNearbyStalkAction_mul (σ σ' : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) (hσ' : (strictRingGalois σ').comp ι = ι)
    (hσσ' : (strictRingGalois (σ * σ')).comp ι = ι) (τ τ' : F →+* F)
    (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x)
    (hx' : x ≫ strictChartSpecialGalois f σ' hσ' = Spec.map (CommRingCat.ofHom τ') ≫ x)
    (hxx' : x ≫ strictChartSpecialGalois f (σ * σ') hσσ' =
      Spec.map (CommRingCat.ofHom (τ.comp τ')) ≫ x)
    (e : Spec.map (CommRingCat.ofHom τ) ≫ Spec.map (CommRingCat.ofHom τ') =
      Spec.map (CommRingCat.ofHom (τ.comp τ'))) :
    arithmeticNearbyStalkAction Λ B x (σ * σ') hσσ' (τ.comp τ') hxx' =
      arithmeticNearbyStalkAction Λ B x σ' hσ' τ' hx' ≫
        arithmeticNearbyStalkAction Λ B x σ hσ τ hx :=
  stalkAction_comp_aux (derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F))))
    (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ))))
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ'))))
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (Spec.map (CommRingCat.ofHom (τ.comp τ')))))
    (leftDerivedUpperStarCompOfEq Λ e)
    (arithmeticNearbyStalkSections Λ B x) (arithmeticNearbyStalk Λ B x) rfl
    (arithmeticNearbyStalkTransport Λ B x σ hσ τ hx)
    (arithmeticNearbyStalkTransport Λ B x σ' hσ' τ' hx')
    (arithmeticNearbyStalkTransport Λ B x (σ * σ') hσσ' (τ.comp τ') hxx')
    (L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map
        ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).counit.app
          (arithmeticNearbyStalk Λ B x)) ≫
      arithmeticNearbyStalkTransport Λ B x σ hσ τ hx)
    (L((Spec.map (CommRingCat.ofHom τ'))^*⟦Λ⟧).map
        ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).counit.app
          (arithmeticNearbyStalk Λ B x)) ≫
      arithmeticNearbyStalkTransport Λ B x σ' hσ' τ' hx')
    (L((Spec.map (CommRingCat.ofHom (τ.comp τ')))^*⟦Λ⟧).map
        ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).counit.app
          (arithmeticNearbyStalk Λ B x)) ≫
      arithmeticNearbyStalkTransport Λ B x (σ * σ') hσσ' (τ.comp τ') hxx')
    HEq.rfl HEq.rfl HEq.rfl
    ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).homEquiv _ _
      ((leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ)))).hom.app
          (arithmeticNearbyStalkSections Λ B x) ≫
        L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map
          ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).counit.app
            (arithmeticNearbyStalk Λ B x)) ≫
        arithmeticNearbyStalkTransport Λ B x σ hσ τ hx))
    ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).homEquiv _ _
      ((leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ')))).hom.app
          (arithmeticNearbyStalkSections Λ B x) ≫
        L((Spec.map (CommRingCat.ofHom τ'))^*⟦Λ⟧).map
          ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).counit.app
            (arithmeticNearbyStalk Λ B x)) ≫
        arithmeticNearbyStalkTransport Λ B x σ' hσ' τ' hx'))
    ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).homEquiv _ _
      ((leftDerivedUpperStarCompOfEq Λ
          (comp_toSpecZ (Spec.map (CommRingCat.ofHom (τ.comp τ'))))).hom.app
          (arithmeticNearbyStalkSections Λ B x) ≫
        L((Spec.map (CommRingCat.ofHom (τ.comp τ')))^*⟦Λ⟧).map
          ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).counit.app
            (arithmeticNearbyStalk Λ B x)) ≫
        arithmeticNearbyStalkTransport Λ B x (σ * σ') hσσ' (τ.comp τ') hxx'))
    HEq.rfl HEq.rfl HEq.rfl
    (arithmeticNearbyStalkAction Λ B x σ hσ τ hx) (arithmeticNearbyStalkAction Λ B x σ' hσ' τ' hx')
    (arithmeticNearbyStalkAction Λ B x (σ * σ') hσσ' (τ.comp τ') hxx') rfl rfl rfl
    (arithmeticNearbyStalkTransport_mul Λ B x σ σ' hσ hσ' hσσ' τ τ' hx hx' hxx' e)
    (leftDerivedUpperStarCompOfEq_hom_app_assoc' Λ e
      (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ')))
      (comp_toSpecZ (Spec.map (CommRingCat.ofHom (τ.comp τ'))))
      (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ))) (arithmeticNearbyStalkSections Λ B x))

theorem specMap_ofHom_eq_id_of_eq {τ : F →+* F} (hτ : τ = RingHom.id F) :
    Spec.map (CommRingCat.ofHom τ) = 𝟙 _ := by
  subst hτ
  exact specMap_ofHom_id

set_option maxHeartbeats 100000 in
/-- The unit law for a ring map `τ` equal to the identity. -/
theorem arithmeticNearbyStalkAction_eq_id_of_eq
    (h1 : (strictRingGalois (1 : Gal(endGenericClosure k/endField k))).comp ι = ι)
    (τ : F →+* F) (hx1 : x ≫ strictChartSpecialGalois f (1 : Gal(endGenericClosure k/endField k)) h1 =
      Spec.map (CommRingCat.ofHom τ) ≫ x) (hτ : τ = RingHom.id F) :
    arithmeticNearbyStalkAction Λ B x (1 : Gal(endGenericClosure k/endField k)) h1 τ hx1 = 𝟙 _ :=
  map_homEquiv_eq_id_of_eq_id_of_heq Λ
    (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ))) (specMap_ofHom_eq_id_of_eq hτ)
    (arithmeticNearbyStalkSections Λ B x) rfl
    (arithmeticNearbyStalkTransport Λ B x (1 : Gal(endGenericClosure k/endField k)) h1 τ hx1)
    ((arithmeticNearbyStalkTransport_eq Λ B x (1 : Gal(endGenericClosure k/endField k)) h1
      τ hx1).trans
      (pullbackSquareComparison_hom_app_comp_map_of_eq_id Λ (specMap_ofHom_eq_id_of_eq hτ)
        (strictChartSpecialGalois_one h1) _ _ (nearbyCyclesAction_one Λ B h1)))
    (L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map
        ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).counit.app
          (arithmeticNearbyStalk Λ B x)) ≫
      arithmeticNearbyStalkTransport Λ B x (1 : Gal(endGenericClosure k/endField k)) h1 τ hx1)
    HEq.rfl
    ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).homEquiv _ _
      ((leftDerivedUpperStarCompOfEq Λ
          (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ)))).hom.app
          (arithmeticNearbyStalkSections Λ B x) ≫
        L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map
          ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).counit.app
            (arithmeticNearbyStalk Λ B x)) ≫
        arithmeticNearbyStalkTransport Λ B x (1 : Gal(endGenericClosure k/endField k)) h1 τ hx1))
    HEq.rfl
    (arithmeticNearbyStalkAction Λ B x (1 : Gal(endGenericClosure k/endField k)) h1 τ hx1) rfl

theorem arithmeticNearbyStalkAction_one
    (h1 : (strictRingGalois (1 : Gal(endGenericClosure k/endField k))).comp ι = ι)
    (hx1 : x ≫ strictChartSpecialGalois f (1 : Gal(endGenericClosure k/endField k)) h1 =
      Spec.map (CommRingCat.ofHom (RingHom.id F)) ≫ x) :
    arithmeticNearbyStalkAction Λ B x (1 : Gal(endGenericClosure k/endField k)) h1
      (RingHom.id F) hx1 = 𝟙 _ :=
  arithmeticNearbyStalkAction_eq_id_of_eq Λ B x h1 (RingHom.id F) hx1 rfl

/-- The composition law for a ring map `ττ` equal to the composite `τ.comp τ'`. -/
theorem arithmeticNearbyStalkAction_mul_of_eq (σ σ' : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) (hσ' : (strictRingGalois σ').comp ι = ι)
    (hσσ' : (strictRingGalois (σ * σ')).comp ι = ι) (τ τ' ττ : F →+* F) (hττ : ττ = τ.comp τ')
    (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x)
    (hx' : x ≫ strictChartSpecialGalois f σ' hσ' = Spec.map (CommRingCat.ofHom τ') ≫ x)
    (hxx' : x ≫ strictChartSpecialGalois f (σ * σ') hσσ' = Spec.map (CommRingCat.ofHom ττ) ≫ x) :
    arithmeticNearbyStalkAction Λ B x (σ * σ') hσσ' ττ hxx' =
      arithmeticNearbyStalkAction Λ B x σ' hσ' τ' hx' ≫
        arithmeticNearbyStalkAction Λ B x σ hσ τ hx := by
  subst hττ
  exact arithmeticNearbyStalkAction_mul Λ B x σ σ' hσ hσ' hσσ' τ τ' hx hx' hxx'
    (specMap_ofHom_comp_ofHom τ τ')

theorem arithmeticNearbyStalkAction_congr (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) {τ τ' : F →+* F} (hτ : τ = τ')
    (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x) :
    arithmeticNearbyStalkAction Λ B x σ hσ τ hx =
      arithmeticNearbyStalkAction Λ B x σ hσ τ' (by rw [← hτ]; exact hx) := by
  subst hτ
  rfl

end Stalk

end Langlands.Henniart.Laumon
