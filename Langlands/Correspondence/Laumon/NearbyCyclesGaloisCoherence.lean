import WeilConjectures.SixFunctors.NearbyCycles.ExchangeId
import WeilConjectures.SixFunctors.NearbyCycles.AutActionTrivial
import WeilConjectures.SixFunctors.NearbyCycles.HomComp
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.SquareComparisonCoherence
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperStarCoherence

/-!
# Coherence of the composition isomorphisms of derived pullbacks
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

/-- If `x ≫ y = z ≫ w` with `x, z, w` isomorphisms, then `y ≫ w⁻¹ ≫ z⁻¹ = x⁻¹`. -/
theorem comp_inv_comp_inv_eq_inv_aux {D : Type*} [Category D] {P Q R S : D} (x : P ≅ Q)
    (y : Q ⟶ R) (z : P ≅ S) (w : S ≅ R) (h : x.hom ≫ y = z.hom ≫ w.hom) :
    y ≫ w.inv ≫ z.inv = x.inv := by
  rw [← cancel_epi x.hom, reassoc_of% h, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Iso.hom_inv_id]

/-- The adjoint of a composite of semilinear maps through the counit. -/
theorem homEquiv_comp_aux {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) {LT LT' LTT' : D ⥤ D} (cT : F ⟶ F ⋙ LT) (cT' : F ⟶ F ⋙ LT')
    (cTT' : F ⟶ F ⋙ LTT') (ce : LTT' ⟶ LT' ⋙ LT) {St : D}
    (h : cTT'.app (G.obj St) ≫ ce.app (F.obj (G.obj St)) =
      cT.app (G.obj St) ≫ LT.map (cT'.app (G.obj St)))
    (tr : LT.obj St ⟶ St) (tr' : LT'.obj St ⟶ St) :
    adj.homEquiv _ _ (cTT'.app (G.obj St) ≫ LTT'.map (adj.counit.app St) ≫ ce.app St ≫
        LT.map tr' ≫ tr) =
      adj.homEquiv _ _ (cT'.app (G.obj St) ≫ LT'.map (adj.counit.app St) ≫ tr') ≫
        adj.homEquiv _ _ (cT.app (G.obj St) ≫ LT.map (adj.counit.app St) ≫ tr) := by
  rw [← Adjunction.homEquiv_naturality_left]
  congr 1
  have key : F.map (adj.homEquiv _ _ (cT'.app (G.obj St) ≫ LT'.map (adj.counit.app St) ≫ tr')) ≫
      adj.counit.app St = cT'.app (G.obj St) ≫ LT'.map (adj.counit.app St) ≫ tr' := by
    have := adj.homEquiv_counit (g := adj.homEquiv _ _
      (cT'.app (G.obj St) ≫ LT'.map (adj.counit.app St) ≫ tr'))
    rwa [Equiv.symm_apply_apply, eq_comm] at this
  have h1 := cT.naturality (adj.homEquiv _ _ (cT'.app (G.obj St) ≫ LT'.map (adj.counit.app St) ≫ tr'))
  have h2 := ce.naturality (adj.counit.app St)
  simp only [Functor.comp_map] at h1 h2
  rw [reassoc_of% h1, ← LT.map_comp_assoc, key, reassoc_of% h2, reassoc_of% h]
  simp only [Functor.map_comp, Category.assoc]

end Abstract

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

section Comp

variable {W X Y Z : Scheme.{u}}

/-- The transported composition isomorphism is the composition isomorphism after an `eqToHom`. -/
theorem leftDerivedUpperStarCompOfEq_hom_app_eq {p : X ⟶ Y} {q : Y ⟶ Z} {pq : X ⟶ Z}
    (h : p ≫ q = pq)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj Λ Z))) :
    (leftDerivedUpperStarCompOfEq Λ h).hom.app K =
      eqToHom (by rw [h] : L((pq)^*⟦Λ⟧).obj K = L((p ≫ q)^*⟦Λ⟧).obj K) ≫
        (leftDerivedUpperStarComp Λ p q).hom.app K := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  rfl

/-- **Associativity** of the transported composition isomorphisms. -/
theorem leftDerivedUpperStarCompOfEq_hom_app_assoc {a : W ⟶ X} {b : X ⟶ Y} {c : Y ⟶ Z}
    {ab : W ⟶ Y} {bc : X ⟶ Z} {abc : W ⟶ Z} (hab : a ≫ b = ab) (hbc : b ≫ c = bc)
    (h₁ : ab ≫ c = abc) (h₂ : a ≫ bc = abc)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj Λ Z))) :
    (leftDerivedUpperStarCompOfEq Λ h₁).hom.app K ≫
        (leftDerivedUpperStarCompOfEq Λ hab).hom.app (L((c)^*⟦Λ⟧).obj K) =
      (leftDerivedUpperStarCompOfEq Λ h₂).hom.app K ≫
        L((a)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ hbc).hom.app K) := by
  subst hab hbc h₁
  rw [leftDerivedUpperStarCompOfEq_hom_app_eq Λ h₂]
  exact (leftDerivedUpperStarComp_assoc_app Λ a b c K).trans (Category.assoc _ _ _).symm

/-- **Associativity** of the transported composition isomorphisms, with inverses. -/
theorem leftDerivedUpperStarCompOfEq_inv_app_assoc {a : W ⟶ X} {b : X ⟶ Y} {c : Y ⟶ Z}
    {ab : W ⟶ Y} {bc : X ⟶ Z} {abc : W ⟶ Z} (hab : a ≫ b = ab) (hbc : b ≫ c = bc)
    (h₁ : ab ≫ c = abc) (h₂ : a ≫ bc = abc)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj Λ Z))) :
    (leftDerivedUpperStarCompOfEq Λ hab).hom.app (L((c)^*⟦Λ⟧).obj K) ≫
        L((a)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ hbc).inv.app K) ≫
        (leftDerivedUpperStarCompOfEq Λ h₂).inv.app K =
      (leftDerivedUpperStarCompOfEq Λ h₁).inv.app K :=
  comp_inv_comp_inv_eq_inv_aux ((leftDerivedUpperStarCompOfEq Λ h₁).app K) _
    ((leftDerivedUpperStarCompOfEq Λ h₂).app K)
    (L((a)^*⟦Λ⟧).mapIso ((leftDerivedUpperStarCompOfEq Λ hbc).app K))
    (leftDerivedUpperStarCompOfEq_hom_app_assoc Λ hab hbc h₁ h₂ K)

/-- `leftDerivedUpperStarCompOfEq_inv_app_assoc` for endomorphisms `a, b` with `b ≫ c = c`,
`a ≫ c = c` and `(a ≫ b) ≫ c = c`, stated for an object `P` equal to `Lc^* K` and morphisms
`y, z, w` equal (heterogeneously) to the inverse composition isomorphisms at `K`. -/
theorem leftDerivedUpperStarCompOfEq_inv_app_assoc_of_heq {a b ab : X ⟶ X} {c : X ⟶ Z}
    (hab : a ≫ b = ab) (hbc : b ≫ c = c) (h₁ : ab ≫ c = c) (h₂ : a ≫ c = c)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj Λ Z)))
    (P : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) (hP : L((c)^*⟦Λ⟧).obj K = P)
    (y : L((b)^*⟦Λ⟧).obj P ⟶ P) (z : L((a)^*⟦Λ⟧).obj P ⟶ P) (w : L((ab)^*⟦Λ⟧).obj P ⟶ P)
    (hy : HEq y ((leftDerivedUpperStarCompOfEq Λ hbc).inv.app K))
    (hz : HEq z ((leftDerivedUpperStarCompOfEq Λ h₂).inv.app K))
    (hw : HEq w ((leftDerivedUpperStarCompOfEq Λ h₁).inv.app K)) :
    (leftDerivedUpperStarCompOfEq Λ hab).hom.app P ≫ L((a)^*⟦Λ⟧).map y ≫ z = w := by
  subst hP
  obtain rfl := eq_of_heq hy
  obtain rfl := eq_of_heq hz
  obtain rfl := eq_of_heq hw
  exact leftDerivedUpperStarCompOfEq_inv_app_assoc Λ hab hbc h₁ h₂ K

/-- For `a = 𝟙` the inverse transported composition isomorphism of `a ≫ q = q` is the identity
isomorphism `L(𝟙)^* ≅ 𝟭`. -/
theorem eqToHom_comp_leftDerivedUpperStarCompOfEq_inv_app {a : X ⟶ X} {q : X ⟶ Y}
    (e : a = 𝟙 X) (h : a ≫ q = q)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ Y))) :
    eqToHom (by rw [e] : L((𝟙 X)^*⟦Λ⟧).obj (L((q)^*⟦Λ⟧).obj K) =
        L((a)^*⟦Λ⟧).obj (L((q)^*⟦Λ⟧).obj K)) ≫
        (leftDerivedUpperStarCompOfEq Λ h).inv.app K =
      (leftDerivedUpperStarId Λ X).hom.app (L((q)^*⟦Λ⟧).obj K) := by
  subst e
  rw [eqToHom_refl, Category.id_comp, ← cancel_epi ((leftDerivedUpperStarCompOfEq Λ h).hom.app K),
    Iso.hom_inv_id_app, leftDerivedUpperStarCompOfEq_hom_app_comp_leftDerivedUpperStarId]
  rfl

end Comp

section Identity

variable {Y Z : Scheme.{u}}

/-- The pullback comparison of a square `x ≫ s = T ≫ x` with `T` and `s` identities, followed by
`Lx^*` of an action which is the identity isomorphism `L(𝟙)^* ≅ 𝟭`, is the identity isomorphism. -/
theorem pullbackSquareComparison_hom_app_comp_map_of_eq_id {x : Y ⟶ Z} {T : Y ⟶ Y} {s : Z ⟶ Z}
    (hT : T = 𝟙 Y) (hs : s = 𝟙 Z) (hx : CommSq x T s x)
    {K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj Λ Z))} (act : L((s)^*⟦Λ⟧).obj K ⟶ K)
    (hact : act = eqToHom (by rw [hs] : L((s)^*⟦Λ⟧).obj K = L((𝟙 Z)^*⟦Λ⟧).obj K) ≫
      (leftDerivedUpperStarId Λ Z).hom.app K) :
    (pullbackSquareComparison Λ hx).hom.app K ≫ L((x)^*⟦Λ⟧).map act =
      eqToHom (by rw [hT] : L((T)^*⟦Λ⟧).obj (L((x)^*⟦Λ⟧).obj K) =
          L((𝟙 Y)^*⟦Λ⟧).obj (L((x)^*⟦Λ⟧).obj K)) ≫
        (leftDerivedUpperStarId Λ Y).hom.app (L((x)^*⟦Λ⟧).obj K) := by
  subst hT hs hact
  have h : (leftDerivedUpperStarId Λ Z).inv.app K ≫
      eqToHom (rfl : L((𝟙 Z)^*⟦Λ⟧).obj K = L((𝟙 Z)^*⟦Λ⟧).obj K) ≫
        (leftDerivedUpperStarId Λ Z).hom.app K = 𝟙 _ := by
    rw [eqToHom_refl, Category.id_comp]
    exact Iso.inv_hom_id_app _ _
  rw [pullbackSquareComparison_hom_app_id_right, Category.assoc, ← Functor.map_comp, h,
    eqToHom_refl, Category.id_comp]
  exact (congrArg (_ ≫ ·) (L((x)^*⟦Λ⟧).map_id _)).trans (Category.comp_id _)

/-- The adjoint of the composite `Lπ^* Rπ_* St ≅ LT^* Lπ^* Rπ_* St ⟶ LT^* St ⟶ St` of a
morphism `T` equal to the identity and a map `LT^* St ⟶ St` which is the identity isomorphism
`L(𝟙)^* ≅ 𝟭`, for `π : Y ⟶ Spec ℤ`, is the identity. -/
theorem homEquiv_eq_id_of_eq_id {T : Y ⟶ Y} (hT : T ≫ toSpecZ Y = toSpecZ Y) (eT : T = 𝟙 Y)
    {St : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ Y))} (tr : L((T)^*⟦Λ⟧).obj St ⟶ St)
    (htr : tr = eqToHom (by rw [eT] : L((T)^*⟦Λ⟧).obj St = L((𝟙 Y)^*⟦Λ⟧).obj St) ≫
      (leftDerivedUpperStarId Λ Y).hom.app St) :
    (derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y)).homEquiv _ _
        ((leftDerivedUpperStarCompOfEq Λ hT).hom.app (R((toSpecZ Y)_*⟦Λ⟧).obj St) ≫
          L((T)^*⟦Λ⟧).map ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y)).counit.app St) ≫
          tr) = 𝟙 _ := by
  subst eT htr
  have h₁ := (leftDerivedUpperStarId Λ Y).hom.naturality
    ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y)).counit.app St)
  have h₂ := leftDerivedUpperStarCompOfEq_hom_app_comp_leftDerivedUpperStarId Λ hT
    (R((toSpecZ Y)_*⟦Λ⟧).obj St)
  dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj] at h₁ h₂
  have h₃ : (leftDerivedUpperStarCompOfEq Λ hT).hom.app (R((toSpecZ Y)_*⟦Λ⟧).obj St) ≫
      L((𝟙 Y)^*⟦Λ⟧).map ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y)).counit.app St) ≫
      (leftDerivedUpperStarId Λ Y).hom.app St =
        (derivedUpperStarLowerStarAdjunction Λ (toSpecZ Y)).counit.app St := by
    rw [h₁, reassoc_of% h₂, eqToHom_refl]
    exact Category.id_comp _
  rw [eqToHom_refl, Category.id_comp, h₃, ← Adjunction.homEquiv_symm_id, Equiv.apply_symm_apply]

end Identity

section Models

variable {X X' : Scheme.{u}} {M : NearbyCyclesModel X X'}

/-- The pullback exchange of a morphism of models over morphisms equal to the identities agrees,
up to `eqToHom`s, with that of a morphism of models over the identities with the same components
on total spaces and generic fibres. -/
theorem pullbackExchange_app_eq_of_eq_id {f : X ⟶ X} {f' : X' ⟶ X'} (φ : M.Hom M f f')
    (ψ : M.Hom M (𝟙 X) (𝟙 X')) (hf : f = 𝟙 X) (hf' : f' = 𝟙 X') (ht : φ.total = ψ.total)
    (hg : φ.generic = ψ.generic)
    (A : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    (φ.pullbackExchange Λ).app A =
      eqToHom (by rw [hf'] : L((f')^*⟦Λ⟧).obj ((M.nearbyCycles Λ).obj A) =
          L((𝟙 X')^*⟦Λ⟧).obj ((M.nearbyCycles Λ).obj A)) ≫
        (ψ.pullbackExchange Λ).app A ≫
        eqToHom (by rw [hf] : (M.nearbyCycles Λ).obj (L((𝟙 X)^*⟦Λ⟧).obj A) =
          (M.nearbyCycles Λ).obj (L((f)^*⟦Λ⟧).obj A)) := by
  subst hf hf'
  have e : φ = ψ := by
    cases φ
    cases ψ
    dsimp only at ht hg
    subst ht hg
    rfl
  subst e
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp]
  exact (Category.comp_id _).symm

end Models

end Langlands.Henniart.Laumon
