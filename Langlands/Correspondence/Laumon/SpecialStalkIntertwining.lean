import Langlands.Correspondence.Laumon.SpecialStalkTransportLaws

/-!
# Intertwining of stalk actions by transports of stalks

The stalk action `pointStalkAction` of `σ` on the stalk complex of `C` at `x` is the transport of
stalks `specialStalkTransport` along the endomorphism `s_σ` of the strict special fibre, the map
`act σ : L(s_σ)^* C ⟶ C` and the endomorphism `Spec τ` of the point
(`pointStalkAction_eq_specialStalkTransport`).

If `M : Ls^* C ⟶ C'` intertwines `a_σ : L(s_σ)^* C ⟶ C` with `a_σ' : L(s_σ')^* C' ⟶ C'` for
`s_σ' ≫ s = s ≫ s_σ`, in the sense that the two composites `L(s ≫ s_σ)^* C ⟶ C'` agree, then the
transport of stalks along `M` intertwines the transports along `a_σ` and `a_σ'` at every point
fixed by the three endomorphisms up to commuting endomorphisms of the point
(`specialStalkTransport_intertwining`). Both composites are the transport along `s ≫ s_σ` by the
composition law `specialStalkTransport_comp`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

open Lean Meta Elab Tactic in
/-- Replace every `let` expression in the goal by its body with the value substituted. -/
local elab "inline_lets" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← Langlands.Tactic.inlineLocalDefinitions (← g.getType)
  replaceMainGoal [← g.replaceTargetDefEq t]

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k)))

set_option maxHeartbeats 1000000 in
/-- The stalk action of `σ` at `x` is the transport of stalks along the endomorphism `s_σ` of the
strict special fibre, the map `act σ` and the endomorphism `Spec τ` of the point. -/
theorem pointStalkAction_eq_specialStalkTransport
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial (endStrictRingHom k) f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial (endStrictRingHom k) f))))
    (act : ∀ (σ : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
    {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial (endStrictRingHom k) f)
    (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k)
    (τ : F →+* F)
    (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x) :
    pointStalkAction Λ f C act x σ hσ τ hx =
      specialStalkTransport Λ f (strictChartSpecialGalois f σ hσ) (act σ hσ) x
        (Spec.map (CommRingCat.ofHom τ)) hx := by
  refine Eq.trans ?_ (specialStalkTransport_eq Λ f (strictChartSpecialGalois f σ hσ) (act σ hσ) x
    (Spec.map (CommRingCat.ofHom τ)) hx).symm
  delta pointStalkAction pointStalkComplex
  inline_lets
  exact_mod_proofs_lenient stalkTransport_eq_aux Λ (strictChartSpecialGalois f σ hσ) (act σ hσ) x
    (Spec.map (CommRingCat.ofHom τ)) hx

set_option maxHeartbeats 400000 in
/-- **Intertwining of transports of stalks.** Let `M : Ls^* C ⟶ C'`, `a : L(s_σ)^* C ⟶ C` and
`a' : L(s_σ')^* C' ⟶ C'` with `s_σ' ≫ s = s ≫ s_σ`, such that the composites
`L(s ≫ s_σ)^* C ≅ Ls^* L(s_σ)^* C ⟶ Ls^* C ⟶ C'` and
`L(s ≫ s_σ)^* C = L(s_σ' ≫ s)^* C ≅ L(s_σ')^* Ls^* C ⟶ L(s_σ')^* C' ⟶ C'` agree. Then at a point
`x` with `x ≫ s = e ≫ x`, `x ≫ s_σ = e_σ ≫ x`, `x ≫ s_σ' = e_σ' ≫ x` and `e_σ' ≫ e = e ≫ e_σ`,
the transport of stalks along `M` intertwines the transports along `a` and `a'`. -/
theorem specialStalkTransport_intertwining
    (s sσ sσ' :
      strictChartSpecial (endStrictRingHom k) f ⟶ strictChartSpecial (endStrictRingHom k) f)
    {C C' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial (endStrictRingHom k) f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial (endStrictRingHom k) f)))}
    (a : L((sσ)^*⟦Λ⟧).obj C ⟶ C) (a' : L((sσ')^*⟦Λ⟧).obj C' ⟶ C') (M : L((s)^*⟦Λ⟧).obj C ⟶ C')
    (eS : sσ' ≫ s = s ≫ sσ)
    (hM : (leftDerivedUpperStarCompOfEq Λ (rfl : s ≫ sσ = s ≫ sσ)).hom.app C ≫
        L((s)^*⟦Λ⟧).map a ≫ M =
      (leftDerivedUpperStarCompOfEq Λ eS).hom.app C ≫ L((sσ')^*⟦Λ⟧).map M ≫ a')
    {F : Type u} {_ : CommRing F} (x : Spec (.of F) ⟶ strictChartSpecial (endStrictRingHom k) f)
    (e eσ eσ' : Spec (.of F) ⟶ Spec (.of F)) (hx : x ≫ s = e ≫ x) (hxσ : x ≫ sσ = eσ ≫ x)
    (hxσ' : x ≫ sσ' = eσ' ≫ x) (he : eσ' ≫ e = e ≫ eσ) :
    specialStalkTransport Λ f sσ a x eσ hxσ ≫ specialStalkTransport Λ f s M x e hx =
      specialStalkTransport Λ f s M x e hx ≫ specialStalkTransport Λ f sσ' a' x eσ' hxσ' := by
  have hx₁₂ : x ≫ (s ≫ sσ) = (e ≫ eσ) ≫ x := by
    rw [← Category.assoc, hx, Category.assoc, hxσ, ← Category.assoc]
  refine (specialStalkTransport_comp Λ f sσ s (s ≫ sσ) a M x eσ e (e ≫ eσ) hxσ hx hx₁₂ rfl
    rfl).symm.trans ?_
  refine Eq.trans ?_ (specialStalkTransport_comp Λ f s sσ' (s ≫ sσ) M a' x e eσ' (e ≫ eσ) hx hxσ'
    hx₁₂ eS he)
  exact congrArg (fun m => specialStalkTransport Λ f (s ≫ sσ) m x (e ≫ eσ) hx₁₂) hM

set_option maxHeartbeats 400000 in
/-- **Intertwining of stalk actions.** If `M : Ls^* C ⟶ C'` intertwines `act σ` with `act' σ'` as
in `specialStalkTransport_intertwining`, then at a point `x : Spec F ⟶ X_s` of the strict special
fibre whose domain endomorphisms `Spec τ`, `Spec τ_σ`, `Spec τ_σ'` satisfy `x ≫ s = Spec τ ≫ x`,
`x ≫ s_σ = Spec τ_σ ≫ x`, `x ≫ s_σ' = Spec τ_σ' ≫ x` and `Spec τ_σ' ≫ Spec τ = Spec τ ≫ Spec τ_σ`,
the transport of stalks `T` along `M` at `x` intertwines the stalk action of `σ` on the stalk of
`C` with that of `σ'` on the stalk of `C'`: `pointStalkAction σ ≫ T = T ≫ pointStalkAction σ'`
in diagram order. -/
theorem pointStalkAction_intertwining
    (s : strictChartSpecial (endStrictRingHom k) f ⟶ strictChartSpecial (endStrictRingHom k) f)
    {C C' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial (endStrictRingHom k) f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial (endStrictRingHom k) f)))}
    (act : ∀ (σ : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
    (act' : ∀ (σ : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C' ⟶ C')
    (M : L((s)^*⟦Λ⟧).obj C ⟶ C')
    (σ σ' : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k)
    (hσ' : (strictRingGalois σ').comp (endStrictRingHom k) = endStrictRingHom k)
    (eS : strictChartSpecialGalois f σ' hσ' ≫ s = s ≫ strictChartSpecialGalois f σ hσ)
    (hM : (leftDerivedUpperStarCompOfEq Λ (rfl : s ≫ strictChartSpecialGalois f σ hσ =
          s ≫ strictChartSpecialGalois f σ hσ)).hom.app C ≫ L((s)^*⟦Λ⟧).map (act σ hσ) ≫ M =
      (leftDerivedUpperStarCompOfEq Λ eS).hom.app C ≫
        L((strictChartSpecialGalois f σ' hσ')^*⟦Λ⟧).map M ≫ act' σ' hσ')
    {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial (endStrictRingHom k) f)
    (τ τσ τσ' : F →+* F) (hx : x ≫ s = Spec.map (CommRingCat.ofHom τ) ≫ x)
    (hxσ : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τσ) ≫ x)
    (hxσ' : x ≫ strictChartSpecialGalois f σ' hσ' = Spec.map (CommRingCat.ofHom τσ') ≫ x)
    (he : Spec.map (CommRingCat.ofHom τσ') ≫ Spec.map (CommRingCat.ofHom τ) =
      Spec.map (CommRingCat.ofHom τ) ≫ Spec.map (CommRingCat.ofHom τσ)) :
    pointStalkAction Λ f C act x σ hσ τσ hxσ ≫
        specialStalkTransport Λ f s M x (Spec.map (CommRingCat.ofHom τ)) hx =
      specialStalkTransport Λ f s M x (Spec.map (CommRingCat.ofHom τ)) hx ≫
        pointStalkAction Λ f C' act' x σ' hσ' τσ' hxσ' := by
  rw [pointStalkAction_eq_specialStalkTransport Λ f C act x σ hσ τσ hxσ,
    pointStalkAction_eq_specialStalkTransport Λ f C' act' x σ' hσ' τσ' hxσ']
  exact specialStalkTransport_intertwining Λ f s (strictChartSpecialGalois f σ hσ)
    (strictChartSpecialGalois f σ' hσ') (act σ hσ) (act' σ' hσ') M eS hM x
    (Spec.map (CommRingCat.ofHom τ)) (Spec.map (CommRingCat.ofHom τσ))
    (Spec.map (CommRingCat.ofHom τσ')) hx hxσ hxσ' he

end Langlands.Henniart.Laumon
