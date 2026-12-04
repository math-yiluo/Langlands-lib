import Langlands.Correspondence.Laumon.LocalFourierSlopeBoundReduction

/-!
# Reduction of the local Fourier equivalence onto slopes `< 1`

The two composition isomorphisms of Laumon (2.5.6), the slope bound for `F^(0,∞')` and the full
faithfulness of `W ↦ a^* W(1)` make `F^(0,∞')` an equivalence from the arithmetic lisse sheaves
at the origin onto those at the dual infinity with all slopes `< 1`, with quasi-inverse
`W ↦ a^* G(W)(1)`, preserving and reflecting irreducibility (Laumon 1987, Théorème (2.4.3)(i) b)–c)
and (ii) b), p. 163).
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

namespace Langlands.Henniart.Laumon

/-- The reduction of the local Fourier equivalence to the two composition isomorphisms, the
slope bound and the invariance statement for the reflected Tate twist. -/
def LocalFourierEquivalenceReductionStatement : Prop :=
  LocalFourierLeftCompositionStatement.{u} → LocalFourierExchangedCompositionStatement.{u} →
    LocalFourierSlopeLessThanOneStatement.{u} →
      LocalFourierReflectionTateInvarianceStatement.{u} →
        LocalFourierEquivalenceStatement.{u}

section Simple

variable {C D : Type*} [Category C] [Category D] [HasZeroMorphisms C] [HasZeroMorphisms D]

/-- A full, faithful and essentially surjective functor sends simple objects to simple
objects. -/
theorem simple_obj_of_full_faithful_essSurj (F : C ⥤ D) [F.Full] [F.Faithful] [F.EssSurj]
    (X : C) [Simple X] : Simple (F.obj X) where
  mono_isIso_iff_nonzero {Y} f _ := by
    let i : F.obj (F.objPreimage Y) ≅ Y := F.objObjPreimageIso Y
    let g : F.objPreimage Y ⟶ X := F.preimage (i.hom ≫ f)
    have hg : F.map g = i.hom ≫ f := F.map_preimage _
    have : Mono (F.map g) := by rw [hg]; infer_instance
    have : Mono g := F.mono_of_mono_map this
    have h0 : f = 0 ↔ g = 0 := by
      rw [← F.map_eq_zero_iff, hg]
      constructor
      · rintro rfl
        exact comp_zero
      · intro h
        simpa using congrArg (i.inv ≫ ·) h
    rw [← isIso_comp_left_iff i.hom f, ← hg, isIso_iff_of_reflects_iso g F, Ne, h0]
    exact Simple.mono_isIso_iff_nonzero g

/-- An equivalence preserves and reflects simple objects. -/
theorem simple_iff_simple_functor_obj (e : C ≌ D) (X : C) : Simple X ↔ Simple (e.functor.obj X) :=
  ⟨fun _ => simple_obj_of_full_faithful_essSurj e.functor X, fun _ => by
    have := simple_obj_of_full_faithful_essSurj e.inverse (e.functor.obj X)
    exact Simple.of_iso (Y := e.inverse.obj (e.functor.obj X)) (e.unitIso.app X)⟩

end Simple

section SlopeLisse

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]

/-- A morphism with injective stalk map does not increase slope dimensions. -/
theorem endSlopeDim_le_of_injective {Y W : ProEtale.LisseSheaf ℓ (Spec (.of (endField k)))}
    (a : Y ⟶ W) (ha : Function.Injective (lisseStalkMap ℓ (endField k) (endGenericClosure k) a))
    (μ : ℝ) : endSlopeDim Y μ ≤ endSlopeDim W μ := by
  rw [endSlopeDim_eq_rep, endSlopeDim_eq_rep]
  calc _ = Module.finrank (PadicAlgCl ℓ)
        ((slopeSummand (MonoidHom.id _) (endCompletedRep Y) μ).map
          (endCompletedIntertwining a).toLinearMap) :=
        (Submodule.equivMapOfInjective _ ha _).finrank_eq
    _ ≤ _ := Submodule.finrank_mono (slopeSummand_map_le _ (endCompletedIntertwining a) μ)

/-- The lisse sheaves with all slopes `< 1` are closed under morphisms with injective stalk
maps. -/
theorem endLisseSlopesLessThanOne_of_injective {Y W : LocalFourierEndLisse k ℓ .dualInfinity}
    (a : Y ⟶ W) (ha : Function.Injective (lisseStalkMap ℓ (endField k) (endGenericClosure k) a))
    (hW : endLisseSlopesLessThanOne k ℓ W) : endLisseSlopesLessThanOne k ℓ Y :=
  (endLisseSlopesLessThanOne_iff Y).2 fun μ hμ => Nat.eq_zero_of_le_zero
    ((endSlopeDim_le_of_injective a ha μ).trans ((endLisseSlopesLessThanOne_iff W).1 hW μ hμ).le)

/-- A monomorphism in `LocalFourierSlopeLisse` is a monomorphism of lisse sheaves: its kernel
on stalks is the stalk of a lisse subsheaf with slopes `< 1`, which it kills. -/
theorem mono_hom_of_mono_slopeLisse {Y W : LocalFourierSlopeLisse k ℓ} (m : Y ⟶ W) [Mono m] :
    Mono m.hom := by
  rw [mono_iff_injective_lisseStalkMap ℓ (Ω := endGenericClosure k)]
  have hK : ∀ σ, ∀ v ∈ LinearMap.ker (lisseStalkMap ℓ (endField k) (endGenericClosure k) m.hom),
      fieldMonodromy ℓ (endField k) (endGenericClosure k) Y.obj σ v ∈
        LinearMap.ker (lisseStalkMap ℓ (endField k) (endGenericClosure k) m.hom) := by
    intro σ v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [lisseStalkMap_fieldMonodromy, hv, map_zero]
  obtain ⟨Y', a, ha, hrange⟩ := exists_fieldLisseSubsheaf ℓ Y.obj _ hK
  have hY' : endLisseSlopesLessThanOne k ℓ Y' :=
    endLisseSlopesLessThanOne_of_injective a ha Y.property
  have h0' : a ≫ m.hom = 0 := fieldLisseHom_ext ℓ (Ω := endGenericClosure k) <| by
    rw [fieldLisseStalkMap_comp, fieldLisseStalkMap_zero]
    ext x
    have hx : lisseStalkMap ℓ (endField k) (endGenericClosure k) a x ∈
        LinearMap.ker (lisseStalkMap ℓ (endField k) (endGenericClosure k) m.hom) :=
      hrange ▸ LinearMap.mem_range_self _ x
    exact LinearMap.mem_ker.1 hx
  let a' : (⟨Y', hY'⟩ : LocalFourierSlopeLisse k ℓ) ⟶ Y := ObjectProperty.homMk a
  have h0 : a' ≫ m = 0 ≫ m := by
    rw [zero_comp]
    exact ObjectProperty.hom_ext _ h0'
  have ha0 : a = 0 := congrArg (·.hom) ((cancel_mono m).1 h0)
  rw [← LinearMap.ker_eq_bot, ← hrange, ha0, fieldLisseStalkMap_zero, LinearMap.range_zero]

/-- An object of `LocalFourierSlopeLisse` is simple there exactly when it is a simple lisse
sheaf. -/
theorem simple_slopeLisse_iff (W : LocalFourierSlopeLisse k ℓ) : Simple W ↔ Simple W.obj := by
  constructor
  · intro hW
    refine ⟨fun {Y} f hf => ?_⟩
    have hinj := (mono_iff_injective_lisseStalkMap ℓ (Ω := endGenericClosure k) f).1 hf
    have hY := endLisseSlopesLessThanOne_of_injective f hinj W.property
    let f' : (⟨Y, hY⟩ : LocalFourierSlopeLisse k ℓ) ⟶ W := ObjectProperty.homMk f
    have : Mono f' := (ObjectProperty.ι _).mono_of_mono_map hf
    have h := Simple.mono_isIso_iff_nonzero f'
    rw [← ObjectProperty.isIso_hom_iff] at h
    refine h.trans ⟨fun hne h0 => hne (ObjectProperty.hom_ext _ h0), fun hne h0 => hne ?_⟩
    exact congrArg (·.hom) h0
  · intro hW
    refine ⟨fun {Y} f hf => ?_⟩
    have : Mono f.hom := mono_hom_of_mono_slopeLisse f
    have h := Simple.mono_isIso_iff_nonzero f.hom
    rw [← ObjectProperty.isIso_hom_iff]
    refine h.trans ⟨fun hne h0 => hne (congrArg (·.hom) h0), fun hne h0 => hne ?_⟩
    exact ObjectProperty.hom_ext _ h0

end SlopeLisse

/-- **Reduction of the local Fourier equivalence.** The functor `F^(0,∞')` corestricted to the
inputs with slopes `< 1` is an equivalence whose quasi-inverse is `W ↦ a^* G(W)(1)` for the
lift `G` of the exchanged composition. -/
theorem localFourierEquivalenceReduction : LocalFourierEquivalenceReductionStatement.{u} := by
  intro hL hE hS hT k _ _ ℓ _ _ ψ hψ S
  obtain ⟨F₁, G₁, hF₁, hG₁, ⟨η⟩⟩ := hL k ℓ ψ hψ S
  obtain ⟨F₂, G₂, hF₂, hG₂, ⟨ε⟩⟩ := hE k ℓ ψ hψ S
  -- the values of `F₁` have slopes `< 1`
  have hSL : ∀ V, endLisseSlopesLessThanOne k ℓ (F₁.obj V) := by
    intro V
    obtain ⟨W, θ, hθ, hW⟩ := hS k ℓ ψ hψ S V
    obtain ⟨θ₁, hθ₁, -⟩ := hF₁
    exact (endLisseSlopesLessThanOne_iff _).2 fun μ hμ =>
      (endSlopeDim_of_equiv ((hθ₁ V).equiv hθ) μ).trans ((endLisseSlopesLessThanOne_iff W).1 hW μ hμ)
  let Ψ : LocalFourierEndLisse k ℓ .zero ⥤ LocalFourierSlopeLisse k ℓ :=
    (endLisseSlopesLessThanOne k ℓ).lift F₁ hSL
  -- the two lifts of the exchanged transform agree on the values of `F₁`
  obtain ⟨α⟩ := (hG₂.comp Ψ).nonempty_iso_of_eq (hG₁.comp F₁) rfl
  let Φ := G₂ ⋙ localFourierReflectionTateFunctor ℓ .zero
  let unit : Ψ ⋙ Φ ≅ 𝟭 _ :=
    (Functor.associator Ψ G₂ _).symm ≪≫ Functor.isoWhiskerRight α _ ≪≫ Functor.associator F₁ G₁ _ ≪≫ η
  -- full faithfulness of `Φ`
  obtain ⟨hRT₀full, hRT₀faith, -⟩ := hT k ℓ .zero
  obtain ⟨-, hRTinfFaith, -⟩ := hT k ℓ .dualInfinity
  have : F₁.Faithful := Functor.Faithful.of_comp_iso η
  obtain ⟨β⟩ := hF₂.nonempty_iso hF₁
  have : F₂.Faithful := Functor.Faithful.of_iso β.symm
  have : G₂.Faithful := Functor.Faithful.of_comp_iso ε
  have : G₂.Full := Functor.Full.of_comp_faithful_iso ε
  have : Φ.EssSurj := ⟨fun X => ⟨Ψ.obj X, ⟨unit.app X⟩⟩⟩
  have : Φ.IsEquivalence := { }
  let e : LocalFourierEndLisse k ℓ .zero ≌ LocalFourierSlopeLisse k ℓ := Φ.asEquivalence.symm
  let γ : Ψ ≅ e.functor :=
    (Functor.rightUnitor Ψ).symm ≪≫ Functor.isoWhiskerLeft Ψ Φ.asEquivalence.unitIso ≪≫
      (Functor.associator Ψ Φ Φ.inv).symm ≪≫ Functor.isoWhiskerRight unit Φ.inv ≪≫
        Functor.leftUnitor Φ.inv
  refine ⟨e, G₂, ?_, hG₂, ⟨Iso.refl _⟩, fun V => ?_⟩
  · have hΨ : IsLocalFourierLisseLift ℓ ψ .zeroInfinity S (𝟭 _)
        (Ψ ⋙ ObjectProperty.ι (endLisseSlopesLessThanOne k ℓ)) := hF₁
    exact hΨ.ofIso (Functor.isoWhiskerRight γ _)
  · have hf := (fieldGaloisToAut_isHomeomorph (endField k) (endGenericClosure k)).surjective
    exact (simple_iff_isIrreducible_fieldMonodromy ℓ hf V).symm.trans
      ((simple_iff_simple_functor_obj e V).trans
        ((simple_slopeLisse_iff _).trans (simple_iff_isIrreducible_fieldMonodromy ℓ hf _)))

end Langlands.Henniart.Laumon
