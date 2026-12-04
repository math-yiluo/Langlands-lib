import Langlands.Correspondence.Laumon.LocalFourierInverse
import Langlands.Correspondence.Laumon.FieldLisseMorphisms

/-!
# Properties of lisse lifts of the local Fourier transforms

Properties of the lisse lifts `IsLocalFourierLisseLift` of the module `LocalFourierInverse`. Two
representations identified with the same local Fourier stalk, compatibly with the arithmetic
action, are equivalent. Lifts restrict along functors to the inputs and pass to naturally
isomorphic functors. Since the field monodromy is full and faithful
(`ladicFieldMonodromyStatement`), two lifts of the same phase on the same inputs are naturally
isomorphic.
-/

noncomputable section

universe u v w v' w'

open AlgebraicGeometry CategoryTheory

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Identification

variable {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G]
  {M : ModuleCat.{u + 1} (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ))} {act : G → (M ⟶ M)}

/-- Two representations identified with the same stalk, compatibly with the same action maps,
are equivalent. -/
def IsLocalFourierStalkIdentification.equiv
    {W₁ W₂ : FiniteRepresentation.{0, u, u + 1} (PadicAlgCl ℓ) G}
    {θ₁ : W₁ ≃ₗ[PadicAlgCl ℓ] (localFourierStalkScalars ℓ).obj M}
    {θ₂ : W₂ ≃ₗ[PadicAlgCl ℓ] (localFourierStalkScalars ℓ).obj M}
    (h₁ : IsLocalFourierStalkIdentification ℓ act W₁ θ₁)
    (h₂ : IsLocalFourierStalkIdentification ℓ act W₂ θ₂) :
    FiniteRepresentation.Equiv W₁ W₂ :=
  Representation.Equiv.mk (θ₁.trans θ₂.symm) fun σ => LinearMap.ext fun v => by
    apply θ₂.injective
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rw [h₁ σ v, h₂ σ, LinearEquiv.apply_symm_apply]

theorem IsLocalFourierStalkIdentification.apply_equiv
    {W₁ W₂ : FiniteRepresentation.{0, u, u + 1} (PadicAlgCl ℓ) G}
    {θ₁ : W₁ ≃ₗ[PadicAlgCl ℓ] (localFourierStalkScalars ℓ).obj M}
    {θ₂ : W₂ ≃ₗ[PadicAlgCl ℓ] (localFourierStalkScalars ℓ).obj M}
    (h₁ : IsLocalFourierStalkIdentification ℓ act W₁ θ₁)
    (h₂ : IsLocalFourierStalkIdentification ℓ act W₂ θ₂) (v : W₁) :
    θ₂ (h₁.equiv h₂ v) = θ₁ v :=
  LinearEquiv.apply_symm_apply θ₂ (θ₁ v)

/-- An identification precomposed with an equivalence of representations is an
identification. -/
theorem IsLocalFourierStalkIdentification.trans_equiv
    {W W' : FiniteRepresentation.{0, u, u + 1} (PadicAlgCl ℓ) G}
    {θ : W ≃ₗ[PadicAlgCl ℓ] (localFourierStalkScalars ℓ).obj M}
    (h : IsLocalFourierStalkIdentification ℓ act W θ) (e : FiniteRepresentation.Equiv W' W) :
    IsLocalFourierStalkIdentification ℓ act W' (e.toLinearEquiv.trans θ) := fun σ v => by
  have he : e.toLinearEquiv (W'.representation σ v) = W.representation σ (e.toLinearEquiv v) :=
    LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' σ) v
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, he]
  exact h σ _

end Identification

section Lift

variable {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime] [Fintype k] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ)) (φ : LocalFourierPhase) (S : LocalFourierSystem k)
  {e₁ e₂ : FourierEnd} {C : Type v} [Category.{w} C]

variable {ℓ ψ φ S}

/-- A lift restricts along any functor to its inputs. -/
theorem IsLocalFourierLisseLift.comp {I : C ⥤ LocalFourierEndLisse k ℓ e₁}
    {F : C ⥤ LocalFourierEndLisse k ℓ e₂} (h : IsLocalFourierLisseLift ℓ ψ φ S I F)
    {D : Type v'} [Category.{w'} D] (J : D ⥤ C) :
    IsLocalFourierLisseLift ℓ ψ φ S (J ⋙ I) (J ⋙ F) := by
  obtain ⟨θ, hθ, hn⟩ := h
  exact ⟨fun X => θ (J.obj X), fun X => hθ (J.obj X), fun X Y g x => hn _ _ (J.map g) x⟩

/-- A functor naturally isomorphic to a lift is a lift. -/
theorem IsLocalFourierLisseLift.ofIso {I : C ⥤ LocalFourierEndLisse k ℓ e₁}
    {F F' : C ⥤ LocalFourierEndLisse k ℓ e₂} (h : IsLocalFourierLisseLift ℓ ψ φ S I F)
    (α : F ≅ F') : IsLocalFourierLisseLift ℓ ψ φ S I F' := by
  obtain ⟨θ, hθ, hn⟩ := h
  refine ⟨fun X => (fieldMonodromyEquivOfIso ℓ (α.app X).symm).toLinearEquiv.trans (θ X),
    fun X => (hθ X).trans_equiv _, fun X Y g x => ?_⟩
  have h1 : lisseStalkMap ℓ (endField k) (endGenericClosure k) (α.inv.app Y)
      (lisseStalkMap ℓ (endField k) (endGenericClosure k) (F'.map g) x) =
      lisseStalkMap ℓ (endField k) (endGenericClosure k) (F.map g)
        (lisseStalkMap ℓ (endField k) (endGenericClosure k) (α.inv.app X) x) := by
    have := LinearMap.congr_fun
      (congrArg (lisseStalkMap ℓ (endField k) (endGenericClosure k)) (α.inv.naturality g)) x
    simpa only [fieldLisseStalkMap_comp, LinearMap.comp_apply] using this
  exact (congrArg (θ Y) h1).trans (hn X Y g _)

/-- The isomorphism of object values of two lifts at an input, from their stalk
identifications. -/
def IsLocalFourierLisseLift.objIso {X₁ X₂ : LocalFourierEndLisse k ℓ e₂}
    {V : LocalFourierEndLisse k ℓ e₁}
    {θ₁ : fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) X₁ ≃ₗ[PadicAlgCl ℓ]
      (localFourierStalkScalars ℓ).obj (localFourierStalk ℓ ψ φ (localFourierInput ℓ V))}
    {θ₂ : fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) X₂ ≃ₗ[PadicAlgCl ℓ]
      (localFourierStalkScalars ℓ).obj (localFourierStalk ℓ ψ φ (localFourierInput ℓ V))}
    (h₁ : IsLocalFourierStalkIdentification ℓ
      (localFourierStalkAction ℓ ψ φ S (localFourierInput ℓ V))
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) X₁) θ₁)
    (h₂ : IsLocalFourierStalkIdentification ℓ
      (localFourierStalkAction ℓ ψ φ S (localFourierInput ℓ V))
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) X₂) θ₂) : X₁ ≅ X₂ :=
  fieldLisseIsoOfEquiv ℓ (h₁.equiv h₂)

theorem IsLocalFourierLisseLift.objIso_apply {X₁ X₂ : LocalFourierEndLisse k ℓ e₂}
    {V : LocalFourierEndLisse k ℓ e₁}
    {θ₁ : fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) X₁ ≃ₗ[PadicAlgCl ℓ]
      (localFourierStalkScalars ℓ).obj (localFourierStalk ℓ ψ φ (localFourierInput ℓ V))}
    {θ₂ : fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) X₂ ≃ₗ[PadicAlgCl ℓ]
      (localFourierStalkScalars ℓ).obj (localFourierStalk ℓ ψ φ (localFourierInput ℓ V))}
    (h₁ : IsLocalFourierStalkIdentification ℓ
      (localFourierStalkAction ℓ ψ φ S (localFourierInput ℓ V))
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) X₁) θ₁)
    (h₂ : IsLocalFourierStalkIdentification ℓ
      (localFourierStalkAction ℓ ψ φ S (localFourierInput ℓ V))
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) X₂) θ₂) (x) :
    θ₂ (lisseStalkMap ℓ (endField k) (endGenericClosure k)
      (IsLocalFourierLisseLift.objIso h₁ h₂).hom x) = θ₁ x := by
  have h := lisseStalkMap_fieldLisseIsoOfEquiv_hom ℓ (h₁.equiv h₂) x
  exact (congrArg θ₂ h).trans (h₁.apply_equiv h₂ x)

/-- **Uniqueness of lifts.** Two lifts of the same phase on the same inputs are naturally
isomorphic. -/
theorem IsLocalFourierLisseLift.nonempty_iso {I : C ⥤ LocalFourierEndLisse k ℓ e₁}
    {F F' : C ⥤ LocalFourierEndLisse k ℓ e₂} (hF : IsLocalFourierLisseLift ℓ ψ φ S I F)
    (hF' : IsLocalFourierLisseLift ℓ ψ φ S I F') : Nonempty (F ≅ F') := by
  obtain ⟨θ, hθ, hn⟩ := hF
  obtain ⟨θ', hθ', hn'⟩ := hF'
  refine ⟨NatIso.ofComponents (fun X => IsLocalFourierLisseLift.objIso (hθ X) (hθ' X))
    fun {X Y} g => fieldLisseHom_ext ℓ (Ω := endGenericClosure k) ?_⟩
  rw [fieldLisseStalkMap_comp, fieldLisseStalkMap_comp]
  refine LinearMap.ext fun x => (θ' Y).injective ?_
  have h1 := IsLocalFourierLisseLift.objIso_apply (hθ Y) (hθ' Y)
    (lisseStalkMap ℓ (endField k) (endGenericClosure k) (F.map g) x)
  have h2 := IsLocalFourierLisseLift.objIso_apply (hθ X) (hθ' X) x
  have h3 := hn X Y g x
  have h4 := hn' X Y g (lisseStalkMap ℓ (endField k) (endGenericClosure k)
    (IsLocalFourierLisseLift.objIso (hθ X) (hθ' X)).hom x)
  exact h1.trans (h3.trans ((congrArg _ h2).symm.trans h4.symm))

/-- Two lifts of the same phase on the same inputs, up to an equality of input functors, are
naturally isomorphic. -/
theorem IsLocalFourierLisseLift.nonempty_iso_of_eq {I I' : C ⥤ LocalFourierEndLisse k ℓ e₁}
    {F F' : C ⥤ LocalFourierEndLisse k ℓ e₂} (hF : IsLocalFourierLisseLift ℓ ψ φ S I F)
    (hF' : IsLocalFourierLisseLift ℓ ψ φ S I' F') (hI : I = I') : Nonempty (F ≅ F') := by
  subst hI
  exact hF.nonempty_iso hF'

end Lift

end Langlands.Henniart.Laumon
