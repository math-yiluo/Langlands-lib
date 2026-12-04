import Langlands.Correspondence.Laumon.LocalFourierLisseLift
import Langlands.Correspondence.Laumon.LocalFourierLisseLiftProperties

/-!
# Lisse lifts along isomorphisms of inputs

A lisse lift `F` of a local Fourier phase on the inputs `I` (`IsLocalFourierLisseLift`) is also a
lift on every functor `I'` naturally isomorphic to `I`: the stalk maps of the compatible system
along the components of the isomorphism are isomorphisms of Fourier stalks
(`localFourierStalkMap_id`, `localFourierStalkMap_comp`), they intertwine the arithmetic Galois
actions (`localFourierStalkAction_comp_stalkMap`), and they are natural in the input by the
naturality of the isomorphism. Composing the identifications of the lift with them gives
identifications for the inputs `I'`.

## Main results

* `localFourierStalkIso`: the isomorphism of local Fourier stalks induced by an isomorphism of
  lisse inputs.
* `IsLocalFourierLisseLift.ofInputIso`: a lift on the inputs `I` is a lift on every functor
  naturally isomorphic to `I`.
-/

noncomputable section

universe u v w

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

namespace Langlands.Henniart.Laumon

/-- Applying the images of two composable module maps under a functor of module categories is
applying the image of their composite. -/
theorem map_hom_map_hom_apply {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    (Φ : ModuleCat.{v} R₁ ⥤ ModuleCat.{w} R₂) {M N P : ModuleCat.{v} R₁} (a : M ⟶ N) (b : N ⟶ P)
    (y : Φ.obj M) :
    (Φ.map b).hom ((Φ.map a).hom y) = (Φ.map (a ≫ b)).hom y := by
  rw [Φ.map_comp]
  rfl

section InputTransport

variable {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime] [Fintype k] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ)) (φ : LocalFourierPhase) (S : LocalFourierSystem k)

/-- The isomorphism of local Fourier stalks induced by an isomorphism `a` of lisse inputs on a
punctured end: the stalk maps of the system `S` along `a` and along its inverse. -/
def localFourierStalkIso {e : FourierEnd} {V V' : LocalFourierEndLisse k ℓ e} (a : V ≅ V') :
    localFourierStalk ℓ ψ φ (localFourierInput ℓ V) ≅
      localFourierStalk ℓ ψ φ (localFourierInput ℓ V') where
  hom := localFourierStalkMap ℓ ψ φ S (localFourierLisseInputMap ℓ a.hom)
  inv := localFourierStalkMap ℓ ψ φ S (localFourierLisseInputMap ℓ a.inv)
  hom_inv_id := by
    rw [← localFourierStalkMap_comp, ← localFourierLisseInputMap_comp, a.hom_inv_id,
      localFourierLisseInputMap_id, localFourierStalkMap_id]
  inv_hom_id := by
    rw [← localFourierStalkMap_comp, ← localFourierLisseInputMap_comp, a.inv_hom_id,
      localFourierLisseInputMap_id, localFourierStalkMap_id]

theorem localFourierStalkIso_hom {e : FourierEnd} {V V' : LocalFourierEndLisse k ℓ e}
    (a : V ≅ V') :
    (localFourierStalkIso ℓ ψ φ S a).hom =
      localFourierStalkMap ℓ ψ φ S (localFourierLisseInputMap ℓ a.hom) :=
  rfl

variable {ℓ ψ φ S} {e₁ e₂ : FourierEnd} {C : Type v} [Category.{w} C]

/-- **Lifts along isomorphisms of inputs.** If `F` lifts the phase `φ` on the inputs `I` and
`α : I ≅ I'`, then `F` lifts `φ` on the inputs `I'`: the identification at `X` is that for `I`
followed by the stalk isomorphism induced by `α.app X`. -/
theorem IsLocalFourierLisseLift.ofInputIso {I I' : C ⥤ LocalFourierEndLisse k ℓ e₁}
    {F : C ⥤ LocalFourierEndLisse k ℓ e₂} (h : IsLocalFourierLisseLift ℓ ψ φ S I F)
    (α : I ≅ I') : IsLocalFourierLisseLift ℓ ψ φ S I' F := by
  obtain ⟨θ, hθ, hn⟩ := h
  let s : ∀ X, localFourierStalk ℓ ψ φ (localFourierInput ℓ (I.obj X)) ≅
      localFourierStalk ℓ ψ φ (localFourierInput ℓ (I'.obj X)) := fun X =>
    localFourierStalkIso ℓ ψ φ S (α.app X)
  refine ⟨fun X => (θ X).trans ((localFourierStalkScalars ℓ).mapIso (s X)).toLinearEquiv,
    fun X σ v => ?_, fun X Y g x => ?_⟩
  · have h1 := hθ X σ v
    have h2 := congrArg (fun f => ((localFourierStalkScalars ℓ).map f).hom (θ X v))
      (localFourierStalkAction_comp_stalkMap ℓ ψ φ S
        (localFourierLisseInputMap ℓ (α.hom.app X)) σ)
    simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h2
    simp only [LinearEquiv.trans_apply, Iso.toLinearEquiv_apply, Functor.mapIso_hom, s,
      localFourierStalkIso_hom, Iso.app_hom]
    rw [h1]
    exact h2
  · have h2 : localFourierStalkMap ℓ ψ φ S (localFourierLisseInputMap ℓ (I.map g)) ≫ (s Y).hom =
        (s X).hom ≫ localFourierStalkMap ℓ ψ φ S (localFourierLisseInputMap ℓ (I'.map g)) := by
      simp only [s, localFourierStalkIso_hom, Iso.app_hom]
      rw [← localFourierStalkMap_comp, ← localFourierLisseInputMap_comp, α.hom.naturality,
        localFourierLisseInputMap_comp, localFourierStalkMap_comp]
    calc ((localFourierStalkScalars ℓ).map (s Y).hom).hom
          (θ Y (lisseStalkMap ℓ (endField k) (endGenericClosure k) (F.map g) x))
        = ((localFourierStalkScalars ℓ).map (s Y).hom).hom
          (((localFourierStalkScalars ℓ).map
            (localFourierStalkMap ℓ ψ φ S (localFourierLisseInputMap ℓ (I.map g)))).hom
              (θ X x)) :=
          congrArg (fun z => ((localFourierStalkScalars ℓ).map (s Y).hom).hom z) (hn X Y g x)
      _ = ((localFourierStalkScalars ℓ).map
            (localFourierStalkMap ℓ ψ φ S (localFourierLisseInputMap ℓ (I.map g)) ≫
              (s Y).hom)).hom (θ X x) :=
        (map_hom_map_hom_apply (localFourierStalkScalars ℓ)
          (localFourierStalkMap ℓ ψ φ S (localFourierLisseInputMap ℓ (I.map g))) (s Y).hom
          (θ X x)).symm
      _ = ((localFourierStalkScalars ℓ).map
            ((s X).hom ≫
              localFourierStalkMap ℓ ψ φ S (localFourierLisseInputMap ℓ (I'.map g)))).hom
              (θ X x) :=
        congrArg (fun f => ((localFourierStalkScalars ℓ).map f).hom (θ X x)) h2
      _ = ((localFourierStalkScalars ℓ).map
            (localFourierStalkMap ℓ ψ φ S (localFourierLisseInputMap ℓ (I'.map g)))).hom
              (((localFourierStalkScalars ℓ).map (s X).hom).hom (θ X x)) :=
        map_hom_map_hom_apply (localFourierStalkScalars ℓ) (s X).hom
          (localFourierStalkMap ℓ ψ φ S (localFourierLisseInputMap ℓ (I'.map g))) (θ X x)

end InputTransport

end Langlands.Henniart.Laumon
