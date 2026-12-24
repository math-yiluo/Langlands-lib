import Langlands.Stabilization.Local.PadicSplitting
import Langlands.Stabilization.Local.NormPowerExtension

noncomputable section

namespace Langlands.Stabilization.Local.PadicGlobalization

open Endoscopy Endoscopy.Nonstandard Endoscopy.Weighted TwistedTerms
open Langlands.Global Global.AdelicFunctoriality Global.CompletionPadic
open ClassFieldTheory.Global WeilLocalization WeilAbelianization Weil.Local

universe u

/-- Globalization of a twisted cocycle at a finite place, once the global
extension realizes the required local extension with full decomposition group. -/
def Statement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (p : FinitePlace F)
    (K : PadicField.{u} (residuePrime p)),
    letI := (padicField p).algebra
    ∀ (f : (padicField p).Carrier →ₐ[Padic (residuePrime p)] K.Carrier),
    letI := extensionAlgebra (padicField p) K f
    ∀ (hK : IsGalois (padicField p).Carrier K.Carrier)
      {D : BasedDatum.{0,0,0}} {θ : basedAutomorphisms D.datum D.base}
      (σ : (K.Carrier ≃ₐ[(padicField p).Carrier] K.Carrier) →* D.datum.Aut)
      (hσ : ∀ g, Commute (σ g) θ.val)
      (x : Cocycle (terms D θ σ hσ) (finiteGaloisQuotient (padicField p) K f hK).toMonoidHom),
      ∃ (E₀ : IntermediateField K.Carrier (AlgebraicClosure K.Carrier))
        (φ : ℂˣ →ₜ* First D θ),
        FiniteDimensional K.Carrier E₀ ∧ IsAbelianGalois K.Carrier E₀ ∧
        IsGalois (padicField p).Carrier (E₀.restrictScalars (padicField p).Carrier) ∧
        (∀ g b, (terms D θ σ hσ).first g (φ b) = φ b) ∧
        (∀ b, (terms D θ σ hσ).d (φ b) = 1) ∧
        ∀ {c : FundamentalClass.ClassFamily.{u}} {Ω : Type u} [Field Ω] [Algebra F Ω]
          [IsAlgClosure F Ω] {h : FundamentalClass.Restriction c}
          (S : WeilMapSystem c F Ω h) (E : FiniteGaloisIntermediateField F Ω)
          (v : FinitePlacesAbove E p), Subsingleton (FinitePlacesAbove E p) →
          letI := (towerPadicField p v.val).algebra
          ∀ (g : K.Carrier →ₐ[Padic (residuePrime p)] (towerPadicField p v.val).Carrier),
            g.comp f = RelativeWeilGroup.completionPadicAlgHom p v.val →
            (letI := extensionAlgebra K (towerPadicField p v.val) g
             Nonempty (E₀ →ₐ[K.Carrier] (towerPadicField p v.val).Carrier)) →
            ∀ j : localWeilGroup (padicField p) →ₜ* S.WeilGroup, S.IsLocalWeilMap p j →
            ∃ π : (E ≃ₐ[F] E) →* (K.Carrier ≃ₐ[(padicField p).Carrier] K.Carrier),
              Function.Surjective π ∧ π.comp ((projection S E).comp j.toMonoidHom) =
                (finiteGaloisQuotient (padicField p) K f hK).toMonoidHom ∧
              ∃ y : Cocycle (terms D θ (σ.comp π) (fun a => hσ (π a)))
                ((projection S E).comp j.toMonoidHom),
                y.f = x.f ∧ y.b = x.b ∧
                ∃ s : ℂ, ∃! z : H10 (terms D θ (σ.comp π) (fun a => hσ (π a))) (projection S E),
                  localize j z = Quotient.mk _ y ∧
                  character z = (φ.comp (HeckeCharacter.normPower E s)).comp (toClasses S E)

end Langlands.Stabilization.Local.PadicGlobalization
