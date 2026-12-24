import Langlands.Stabilization.Local.PadicGlobalization
import Langlands.Stabilization.Local.LeviComparison

noncomputable section

namespace Langlands.Stabilization.Local.LeviGlobalization

open Endoscopy Endoscopy.Nonstandard Endoscopy.Weighted Endoscopy.MW TwistedTerms
open Langlands.Global Global.AdelicFunctoriality Global.CompletionPadic
open ClassFieldTheory.Global WeilLocalization WeilAbelianization Weil.Local LeviComparison

/-- Globalization of a pair for the Levi complex with its prescribed central
cocycle, at a finite place with the required field realization. -/
def Statement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (p : FinitePlace F)
    (K : PadicField.{0} (residuePrime p)),
    letI := (padicField p).algebra
    ∀ (f : (padicField p).Carrier →ₐ[Padic (residuePrime p)] K.Carrier),
    letI := extensionAlgebra (padicField p) K f
    ∀ (hK : IsGalois (padicField p).Carrier K.Carrier)
      {D : BasedDatum.{0,0,0}} {θ : basedAutomorphisms D.datum D.base}
      (σ : (K.Carrier ≃ₐ[(padicField p).Carrier] K.Carrier) →* D.datum.Aut)
      (hσ : ∀ g, Commute (σ g) θ.val)
      {I : Set D.I} (hM : LeviAction σ I),
      let r := (finiteGaloisQuotient (padicField p) K f hK).toMonoidHom
      ∀ (y : Cocycle (leviTerms hσ hM) r) (a₀ : centralCocycles D (CentralImage.action D σ r)),
      Over hσ hM y a₀ →
      ∃ (E₀ : IntermediateField K.Carrier (AlgebraicClosure K.Carrier))
        (φ : ℂˣ →ₜ* First D θ),
        FiniteDimensional K.Carrier E₀ ∧ IsAbelianGalois K.Carrier E₀ ∧
        IsGalois (padicField p).Carrier (E₀.restrictScalars (padicField p).Carrier) ∧
        (∀ g b, (terms D θ σ hσ).first g (φ b) = φ b) ∧
        (∀ b, (terms D θ σ hσ).d (φ b) = 1) ∧
        ∀ {c : FundamentalClass.ClassFamily.{0}} {Ω : Type} [Field Ω] [Algebra F Ω]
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
              let hπ := fun g => hσ (π g)
              let q := projection S E
              ∃ (z : H10 (terms D θ (σ.comp π) hπ) q) (s : ℂ)
                (x : Cocycle (terms D θ (σ.comp π) hπ) (q.comp j.toMonoidHom))
                (a : centralCocycles D (CentralImage.action D (σ.comp π) q)),
                character z = (φ.comp (HeckeCharacter.normPower E s)).comp (toClasses S E) ∧
                localize j z = Quotient.mk _ x ∧ x.f = y.f ∧ down D I x.b = y.b ∧
                CentralImage.Image hπ z (centralClass D _ a) ∧ ∀ w, a.val (j w) = a₀.val w

end Langlands.Stabilization.Local.LeviGlobalization
