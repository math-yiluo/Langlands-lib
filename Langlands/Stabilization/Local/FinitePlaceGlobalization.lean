import Langlands.Stabilization.Local.LeviGlobalization
import Langlands.Stabilization.Local.FieldTower
import Langlands.Global.Arithmetic.HenniartGlobalizationStatement
import Langlands.Weil.Local.IntermediateWeil

noncomputable section

namespace Langlands.Stabilization.Local.FinitePlaceGlobalization

open Endoscopy Endoscopy.Nonstandard Endoscopy.Weighted Endoscopy.MW TwistedTerms
open Langlands.Global Global.AdelicFunctoriality Global.CompletionPadic
open ClassFieldTheory.Global WeilLocalization WeilAbelianization Weil.Local LeviComparison
open scoped NumberField.LiesOver Langlands.Global.AdelicFunctoriality.FiniteExtension

/-- After changing the number field base, a local Levi pair and its
central cocycle extend at the distinguished finite place. -/
def Statement : Prop :=
  ∀ {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (p : FinitePlace F) (E : FiniteGaloisIntermediateField F Ω)
    (K : PadicField.{0} (residuePrime p)),
    letI := (padicField p).algebra
    ∀ (f : (padicField p).Carrier →ₐ[Padic (residuePrime p)] K.Carrier),
    letI := extensionAlgebra (padicField p) K f
    ∀ (hK : IsGalois (padicField p).Carrier K.Carrier)
      {D : BasedDatum.{0,0,0}} {θ : basedAutomorphisms D.datum D.base}
      (σ : (K.Carrier ≃ₐ[(padicField p).Carrier] K.Carrier) →* D.datum.Aut)
      (hσ : ∀ g, Commute (σ g) θ.val) {I : Set D.I} (hM : LeviAction σ I),
      let r := (finiteGaloisQuotient (padicField p) K f hK).toMonoidHom
      ∀ (y : Cocycle (leviTerms hσ hM) r) (a₀ : centralCocycles D (CentralImage.action D σ r)),
      Over hσ hM y a₀ →
      ∃ (B : Type) (_ : Field B) (_ : NumberField B) (_ : Algebra F B) (_ : Algebra B Ω)
        (_ : IsScalarTower F B Ω) (_ : IsAlgClosure B Ω)
        (t : FinitePlacesAbove B p) (N : FiniteGaloisIntermediateField B Ω),
        (∀ a : Ω, a ∈ E.toIntermediateField → a ∈ N.toIntermediateField) ∧
        Nonempty (Unique (FinitePlacesAbove N t.val)) ∧
        ∃ ht : residuePrime t.val = residuePrime p,
          letI := (padicFieldAt t.val ht).algebra
          ∃ (b : (padicField p).Carrier ≃ₐ[Padic (residuePrime p)] (padicFieldAt t.val ht).Carrier)
            (u : localWeilGroup (padicField t.val) ≃ₜ* localWeilGroup (padicField p))
            (κ : Field.absoluteGaloisGroup (padicField p).Carrier),
            (∀ x, b x = algebraMap (FiniteCompletion F p) (FiniteCompletion B t.val) x) ∧
            (∀ w, u w = galoisConjugationWeil (padicField p) κ
              (extensionWeilMap (padicField p) (padicFieldAt t.val ht) b.toAlgHom
                ((padicFieldAtWeilEquiv t.val ht).symm w))) ∧
            ∀ {c : FundamentalClass.ClassFamily.{0}} {h : FundamentalClass.Restriction c}
              (S : WeilMapSystem c B Ω h) (j : localWeilGroup (padicField t.val) →ₜ* S.WeilGroup),
              S.IsLocalWeilMap t.val j →
              ∃ π : (N ≃ₐ[B] N) →* (K.Carrier ≃ₐ[(padicField p).Carrier] K.Carrier),
                Function.Surjective π ∧ (∀ w, π (projection S N (j w)) = r (u w)) ∧
                let hπ := fun g => hσ (π g)
                let q := projection S N
                ∃ (z : H10 (terms D θ (σ.comp π) hπ) q)
                  (x : Cocycle (terms D θ (σ.comp π) hπ) (q.comp j.toMonoidHom))
                  (a : centralCocycles D (CentralImage.action D (σ.comp π) q)),
                  localize j z = Quotient.mk _ x ∧ x.f = y.f ∘ u ∧ down D I x.b = y.b ∧
                  CentralImage.Image hπ z (centralClass D _ a) ∧
                  (∀ w, a.val (j w) = a₀.val (u w)) ∧
                  ∃ (φ : ℂˣ →ₜ* First D θ) (s : ℂ),
                    (∀ g d, (terms D θ σ hσ).first g (φ d) = φ d) ∧
                    (∀ d, (terms D θ σ hσ).d (φ d) = 1) ∧
                    character z = (φ.comp (HeckeCharacter.normPower N s)).comp (toClasses S N)

end Langlands.Stabilization.Local.FinitePlaceGlobalization
