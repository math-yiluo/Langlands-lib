import Langlands.ClassFieldTheory.Global.LocalRelativeWeilMap
import Langlands.Global.CompletionWeilTransport
import Langlands.VirtualRepresentation.ExactRestriction

/-! # Completion squares on continuous exact Weil classes -/

set_option autoImplicit false

universe u uF uE uW

namespace Langlands.Global

open NumberField Weil.Local CompletionPadic
open ClassFieldTheory.Global.RelativeWeilGroup
open VirtualRepresentation VirtualRepresentation.ExactGrothendieckGroup

/-- A commuting square of field embeddings and completion identifications induces
an equality between the two restrictions of a continuous exact Weil class. -/
def CompletionWeilExactSquareStatement : Prop :=
  ∀ {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (v : FinitePlace F) (w : FinitePlace E) [w.asIdeal.LiesOver v.asIdeal]
    {p : ℕ} [Fact p.Prime] (K : PadicField.{uF} p) (M : PadicField.{uE} p)
    (hp : residuePrime v = p) (hq : residuePrime w = p)
    (α : letI := (padicFieldAt v hp).algebra
      K.Carrier ≃ₐ[Padic p] (padicFieldAt v hp).Carrier)
    (β : letI := (padicFieldAt w hq).algebra
      M.Carrier ≃ₐ[Padic p] (padicFieldAt w hq).Carrier)
    (f : K.Carrier →ₐ[Padic p] M.Carrier)
    (_ : ∀ a : K.Carrier, AdelicFunctoriality.FiniteExtension.completionMap v w (α a) = β (f a))
    (x : ExactGrothendieckGroup
      (fun A : FiniteRepresentation.{0, u, uW} ℂ (localWeilGroup (padicField v)) =>
        A.IsContinuous)),
    continuousRestrict (extensionWeilMap K M f)
        (continuousRestrict (completionWeilTransport v hp K α) x) =
      continuousRestrict (completionWeilTransport w hq M β)
        (continuousRestrict ((completionWeilMap v w).comp
          (padicFieldAtWeilEquiv w (residuePrime_eq v w)).symm) x)

end Langlands.Global
