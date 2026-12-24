import Langlands.Stabilization.Local.PadicSplitting
import Langlands.Stabilization.Local.RealizeExtension
import Langlands.Global.CompletionPadic
import Langlands.ClassFieldTheory.Global.LocalRelativeWeilMap

open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic
open Langlands.Weil.Local
open scoped NumberField.LiesOver Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Local.FieldTower

/-- Realize a local tower after changing the global base, keeping the given
global splitting field and the specified embedding of the local base. -/
def Statement : Prop :=
  ∀ {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (p : FinitePlace F) (E : FiniteGaloisIntermediateField F Ω)
    (K : PadicField.{0} (residuePrime p)),
    letI := (padicField p).algebra
    ∀ (f : (padicField p).Carrier →ₐ[Padic (residuePrime p)] K.Carrier)
      (S : Type) [Field S] [Algebra K.Carrier S] [FiniteDimensional K.Carrier S],
      ∃ (B : Type) (_ : Field B) (_ : NumberField B) (_ : Algebra F B) (_ : Algebra B Ω)
        (_ : IsScalarTower F B Ω) (_ : IsAlgClosure B Ω)
        (t : FinitePlacesAbove B p) (N : FiniteGaloisIntermediateField B Ω),
        (∀ a : Ω, a ∈ E.toIntermediateField → a ∈ N.toIntermediateField) ∧
        ∃ v : FinitePlacesAbove N t.val, Subsingleton (FinitePlacesAbove N t.val) ∧
          ∃ ht : residuePrime t.val = residuePrime p,
          let L := padicFieldAt v.val ((residuePrime_eq t.val v.val).trans ht)
          letI := L.algebra
          letI := (padicFieldAt t.val ht).algebra
          ∃ (b : (padicField p).Carrier ≃ₐ[Padic (residuePrime p)] (padicFieldAt t.val ht).Carrier)
            (g : K.Carrier →ₐ[Padic (residuePrime p)] L.Carrier),
            (∀ x, b x = algebraMap (FiniteCompletion F p) (FiniteCompletion B t.val) x) ∧
            (∀ x, g (f x) = algebraMap (FiniteCompletion B t.val) (FiniteCompletion N v.val) (b x)) ∧
            (letI := extensionAlgebra K L g
             Nonempty (S →ₐ[K.Carrier] L.Carrier))

end Langlands.Stabilization.Local.FieldTower
