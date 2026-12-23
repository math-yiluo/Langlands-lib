import Langlands.Stabilization.Ordinary.Local.FullPlaceInsertion

/-! # Compatible field identifications at two distinguished places -/

open CategoryTheory NumberField Langlands.Tate Langlands.ClassFieldTheory.Local
open Langlands.Global.CompletionPadic
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

universe u

namespace FullPlace

/-- Two base fields are identified over the same rational p-adic field.
The primes of the two completions can be propositionally equal. -/
def OverPadic {p r : ℕ} [Fact p.Prime] [Fact r.Prime]
    (K : PadicField.{u} p) (K' : PadicField.{u} r) (e : K.Carrier ≃+* K'.Carrier) : Prop :=
  p = r ∧ ∀ (x : Padic p) (y : Padic r), HEq x y →
    e (algebraMap (Padic p) K.Carrier x) = algebraMap (Padic r) K'.Carrier y

variable {F E : Type u} [Field F] [Field E] [NumberField F] [NumberField E]
  [Algebra F E] [IsGalois F E] {M : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)}

/-- A compatible square of local fields respecting both the Galois and the
multiplicative coordinates used for the two insertions. -/
def Matches (P Q : FullPlace M) : Prop :=
  letI : P.w.1.asIdeal.LiesOver P.v.asIdeal := P.w.2
  letI : Q.w.1.asIdeal.LiesOver Q.v.asIdeal := Q.w.2
  ∃ (e : (padicField P.v).Carrier ≃+* (padicField Q.v).Carrier)
    (f : P.w.1.adicCompletion E ≃+* Q.w.1.adicCompletion E)
    (h : CompatibleFieldEquivalences e f),
    OverPadic (padicField P.v) (padicField Q.v) e ∧
    (∀ s, Q.dec (galoisConjugacy e f h s) = P.dec s) ∧
    ∀ x : M, Q.q.hom.hom x = unitsConjugacy f (P.q.hom.hom x)

end FullPlace

/-- The class in common coordinates normalized at one place is normalized at
every place identified with it by a compatible square. -/
def FullPlaceConjugacyStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] (M : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E))
    (P Q : FullPlace M), P.Matches Q →
    ∀ (I : ∀ (p : ℕ) [Fact p.Prime], InvariantFamily.{u,u} p),
      (∀ (p : ℕ) [Fact p.Prime], (I p).RelativeClassFormation) →
      ∀ a : groupCohomology M 2, P.Normalized I a ↔ Q.Normalized I a

end Langlands.Stabilization.Ordinary.Local
