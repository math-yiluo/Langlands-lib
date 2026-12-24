import Langlands.Stabilization.Ordinary.Local.FullPlaceVanishing
import Langlands.Stabilization.Ordinary.Local.RegularNormTensor

/-! # The topology defined by local torus characters -/

open CategoryTheory Langlands.Tate Langlands.Global Langlands.ClassFieldTheory.Local
open scoped MonoidalCategory NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

open TorusNorm

universe u v

namespace FullPlace

variable {F E : Type u} [Field F] [Field E] [NumberField F] [NumberField E]
  [Algebra F E] [IsGalois F E] {M D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)}
  {T : Type v} [AddCommGroup T] (P : FullPlace M) (t : (M ⊗ D).ρ.invariants ≃+ T)

local instance : P.w.1.asIdeal.LiesOver P.v.asIdeal := P.w.2

/-- The topology induced by all integral linear forms on the lattice. -/
def characterTopology : TopologicalSpace T :=
  TopologicalSpace.induced (AddMonoidHom.pi (tensorCharacter P.q t)) inferInstance

end FullPlace

/-- Matched places give the same group topology, in which all the characters
and the pure tensor norms are continuous. -/
def FullPlaceTopologyStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype (E ≃ₐ[F] E)]
    (M D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)) (P : FullPlace M)
    (T : Type v) [AddCommGroup T] (t : (M ⊗ D).ρ.invariants ≃+ T),
    letI : P.w.1.asIdeal.LiesOver P.v.asIdeal := P.w.2
    letI := P.characterTopology t
    IsTopologicalAddGroup T ∧ (∀ φ, Continuous (tensorCharacter P.q t φ)) ∧
      (∀ d, Continuous (P.localNorm t d)) ∧
      (∀ Q : FullPlace M, P.Matches Q → P.characterTopology t = Q.characterTopology t)

end Langlands.Stabilization.Ordinary.Local
