import Langlands.ClassFieldTheory.Global.IdeleCoefficientSequence
import Langlands.Global.AdelicFunctoriality.UniquePlaceCompletion
import Langlands.Cohomology.Tate.FreeTensorCupStatement

/-! # The local coordinate at a place with full decomposition group -/

open CategoryTheory NumberField IsDedekindDomain Langlands.Tate
open Langlands.ClassFieldTheory.Global Langlands.ClassFieldTheory.Local
open Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

open FundamentalClass

universe u

/-- A finite place with just one place above it and a choice of common
coordinates for the local multiplicative group. -/
structure FullPlace {F E : Type u} [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] (M : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)) where
  v : HeightOneSpectrum (𝓞 F)
  w : FinitePlacesAbove E v
  unique : ∀ w' : FinitePlacesAbove E v, w' = w
  q : letI : w.1.asIdeal.LiesOver v.asIdeal := w.2
      Rep.res (decompositionHom v w.1) M ≅
        unitsRepresentation (padicField v).Carrier (w.1.adicCompletion E)

namespace FullPlace

variable {F E : Type u} [Field F] [Field E] [NumberField F] [NumberField E]
  [Algebra F E] [IsGalois F E] {M : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)}
  (P : FullPlace M)

local instance : P.w.1.asIdeal.LiesOver P.v.asIdeal := P.w.2

/-- The decomposition map in the direction from the local to the global group. -/
abbrev dec := decompositionHom P.v P.w.1

private def descend {H G : Type u} [Group H] [Group G] (d : H →* G)
    (hd : Function.Surjective d) {A B : Rep.{u} IntegralScalar.{u} G}
    (f : Rep.res d A ⟶ Rep.res d B) : A ⟶ B :=
  Rep.ofHom
    { toLinearMap := f.hom.toLinearMap
      isIntertwining' g := by
        obtain ⟨s, rfl⟩ := hd g
        exact f.hom.isIntertwining' s }

/-- Insert the multiplicative group in the idèles at the unique place. -/
def inclusion : M ⟶ relativeIdeleRepresentation F E :=
  descend P.dec (uniquePlaceCompletionAutEquiv P.w P.unique).symm.surjective
    (P.q.hom ≫ ideleLocalEmbedding P.v P.w.1)

/-- Read the coordinate at the unique place in the common module. -/
def projection : relativeIdeleRepresentation F E ⟶ M :=
  descend P.dec (uniquePlaceCompletionAutEquiv P.w P.unique).symm.surjective
    (ideleLocalProjection P.v P.w.1 ≫ P.q.inv)

/-- The class has the prescribed local invariant in these coordinates. -/
def Normalized (I : ∀ (p : ℕ) [Fact p.Prime], InvariantFamily.{u,u} p)
    (a : groupCohomology M 2) : Prop :=
  letI : IsGalois (padicField P.v).Carrier (P.w.1.adicCompletion E) :=
    isGalois_adicCompletion P.v P.w.1
  letI : FiniteDimensional (padicField P.v).Carrier (P.w.1.adicCompletion E) :=
    FiniteExtension.local_finite P.v P.w.1
  IsFundamentalClass (padicField P.v).Carrier (P.w.1.adicCompletion E)
    ((I (residuePrime P.v)).relative (padicField P.v) (P.w.1.adicCompletion E))
    (groupCohomology.map P.dec P.q.hom 2 a)

end FullPlace

/-- The distinguished coordinates are independent and a normalized class at
any one of them maps to the same prescribed global fundamental class. -/
def FullPlaceInsertionStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype (E ≃ₐ[F] E)]
    (M : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)) (P : FullPlace M),
    (P.inclusion ≫ P.projection = 𝟙 M) ∧
    (∀ Q : FullPlace M, Q.w.1 ≠ P.w.1 → P.inclusion ≫ Q.projection = 0) ∧
    ∀ (I : ∀ (p : ℕ) [Fact p.Prime], InvariantFamily.{u,u} p)
      (c : ClassFamily.{u}), LocalCompatibility I c →
      (∀ (p : ℕ) [Fact p.Prime], (I p).RelativeClassFormation) →
      (∃! a : groupCohomology M 2, P.Normalized I a) ∧
      ∀ a : groupCohomology M 2, P.Normalized I a → IsTateClass M a ∧
        (groupCohomology.functor _ _ 2).map
          (P.inclusion ≫ ideleQuotientCoefficients F E) a = c F E

end Langlands.Stabilization.Ordinary.Local
