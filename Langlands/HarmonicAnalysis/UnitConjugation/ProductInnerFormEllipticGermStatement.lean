import Langlands.HarmonicAnalysis.UnitConjugation.InnerFormEllipticGermIdentityStatement

/-! # The value at zero from regular orbital integrals on products of inner forms -/

noncomputable section

open MeasureTheory Langlands.CentralSimple Langlands.QuotientIntegration
open scoped NNReal ENNReal

namespace Langlands.HarmonicAnalysis.UnitConjugation

universe u

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

local instance subgroupBorelSpace' {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (J : Subgroup G) : BorelSpace J :=
  Subtype.borelSpace (· ∈ J)

/-- Equality of regular orbital integrals at all regular points of a common elliptic torus near
zero forces the values at zero to agree up to the product of the inner-form signs, for finite
products of central simple algebras over nonarchimedean local fields of characteristic zero. -/
def ProductInnerFormEllipticGermIdentityStatement : Prop :=
  ∀ (ι : Type u) [Fintype ι] (K : ι → Type u) [∀ i, Field (K i)] [∀ i, ValuativeRel (K i)]
    [∀ i, TopologicalSpace (K i)] [∀ i, IsNonarchimedeanLocalField (K i)] [∀ i, CharZero (K i)]
    (A B : ι → Type u) [∀ i, Ring (A i)] [∀ i, Ring (B i)] [∀ i, Algebra (K i) (A i)]
    [∀ i, Algebra (K i) (B i)] [∀ i, FiniteDimensional (K i) (A i)]
    [∀ i, FiniteDimensional (K i) (B i)] [∀ i, Algebra.IsCentral (K i) (A i)]
    [∀ i, Algebra.IsCentral (K i) (B i)] [∀ i, IsSimpleRing (A i)] [∀ i, IsSimpleRing (B i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)]
    [∀ i, IsModuleTopology (K i) (A i)] [∀ i, IsModuleTopology (K i) (B i)]
    [∀ i, LocallyCompactSpace (A i)] [∀ i, LocallyCompactSpace (B i)]
    [∀ i, T2Space (A i)] [∀ i, T2Space (B i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)]
    [∀ i, BorelSpace (A i)] [∀ i, BorelSpace (B i)]
    [∀ i, MeasurableSpace (A i)ˣ] [∀ i, MeasurableSpace (B i)ˣ]
    [∀ i, BorelSpace (A i)ˣ] [∀ i, BorelSpace (B i)ˣ]
    [MeasurableSpace (∀ i, A i)ˣ] [MeasurableSpace (∀ i, B i)ˣ]
    [BorelSpace (∀ i, A i)ˣ] [BorelSpace (∀ i, B i)ˣ],
    letI : ∀ i, IsTopologicalRing (A i) := fun i => IsModuleTopology.isTopologicalRing (K i) (A i)
    letI : ∀ i, IsTopologicalRing (B i) := fun i => IsModuleTopology.isTopologicalRing (K i) (B i)
    ∀ (n m : ι → ℕ) (D : ι → Type u) [∀ i, DivisionRing (D i)] [∀ i, Algebra (K i) (D i)],
      (∀ i, Nonempty (A i ≃ₐ[K i] Matrix (Fin (n i)) (Fin (n i)) (K i))) →
      (∀ i, Nonempty (B i ≃ₐ[K i] Matrix (Fin (m i)) (Fin (m i)) (D i))) →
      (∀ i, reducedDegree (K i) (B i) = n i) →
      ∀ (T : ι → Type u) [∀ i, Field (T i)] [∀ i, Algebra (K i) (T i)]
        [∀ i, FiniteDimensional (K i) (T i)] [∀ i, TopologicalSpace (T i)]
        [∀ i, IsModuleTopology (K i) (T i)] [MeasurableSpace (∀ i, T i)ˣ]
        [BorelSpace (∀ i, T i)ˣ],
        (∀ i, Module.finrank (K i) (T i) = n i) →
        ∀ (iA : ∀ i, T i →ₐ[K i] A i) (iB : ∀ i, T i →ₐ[K i] B i)
          (ψ : ∀ i, UnitaryAdditiveCharacter (K i))
          [∀ i, SigmaFinite (reducedTraceUnitHaar (K i) (A i) (ψ i))]
          [∀ i, SigmaFinite (reducedTraceUnitHaar (K i) (B i) (ψ i))]
          (μT : Measure (∀ i, T i)ˣ) [μT.IsHaarMeasure],
          let jA : (∀ i, T i) →+* ∀ i, A i :=
            RingHom.pi fun i => (iA i).toRingHom.comp (Pi.evalRingHom T i)
          let jB : (∀ i, T i) →+* ∀ i, B i :=
            RingHom.pi fun i => (iB i).toRingHom.comp (Pi.evalRingHom T i)
          ∀ (μA : Measure (∀ i, A i)ˣ) (μB : Measure (∀ i, B i)ˣ),
            μA.map MulEquiv.piUnits = Measure.pi (fun i => reducedTraceUnitHaar (K i) (A i) (ψ i)) →
            μB.map MulEquiv.piUnits = Measure.pi (fun i => reducedTraceUnitHaar (K i) (B i) (ψ i)) →
          ∀ (fA : SchwartzBruhat (∀ i, A i)) (fB : SchwartzBruhat (∀ i, B i)),
            (∀ᶠ a in nhds (0 : ∀ i, T i), (∀ i, Algebra.adjoin (K i) {a i} = ⊤) →
              let CA := conjugationCentralizer (jA a)
              let CB := conjugationCentralizer (jB a)
              ∀ (μCA : Measure CA) [μCA.IsHaarMeasure] [μCA.IsMulRightInvariant]
                (μCB : Measure CB) [μCB.IsHaarMeasure] [μCB.IsMulRightInvariant]
                (νA : Measure (LeftQuotient CA)) (νB : Measure (LeftQuotient CB)),
                IsCompatible CA μA μCA νA → IsCompatible CB μB μCB νB →
                μCA.map Subtype.val = μT.map (Units.map jA.toMonoidHom) →
                μCB.map Subtype.val = μT.map (Units.map jB.toMonoidHom) →
                ∀ (hA : OrbitalIntegralConverges (jA a) νA)
                  (hB : OrbitalIntegralConverges (jB a) νB),
                  orbitalDistribution (jA a) νA hA fA = orbitalDistribution (jB a) νB hB fB) →
            fA 0 = (∏ i, (-1 : ℂ) ^ ((n i : ℤ) - m i)) * fB 0

end Langlands.HarmonicAnalysis.UnitConjugation
