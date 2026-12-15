import Langlands.Endoscopy.TwistedSpaceStatement
import Langlands.BaseChange.OrbitalIntegral
import Langlands.BaseChange.CyclicAlgebraTopology

/-! # Ordinary conjugation and cyclic base change in coordinates -/

noncomputable section

namespace Langlands.Endoscopy.TwistedSpace

open MeasureTheory QuotientIntegration TraceFormula BaseChange

universe u v

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

/-- The ordinary space, with both actions given by multiplication. -/
def ordinary (G : Type u) [Group G] : TwistedSpace G G := ofAut (MulEquiv.refl G)

theorem ordinary_isTopological (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : (ordinary G).IsTopological :=
  ofAut_isTopological (ContinuousMulEquiv.refl G)

/-- Ordinary orbital integrals at an arbitrary element in the identity chart. -/
def OrdinaryStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G],
    let B := ordinary G
    let h := ordinary_isTopological G
    (∀ x : G, B.chartHomeomorph h 1 x = x) ∧
    B.continuousAd h 1 = ContinuousMulEquiv.refl G ∧
    ∀ a : G, B.centralizer a = Subgroup.centralizer {a} ∧
      ∀ (μ : Measure G) (m : Measure (twistedCentralizer (MonoidHom.id G) a))
        [m.IsMulRightInvariant] (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) a))),
        IsCompatible (twistedCentralizer (MonoidHom.id G) a) μ m ν →
        ∀ f : G → ℂ,
          (Integrable (B.orbitFunction a f) ν ↔
            Integrable (twistedOrbitFunction (MonoidHom.id G) a f) ν) ∧
          B.orbitalIntegral a ν f = TraceFormula.orbitalIntegral a ν f

section Matrices

variable {F : Type u} [Field F] {E : Type v} [CommRing E] [Algebra F E]

/-- The coordinate space `GLₙ(E)σ`, also defined for arbitrary algebra automorphisms. -/
def sigmaSpace (σ : E ≃ₐ[F] E) (n : ℕ) : TwistedSpace (GeneralLinear n E) (GeneralLinear n E) :=
  ofAut (entrywiseAut σ n)

/-- Continuity in both directions follows from the module topology. -/
theorem sigmaSpace_isTopological [TopologicalSpace F] [TopologicalSpace E]
    [IsTopologicalRing E] [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (n : ℕ) :
    (sigmaSpace σ n).IsTopological :=
  ofAut_isTopological
    { toMulEquiv := entrywiseAut σ n
      continuous_toFun := continuous_entrywiseAut σ n
      continuous_invFun := continuous_entrywiseAut σ.symm n }

end Matrices

/-- The cyclic algebra specialization, with the Borel quotient measure of base change. -/
def CyclicGLStatement : Prop :=
  ∀ {F : Type u} [Field F] [TopologicalSpace F] {E : Type v} [CommRing E] [Algebra F E]
    [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E]
    (σ : E ≃ₐ[F] E) (l n : ℕ) [MeasurableSpace (GeneralLinear n E)]
    [BorelSpace (GeneralLinear n E)], IsCyclicAlgebra σ l →
    let B := sigmaSpace σ n
    let h := sigmaSpace_isTopological σ n
    (∀ x : GeneralLinear n E, B.chartHomeomorph h 1 x = x) ∧
    (B.continuousAd h 1).toMulEquiv = entrywiseAut σ n ∧
    ∀ a : GeneralLinear n E, B.centralizer a = sigmaCentralizer σ n a ∧
      ∀ (μ : Measure (GeneralLinear n E)) (m : Measure (sigmaCentralizer σ n a))
        [m.IsMulRightInvariant] (ν : Measure (LeftQuotient (sigmaCentralizer σ n a))),
        IsCompatible (sigmaCentralizer σ n a) μ m ν →
        ∀ f : GeneralLinear n E → ℂ,
          (Integrable (B.orbitFunction a f) ν ↔
            Integrable (twistedOrbitFunction (entrywiseAut σ n) a f) ν) ∧
          B.orbitalIntegral a ν f = sigmaOrbitalIntegral σ n a ν f

end Langlands.Endoscopy.TwistedSpace
