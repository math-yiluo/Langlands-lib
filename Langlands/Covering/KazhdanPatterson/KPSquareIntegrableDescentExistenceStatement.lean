import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Covering.KazhdanPatterson.KPScalarPowerValues
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.JacquetLanglands.EssentiallySquareIntegrable
import Langlands.Representation.MatrixCoefficient.SmoothSquareIntegrability
import Langlands.Representation.Classification.ConstituentRelations

/-! # Existence of the metaplectic descent for unitary central characters -/

namespace Langlands.KazhdanPatterson

open CategoryTheory MeasureTheory
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

/-- The descent existence clause of `KPMetaplecticCorrespondenceStatement` for unitary `ω`.
Fix a genuine character `ω̃` of the cover centre with `ω̃(s(zⁿ)) = ω(z)`. Every genuine
irreducible essentially square-integrable representation of the cover with central character
`ω̃` lifts to an irreducible essentially square-integrable representation `π` of `GL_r(F)` with
central character `ω`, in the sense of `IsKPCharacterLift`. This is the direction treated in
the remarks following the proof of the theorem in Flicker–Kazhdan, §26, in the full-group
form of Zou, Proposition 3.6. -/
def KPSquareIntegrableDescentExistenceStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ r : ℕ, 0 < r →
    ∀ (c : ℤ)
      (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
      (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
      steinbergKPCocycle hc ψ n hn hA H 0
    let G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
      K.pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (ω : Fˣ →* ℂˣ) (ωt : Subgroup.center G.Extension →* ℂˣ),
    (∀ a : rootsOfUnity n F, ωt ⟨inl G a, G.inl_mem_center a⟩ = ε.val a) →
    (∀ z : Fˣ, ωt ⟨scalarPowerLift G n z, scalarPowerLift_mem_center G n hA z⟩ = ω z) →
    (∀ z : Fˣ, ‖((ω z : ℂˣ) : ℂ)‖ = 1) →
    letI := D.topology
    letI := D.isTopologicalGroup
    let Q := G.Extension ⧸ Subgroup.center G.Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    let Rep := KPGenuineSmoothRep.{0, 0} G D.topology ε
    ∀ L : Rep, L.obj.IsIrreducible →
      (∀ (μ : Measure Q) [μ.IsHaarMeasure], L.obj.IsEssentiallySquareIntegrableModuloCenter μ) →
      HasScalarCharacter L.obj.representation (Subgroup.center G.Extension).subtype ωt →
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
        (π : Representation ℂ (GeneralLinear r F) W),
        π.IsIrreducible ∧ JacquetLanglands.IsEssentiallySquareIntegrable π ∧
          HasScalarCharacter π GeneralLinear.scalar ω ∧
          IsKPCharacterLift hn K H c D ε L.obj.representation π

end Langlands.KazhdanPatterson
