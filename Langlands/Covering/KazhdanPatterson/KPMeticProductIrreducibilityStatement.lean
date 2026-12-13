import Langlands.Covering.KazhdanPatterson.KPInducedProductLiftStatement
import Langlands.Covering.KazhdanPatterson.KPMetaplecticCorrespondenceStatement

set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open CategoryTheory MeasureTheory GeneralLinear Classification
open NormalizedTwoCocycle.Extension (inl projection)
attribute [local instance] trivialCoefficientAction

/-- Irreducibility passes to a genuine product of matching essentially square-integrable
blocks when the entire linear product is irreducible. -/
def KPMeticProductIrreducibilityStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ)
      (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
      (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F),
    (∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
    let G : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => (K s).pointwiseMul (determinantTwist H c)
    ∀ (D : ∀ s, LocalSplitData (projection (G s)))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    let T : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData :=
      LocalFieldData.ofInstances F
    ∀ (r : ℕ) (_hr : 0 < r) (B : BlockShape r) (hB : 0 < B.length)
      (πt : ∀ i : Fin B.length,
        KPGenuineSmoothRep.{0, 0} (G (B.size i)) (D (B.size i)).topology ε)
      (V : Fin B.length → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      (ρ : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i))
      (ω : Subgroup.center (G r).Extension →* ℂˣ)
      (P : KPGenuineSmoothRep.{0, 0} (G r) (D r).topology ε)
      (W : Type) [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear r F) W),
      (∀ i, ∃ ωi : Fˣ →* ℂˣ, (ρ i).IsIrreducible ∧
        JacquetLanglands.IsEssentiallySquareIntegrable (ρ i) ∧
        HasScalarCharacter (ρ i) GeneralLinear.scalar ωi ∧
        ∀ ζ : rootsOfUnity n F, ωi ζ = 1) →
      (∀ i, letI := (D (B.size i)).topology
        letI := (D (B.size i)).isTopologicalGroup
        let Q := (G (B.size i)).Extension ⧸ Subgroup.center (G (B.size i)).Extension
        letI : MeasurableSpace Q := borel Q
        letI : BorelSpace Q := ⟨rfl⟩
        (πt i).obj.IsIrreducible ∧
          (∀ (μ : Measure Q) [μ.IsHaarMeasure],
            (πt i).obj.IsEssentiallySquareIntegrableModuloCenter μ) ∧
          IsKPCharacterLift hn (K (B.size i)) H c (D (B.size i)) ε
            (πt i).obj.representation (ρ i)) →
      IsKPInducedProduct hn hA K H c D ε B hB πt ω P →
      Nonempty (π.Equiv (T.normalizedProductInduced B ρ)) →
      π.IsIrreducible →
      letI := (D r).topology
      P.obj.IsIrreducible

end Langlands.KazhdanPatterson
