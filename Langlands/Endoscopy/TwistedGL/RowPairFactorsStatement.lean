import Langlands.Endoscopy.TwistedGL.StandardQuotient
import Langlands.Representation.Classification.ConstituentRelations
import Langlands.Representation.NormalizedIntertwining.SubblockNormalizedComparison

/-! # Shifted pair factors for the row quotients of a GL standard module -/

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining Classification RankinSelberg

universe u v

/-- For strict real rows of tempered blocks, each pair of irreducible quotients
has the product L-polynomial and epsilon monomial at the shifted parameters.
The second member of each pair is dualized. -/
def RowPairFactorsStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
    (δ : ∀ i, Blocks.{u, max u v} F.canonicalTopologicalData (S i))
    (v : ∀ i, Fin (S i).length → ℝ) (J : Blocks.{u, max u v} F.canonicalTopologicalData B),
    let T := F.canonicalTopologicalData
    letI := F.canonicalTopologicalData.topology
    TemperedRows F B S δ → (∀ i, StrictAnti (v i)) →
    (∀ i, IsIrreducibleQuotient (T.twistedProductInduced (S i) (δ i) (v i)).representation
      (J i).representation) →
    HasRefinedPairPolynomials.{u,v} F ψ ν B S J δ v ∧
    ∀ (i j : Fin B.length) (e : ℂˣ × ℤ) (b : Fin (S i).length → Fin (S j).length → ℂˣ × ℤ),
      IsBlockPairEpsilonFactor.{u,v} F ψ ν (J i) (contragredientBlock J j) e →
      (∀ a d, IsBlockPairEpsilonFactor.{u,v} F ψ ν (δ i a) (contragredientBlock (δ j) d)
        (b a d)) →
      ∀ z : ℂ, epsilonMonomial T.residueCardinality e.1 e.2 z =
        ∏ a, ∏ d, epsilonMonomial T.residueCardinality (b a d).1 (b a d).2
          (z + (v i a : ℂ) - (v j d : ℂ))

end Langlands.Endoscopy.TwistedGL
