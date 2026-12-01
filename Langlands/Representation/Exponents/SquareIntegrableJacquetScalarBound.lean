import Langlands.Representation.Exponents.SquareIntegrableActualJacquetConeProof
import Langlands.Representation.Exponents.RealPartExistence
import Langlands.Representation.Classification.ProductLeviCentralCharacter
import Langlands.Representation.Classification.ProductLeviTemperedFactorizationAdapter
import Langlands.Representation.Smooth.Schur.Proof

/-! # Block-scalar characters of Jacquet constituents of square-integrable representations

Let `π` be a smooth representation of `GL_n(F)`, square-integrable modulo the center, and `S`
an irreducible admissible subquotient of the normalized Jacquet module of `π` along a standard
block parabolic with Levi `GL_{n_1}(F) × ⋯ × GL_{n_r}(F)`. The block scalars
`(a_1, …, a_r) ∈ (F^×)^r` act on `S` through a character `χ`, and `|χ(a)| ≤ 1` whenever
`|a_1| ≤ ⋯ ≤ |a_r|`. See the paired Markdown.
-/

noncomputable section

namespace Langlands

universe uF uV

/-- For an analytically square-integrable smooth representation `π` of `GL_n(F)`, `n > 0`, and
an irreducible admissible subquotient `S` of the normalized Jacquet module of `π` along the
standard upper block parabolic of a block shape `B`, the block scalars act on `S` through a
character `χ` of `(F^×)^r`, and `|χ(a)| ≤ 1` for every `a` with `|a_1| ≤ ⋯ ≤ |a_r|`. -/
def SquareIntegrableJacquetScalarBoundStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p) (T : F.TopologicalData),
    letI := T.topology
    ∀ (n : ℕ), 0 < n →
      ∀ (π : SmoothRep.{0, uF, uV} ℂ (GeneralLinear n F.Carrier)),
        T.IsSquareIntegrable π.representation →
        ∀ (B : GeneralLinear.BlockShape n) (S : SmoothRep.{0, uF, uV} ℂ (B.Levi F.Carrier)),
          S.IsAdmissible → S.IsIrreducible →
          SmoothRep.IsSubquotient S ((T.normalizedJacquetFunctor B).obj π) →
          ∃ χ : (Fin B.length → F.Carrierˣ) →* ℂˣ,
            (∀ (a : Fin B.length → F.Carrierˣ) (v : S),
              S.representation (B.blockScalarLevi F.Carrier a) v = (χ a : ℂ) • v) ∧
            ∀ a : Fin B.length → F.Carrierˣ,
              Monotone (fun j => T.normalizedAbs (a j : F.Carrier)) → ‖(χ a : ℂ)‖ ≤ 1

theorem squareIntegrableJacquetScalarBound :
    SquareIntegrableJacquetScalarBoundStatement.{uF, uV} := by
  intro p _ F T
  let := T.topology
  intro n hn π hsq B S hadm hirr hsub
  let := T.moduleTopology
  let : IsTopologicalRing F.Carrier :=
    IsModuleTopology.isTopologicalRing (Padic p) F.Carrier
  let := T.leviTopologicalGroup B
  obtain ⟨ω, ⟨_, hω⟩, _⟩ := admissibleSchur_centralCharacter S.representation hadm hirr
  let χ : (Fin B.length → F.Carrierˣ) →* ℂˣ := ω.comp (B.blockScalarToCenter F.Carrier)
  have hχ : ∀ (a : Fin B.length → F.Carrierˣ) (v : S),
      S.representation (B.blockScalarLevi F.Carrier a) v = (χ a : ℂ) • v :=
    fun a v => hω (B.blockScalarToCenter F.Carrier a) v
  have : Nontrivial S := by
    have := hirr
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ (B.Levi F.Carrier))
      S.representation.asModule
  have hopen : IsOpen (χ.ker : Set (Fin B.length → F.Carrierˣ)) :=
    Classification.HasScalarCharacter.isOpen_ker (ρ := S.representation) hχ
      (ProductLeviTemperedFactorization.continuous_blockScalarLevi B F.Carrier) S.isSmooth
  obtain ⟨x, hx⟩ := T.exists_isRealPartOf χ hopen
  have hcone := squareIntegrableActualJacquetCone p F T n hn π hsq B S hsub χ hχ x hx
  exact ⟨χ, hχ, ((hx.isClosedPositiveRootCone_iff).mp hcone.isClosedPositiveRootCone).2⟩

end Langlands
