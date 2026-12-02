import Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaData
import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentInduction
import Langlands.Representation.Smooth.Definitions

/-! # Zeta data of a representation induced from a maximal parabolic subgroup

The proposition `IdempotentInductionZetaDataStatement` is a transfer of zeta data through
normalized parabolic induction, modelled on Theorem 3.4 of Godement–Jacquet 1972 (printed p. 36),
which assumes the full assertions of their Theorem 3.3 for the inducing representations and
their contragredients. It says: if `σ'` and `σ''` are admissible
representations of the unit groups of the corners `e B e` and `(1 - e) B (1 - e)` of a central
simple algebra `B` over a finite extension of `ℚ_p`, on which the scalars `Fˣ` act by scalars,
and both have zeta data (`HasSimpleZetaData`), then the normalized induced representation
`Ind(Bˣ, P_e, σ' ⊗ σ'')` (`idempotentInduced`) has zeta data. The module states the
proposition and contains no proof. -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.GodementJacquet.SimpleAlgebra

open Langlands.HarmonicAnalysis

/-- **Zeta data of parabolically induced representations** (modelled on Godement–Jacquet
1972, Theorem 3.4). Let `F` be a finite extension of `ℚ_p` with a local-field topology `TF`, residue
cardinality `q` and normalized absolute value `|·|`, let `B` be a central simple `F`-algebra of
dimension `n²` with its module topology and Borel σ-algebra, and let `e ≠ 0, 1` be an
idempotent of `B` whose corners `e B e` and `(1 - e) B (1 - e)` have dimensions `n'²` and
`n''²` (with their module topologies and Borel σ-algebras). Let `ψ` be a nontrivial unitary
additive character of `F`, and let `σ'`, `σ''` be admissible representations of
`(e B e)ˣ` and `((1 - e) B (1 - e))ˣ` on which every scalar `a ∈ Fˣ` acts by a scalar. If
`σ'` and `σ''` have zeta data for `n'` and `n''`, then the normalized induced representation
`idempotentInduced F he σ' σ''` of `Bˣ` has zeta data for `n`. -/
def IdempotentInductionZetaDataStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{0} p) (TF : F.TopologicalData),
    letI : TopologicalSpace F.Carrier := TF.topology
    letI : ValuativeRel F.Carrier := TF.valuativeRel
    haveI : IsNonarchimedeanLocalField F.Carrier := TF.localField
    ∀ (n : ℕ) (B : Type) [Ring B] [Algebra F.Carrier B] [FiniteDimensional F.Carrier B],
      Algebra.IsCentral F.Carrier B → IsSimpleRing B → Module.finrank F.Carrier B = n ^ 2 →
      letI : TopologicalSpace B := moduleTopology F.Carrier B
      letI : MeasurableSpace B := borel B
      ∀ (e : B) (he : IsIdempotentElem e), e ≠ 0 → e ≠ 1 →
      ∀ (n' n'' : ℕ), Module.finrank F.Carrier he.Corner = n' ^ 2 →
        Module.finrank F.Carrier he.one_sub.Corner = n'' ^ 2 →
      letI : TopologicalSpace he.Corner := moduleTopology F.Carrier he.Corner
      letI : MeasurableSpace he.Corner := borel he.Corner
      letI : TopologicalSpace he.one_sub.Corner := moduleTopology F.Carrier he.one_sub.Corner
      letI : MeasurableSpace he.one_sub.Corner := borel he.one_sub.Corner
      ∀ (ψ : UnitaryAdditiveCharacter F.Carrier)
        (V' : Type) [AddCommGroup V'] [Module ℂ V'] (σ' : Representation ℂ (he.Corner)ˣ V')
        (V'' : Type) [AddCommGroup V''] [Module ℂ V'']
        (σ'' : Representation ℂ (he.one_sub.Corner)ˣ V''),
        Langlands.IsAdmissible σ' → Langlands.IsAdmissible σ'' →
        (∀ a : F.Carrierˣ, ∃ c : ℂ,
          σ' (Units.map (algebraMap F.Carrier he.Corner).toMonoidHom a) = c • 1) →
        (∀ a : F.Carrierˣ, ∃ c : ℂ,
          σ'' (Units.map (algebraMap F.Carrier he.one_sub.Corner).toMonoidHom a) = c • 1) →
        HasSimpleZetaData TF.residueCardinality TF.normalizedAbs n' ψ σ' →
        HasSimpleZetaData TF.residueCardinality TF.normalizedAbs n'' ψ σ'' →
        HasSimpleZetaData TF.residueCardinality TF.normalizedAbs n ψ
          (idempotentInduced F.Carrier he σ' σ'')

end Langlands.GodementJacquet.SimpleAlgebra
