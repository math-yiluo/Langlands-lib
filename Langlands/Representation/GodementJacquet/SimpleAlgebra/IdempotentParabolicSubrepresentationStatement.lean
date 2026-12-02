import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentInduction
import Langlands.Representation.Smooth.Definitions
import Mathlib.RepresentationTheory.Irreducible

/-! # Irreducible representations with a nonzero Jacquet module are subrepresentations of
induced representations

The proposition `IdempotentParabolicSubrepresentationStatement` is Proposition 2.12 of
Godement–Jacquet 1972 (printed pp. 25–26), together with the decomposition (2.8) of an
irreducible admissible representation of the Levi subgroup `GL_{m'}(D) × GL_{m''}(D)` as a
tensor product: if `π` is an irreducible admissible representation of `Bˣ`, `B` a central
simple algebra over a finite extension of `ℚ_p`, and `e ≠ 0, 1` is an idempotent such that the
span of the vectors `π(u) v - v`, `u ∈ U_e`, is not the whole space, then `π` is a
subrepresentation of `Ind(Bˣ, P_e, σ' ⊗ σ'')` for irreducible admissible representations `σ'`,
`σ''` of the unit groups of the corners. The module states the proposition and contains no
proof. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.GodementJacquet.SimpleAlgebra

open Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer

/-- **Subrepresentations of parabolically induced representations** (Godement–Jacquet 1972,
Proposition 2.12 with (2.8)). Let `F` be a finite extension of `ℚ_p` with a local-field
topology `TF`, `B` a central simple `F`-algebra with its module topology, and `π` an
irreducible admissible representation of `Bˣ`. Let `e ≠ 0, 1` be an idempotent of `B` such that
the vectors `π(u) v - v`, `u` in `U_e = 1 + e B (1 - e)`, do not span the whole space. Then
there are irreducible admissible representations `σ'` of `(e B e)ˣ` and `σ''` of
`((1 - e) B (1 - e))ˣ` (the corners with their module topologies) and an injective
intertwining map from `π` to the normalized induced representation
`idempotentInduced F he σ' σ''`. -/
def IdempotentParabolicSubrepresentationStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{0} p) (TF : F.TopologicalData),
    letI : TopologicalSpace F.Carrier := TF.topology
    letI : ValuativeRel F.Carrier := TF.valuativeRel
    haveI : IsNonarchimedeanLocalField F.Carrier := TF.localField
    ∀ (B : Type) [Ring B] [Algebra F.Carrier B] [FiniteDimensional F.Carrier B],
      Algebra.IsCentral F.Carrier B → IsSimpleRing B →
      letI : TopologicalSpace B := moduleTopology F.Carrier B
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ Bˣ V),
        Langlands.IsAdmissible π → π.IsIrreducible →
        ∀ (e : B) (he : IsIdempotentElem e), e ≠ 0 → e ≠ 1 →
          Jacquet.Localization.relations π (upperCornerUnits F.Carrier he) 1 ≠ ⊤ →
          letI : TopologicalSpace he.Corner := moduleTopology F.Carrier he.Corner
          letI : TopologicalSpace he.one_sub.Corner := moduleTopology F.Carrier he.one_sub.Corner
          ∃ (V' : Type) (_ : AddCommGroup V') (_ : Module ℂ V')
            (σ' : Representation ℂ (he.Corner)ˣ V')
            (V'' : Type) (_ : AddCommGroup V'') (_ : Module ℂ V'')
            (σ'' : Representation ℂ (he.one_sub.Corner)ˣ V''),
            Langlands.IsAdmissible σ' ∧ σ'.IsIrreducible ∧
            Langlands.IsAdmissible σ'' ∧ σ''.IsIrreducible ∧
            ∃ T : π.IntertwiningMap (idempotentInduced F.Carrier he σ' σ''),
              Function.Injective T.toLinearMap

end Langlands.GodementJacquet.SimpleAlgebra
