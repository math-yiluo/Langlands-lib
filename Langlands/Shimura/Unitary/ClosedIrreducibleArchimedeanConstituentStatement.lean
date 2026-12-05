import Langlands.Shimura.Unitary.HarrisUnitaryArchimedeanPair
import Langlands.Shimura.Unitary.HarrisClozelGlobalJLStatement
import Langlands.Representation.Archimedean.GKModule

/-! # Uniqueness of the archimedean constituent of a closed irreducible summand of `L²(G₀)`

Let `G₀ = D.rationalUnitaryGroupScheme` be the unitary group of a central simple unitary datum
`D` with Harris charts `C`, so that `G₀(ℝ)` is modelled by `σ.unitary = U(n - 1, 1) × U(n)^k`
(`harrisArchimedeanInvolution`) with the pair `(𝔤, K₀,∞) = harrisUnitaryPair`. This file states
that a closed irreducible `G₀(𝔸)`-subrepresentation `T₀` of the canonical `L²([G₀])` under
right translation (`canonicalL2RightAction`), where `[G₀] = (A_{G₀} G₀(ℚ))\G₀(𝔸)` and `A_{G₀}`
is the image in `G₀(𝔸)` of the positive real points of the chosen split component of `G₀`, has at
most one irreducible `(𝔤, K₀,∞)`-module occurring in it at the archimedean place
(`IsUnitaryArchimedeanEmbedding`), up to isomorphism
(`ClosedIrreducibleArchimedeanConstituentUniquenessStatement`).

This is the uniqueness of the archimedean component `T₀,∞` of the factorization
`T₀ = T₀,∞ ⊗ T₀,f` used by Clozel (*Représentations galoisiennes associées aux représentations
automorphes autoduales de `GL(n)`*, Publ. Math. IHÉS 73 (1991), §5). The file states the result
and does not prove it. See `ClosedIrreducibleArchimedeanConstituentStatement.md`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

namespace CentralSimpleUnitaryData

open Langlands.Global Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.Shimura.HarrisClozel (IsClosedIrreducible)

variable {E K A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {m : ℕ} (D : CentralSimpleUnitaryData E K A m)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution m Φ)

/-- **Uniqueness of the archimedean constituent of a closed irreducible summand of `L²(G₀)`.**
For every proof `hCST` of the hypothesis on central split tori, every proof `hG₀` that
`G₀ = D.rationalUnitaryGroupScheme` is connected reductive, and every closed irreducible
subrepresentation `T₀` of the canonical `L²([G₀])`, `[G₀] = (A_{G₀} G₀(ℚ))\G₀(𝔸)`, under right
translation: if `(ρ, π)` on `V` and
`(ρ', π')` on `V'` are irreducible `(𝔤, K₀,∞)`-modules of `harrisUnitaryPair m (E →+* ℝ)
C.distinguished` that occur in `T₀` at the archimedean place through `emb` and `emb'`
(`D.IsUnitaryArchimedeanEmbedding C hCST hG₀ T₀`), then there is a linear isomorphism
`e : V ≃ V'` with `e ∘ ρ(k) = ρ'(k) ∘ e` for `k ∈ K₀,∞` and `e ∘ π(X) = π'(X) ∘ e` for
`X ∈ 𝔤`. -/
def ClosedIrreducibleArchimedeanConstituentUniquenessStatement : Prop :=
  ∀ (hCST : CentralSplitTorusCharacterStatement.{0})
    (hG₀ : IsConnectedReductive D.rationalUnitaryGroupScheme)
    (T₀ : Subrepresentation (canonicalL2RightAction ℚ D.rationalUnitaryGroupScheme hCST hG₀)),
    IsClosedIrreducible T₀ →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (harrisUnitaryK m (E →+* ℝ) C.distinguished) V)
      (π : HarrisUnitaryLieAlgebra m (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V)
      (emb : V →ₗ[ℂ] MeasureTheory.Lp ℂ 2 (canonicalMeasure ℚ D.rationalUnitaryGroupScheme))
      (V' : Type) [AddCommGroup V'] [Module ℂ V']
      (ρ' : Representation ℂ (harrisUnitaryK m (E →+* ℝ) C.distinguished) V')
      (π' : HarrisUnitaryLieAlgebra m (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V')
      (emb' : V' →ₗ[ℂ] MeasureTheory.Lp ℂ 2 (canonicalMeasure ℚ D.rationalUnitaryGroupScheme)),
      (harrisUnitaryPair m (E →+* ℝ) C.distinguished).IsGKModule ρ π →
      Langlands.Archimedean.IsIrreducibleGKModule ρ π →
      D.IsUnitaryArchimedeanEmbedding C hCST hG₀ T₀ ρ π emb →
      (harrisUnitaryPair m (E →+* ℝ) C.distinguished).IsGKModule ρ' π' →
      Langlands.Archimedean.IsIrreducibleGKModule ρ' π' →
      D.IsUnitaryArchimedeanEmbedding C hCST hG₀ T₀ ρ' π' emb' →
      ∃ e : V ≃ₗ[ℂ] V',
        (∀ (k : harrisUnitaryK m (E →+* ℝ) C.distinguished) (v : V), e (ρ k v) = ρ' k (e v)) ∧
        ∀ (X : HarrisUnitaryLieAlgebra m (E →+* ℝ)) (v : V), e (π X v) = π' X (e v)

end CentralSimpleUnitaryData

end Langlands.Shimura
