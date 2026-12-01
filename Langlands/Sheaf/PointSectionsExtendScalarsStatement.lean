import Langlands.MathlibBase
import WeilConjectures.TraceFormula.PointFiberFunctorIntegral

/-!
# Sections over a separably closed point commute with extension of scalars to `ℚ̄_ℓ`

Let `k` be a separably closed field, `s = Spec k`, and `E` a finite extension of `ℚ_ℓ` inside
`ℚ̄_ℓ` with ring of integers `𝒪_E`. For an `𝒪̲_E`-module object `M` on `s_proét`, the sections
`Γ(s, -)` over the final object commute with the extension of scalars `ℚ̄_ℓ ⊗_{𝒪_E} -` along
`𝒪̲_E ⟶ E̲ ⟶ ℚ̲̄_ℓ`: the canonical comparison `ℚ̄_ℓ ⊗_{𝒪_E} Γ(s, M) ⟶ Γ(s, ℚ̄_ℓ ⊗_{𝒪_E} M)`
of weil-conjectures (`AlgebraicGeometry.ProEtale.CondensedRing.pointSectionsExtendScalarsComparison`)
is an isomorphism for every `M`, with no finiteness hypothesis on `M`. Weil-conjectures proves
this for finitely presented `M`
(`AlgebraicGeometry.ProEtale.CondensedRing.isIso_pointSectionsExtendScalarsComparison_app`).

This file states the proposition and does not prove it.
-/

noncomputable section

universe u

open CategoryTheory

namespace Langlands.Sheaf

open AlgebraicGeometry.ProEtale.CondensedRing

/-- For every separably closed field `k`, every finite extension `E` of `ℚ_ℓ` inside `ℚ̄_ℓ` and
every `𝒪̲_E`-module object `M` on `(Spec k)_proét`, the comparison
`ℚ̄_ℓ ⊗_{𝒪_E} Γ(Spec k, M) ⟶ Γ(Spec k, ℚ̄_ℓ ⊗_{𝒪_E} M)` is an isomorphism. -/
def PointSectionsExtendScalarsStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [IsSepClosed k]
    (E : PadicAlgCl.FiniteIntermediateField ℓ) (M : PointModIntegral ℓ k E),
    IsIso ((pointSectionsExtendScalarsComparison ℓ k E).app M)

end Langlands.Sheaf
