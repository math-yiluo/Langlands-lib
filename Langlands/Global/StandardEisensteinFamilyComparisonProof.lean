import Langlands.Global.AdelicEisensteinStandardFamilyComparisonProof
import Langlands.Global.AdelicEisensteinContinuationProof
import Langlands.Global.AdelicLeadingCuspidalInjectivityProof
import Langlands.Global.AdelicConvergentCuspidalTestExpansionProof
import Langlands.Global.AdelicCuspidalProjectionDecompositionProof
import Langlands.Global.AdelicLeviCuspFormMajorantProof

/-! # The regular-patch Eisenstein comparison for finite families of inducing data -/

universe u

namespace Langlands.Global

/-- **Comparison on a regular patch for a finite family of inducing data** (Bernstein–Lapid
§8.6, standard setting). For standard parabolics `P_I`, `P_Q` of one compatible family, a Weyl
element `w ∈ W(P_I, P_Q)` with `w(I) ⊆ Q` and `w⁻¹(Q) ⊆ I`, and finitely many automorphic forms
`φ v` with meromorphic coefficients `b v`: if `EP` continues `∑ v, b v λ · E(φ v, λ)` and
`∑ v, b v λ · M(w, λ)(φ v) = ∑ i, coeff i λ · ψ i` for regular `λ`, then on a nonempty open patch
where `wλ` is `R`-regular, `EP λ = ∑ i, coeff i λ · E(ψ i, wλ)`.

The proof applies `standardEisensteinFamilyComparisonReduction` to the proofs of its five
inputs. -/
theorem standardEisensteinFamilyComparison : StandardEisensteinFamilyComparisonStatement.{u} :=
  standardEisensteinFamilyComparisonReduction eisensteinMeromorphicContinuation
    leadingCuspidalInjectivity convergentCuspidalTestExpansion cuspidalProjectionDecomposition
    leviCuspFormPairingMajorant

end Langlands.Global
