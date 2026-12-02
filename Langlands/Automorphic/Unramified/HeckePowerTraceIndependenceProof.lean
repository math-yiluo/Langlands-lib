import Langlands.Automorphic.Unramified.HeckeEulerProductRigidityProof

/-!
# Power-trace independence for finite families of Hecke characters

Distinct Hecke characters `χ₁, …, χ_r` of a number field have linearly independent sequences
of power traces: if `∑ cᵢ χᵢ,v(ϖ_v)^k = 0` at every finite place `v` outside a finite set and
every `k > 0`, then every `cᵢ` vanishes. The proof applies the trace independence of distinct
cuspidal classes (Jacquet–Shalika 1981, Theorem 4.2; `cuspidalSpectralRigidity`) to the
rank-one cuspidal classes of the `GL(1)` realizations of the `χᵢ`, which are distinct because
the rank-one class determines the character (`RankOneHecke.cuspidalClass_injective`).
-/

noncomputable section

universe u

set_option autoImplicit false

namespace Langlands.Automorphic.RankOneHecke

open Langlands.Global Langlands.Unramified Langlands.Automorphic

variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]

/-- Outside its exceptional set, the `k`-th power trace of `cuspidalSystem χ` at `v` is
`χ_v(ϖ)^k`, where `ϖ` is the uniformizer `uniformizerUnit` of the canonical `p`-adic package
of `F_v`. -/
theorem cuspidalSystem_powerTrace (χ : HeckeCharacter F) (v : FinitePlace F)
    (hv : v ∉ (cuspidalSystem.{u, 0} χ).exceptional) (k : ℕ) :
    (cuspidalSystem.{u, 0} χ).powerTrace v hv k =
      ((χ.finiteComponent v
        (CompletionPadic.padicField v).canonicalTopologicalData.uniformizerUnit : ℂˣ) : ℂ) ^ k := by
  let z : Fin 1 → ℂˣ := fun _ =>
    χ.finiteComponent v (CompletionPadic.padicField v).canonicalTopologicalData.uniformizerUnit
  have h : ((cuspidalSystem.{u, 0} χ).eigenvalues v hv).eulerPolynomial =
      (Eigenvalues.ofTuple z).eulerPolynomial := by
    rw [Eigenvalues.eulerPolynomial_ofTuple, Fin.prod_univ_one]
    exact cuspidalSystem_eulerPolynomial.{u, 0} χ v hv
  unfold SpectralSystem.powerTrace
  rw [Unramified.CuspidalSpectralRigidityReduction.powerTrace_eq_of_eulerPolynomial_eq _ _ h k,
    Eigenvalues.powerTrace_ofTuple, Fin.sum_univ_one]

end Langlands.Automorphic.RankOneHecke

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Unramified

/-- Rank-one power-trace independence: distinct Hecke characters, unramified outside `S`,
whose power traces `∑ cᵢ χᵢ,v(ϖ)^k` vanish at every finite place outside `S`, every
uniformizer `ϖ` and every `k > 0`, have all coefficients `cᵢ = 0`. -/
theorem heckePowerTraceIndependence : HeckePowerTraceIndependenceStatement.{u} := by
  intro K _ _ r χ hχ S _ c hc
  classical
  let : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  let S' : Finset (FinitePlace K) := S ∪ Finset.univ.biUnion fun i =>
    (RankOneHecke.cuspidalSystem.{u, 0} (χ i)).exceptional
  refine (cuspidalSpectralRigidity.{u, 0}).1 K r (fun i => RankOneHecke.cuspidalClass (χ i))
    (fun i => RankOneHecke.cuspidalSystem.{u, 0} (χ i))
    (fun i => RankOneHecke.cuspidalClass_hasSpectralSystem (χ i))
    (RankOneHecke.cuspidalClass_injective.comp hχ) S' (fun i v hv => ?_) c ?_
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩)
  · intro v hv k hk
    have hvS : v ∉ S := fun h => hv (Finset.mem_union_left _ h)
    rw [← hc v hvS _ (CompletionPadic.valued_uniformizerUnit_padicFieldAt v rfl) k hk]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RankOneHecke.cuspidalSystem_powerTrace]
    rfl

end Langlands.Automorphic.Unramified
