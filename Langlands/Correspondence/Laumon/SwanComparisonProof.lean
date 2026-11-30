import Langlands.Correspondence.Laumon.LadicSwanRepresentative
import Langlands.Correspondence.Laumon.SwanComparison

/-!
# Proof of `TransportedLadicSwanStatement`

The Swan predicate `LadicHasSwan` of an irreducible ℓ-adic class agrees with Laumon's
slope-weighted Swan sum `ladicSwan` of some, equivalently every, representative; it does not
depend on the embedding into `ℂ` and is invariant under unramified twists.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Henniart.Laumon

open FiniteRepresentation LocalNumerical
open scoped ValuativeRel

universe uK uΩ uW

/-- Twisting an irreducible ℓ-adic class by an unramified character preserves its Swan
predicate, for `ℓ` different from the residue characteristic. -/
theorem ladicHasSwan_unramifiedTwist_iff
    (K : Type uK) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (Ω : Type uΩ) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : 𝓀[K]) ≠ 0) (ι : PadicAlgCl ℓ →+* ℂ) {k s : ℕ}
    (χ : ladicUnramifiedCharacters K Ω ℓ)
    (ρ : IrreducibleLadicClass.{uK, uΩ, uW} K Ω ℓ k.succPNat) :
    LadicHasSwan K Ω ℓ ι (ladicUnramifiedTwist K Ω ℓ k χ ρ) s ↔ LadicHasSwan K Ω ℓ ι ρ s := by
  obtain ⟨A, hA⟩ := Quotient.exists_rep (ladicClassForget K Ω ℓ ρ)
  have hTwist : classOf (FiniteRepresentation.twist χ.val.toMonoidHom A) =
      ladicClassForget K Ω ℓ (ladicUnramifiedTwist K Ω ℓ k χ ρ) := by
    change classOf A = ladicClassForget K Ω ℓ ρ at hA
    exact (twistClassEquiv_classOf χ.val.toMonoidHom A).symm.trans
      ((congrArg (twistClassEquiv χ.val.toMonoidHom) hA).trans
        (ladicClassForget_unramifiedTwist K Ω ℓ k χ ρ).symm)
  rw [ladicHasSwan_iff_ladicGaloisLastBreak K Ω ℓ ladicWeilTransport hℓ ι _ hTwist,
    ladicHasSwan_iff_ladicGaloisLastBreak K Ω ℓ ladicWeilTransport hℓ ι ρ hA,
    ladicGaloisLastBreak_twist K Ω ℓ χ.val.toMonoidHom χ.property.1]

/-- Laumon (2.1.2.5)–(2.1.2.6) against the transported Swan exponent of Henniart (1988),
§§4.1–4.2: `LadicHasSwan` is equality of `ladicSwan` with `s` for some, equivalently every,
representative, for every embedding into `ℂ`, and it is invariant under changing the embedding
and under unramified twists. -/
theorem transportedLadicSwan : TransportedLadicSwanStatement.{uK, uΩ, uW} := by
  intro K _ _ _ _ Ω _ _ _ ℓ _ hℓ ι k ρ s
  obtain ⟨A, hA⟩ := Quotient.exists_rep (ladicClassForget K Ω ℓ ρ)
  refine ⟨⟨fun hs => ⟨A, hA, (ladicHasSwan_iff_ladicSwan_eq K Ω ℓ hℓ ι ρ hA).mp hs⟩,
      fun ⟨_, hC, hs⟩ => (ladicHasSwan_iff_ladicSwan_eq K Ω ℓ hℓ ι ρ hC).mpr hs⟩,
    ⟨fun hs _ hC => (ladicHasSwan_iff_ladicSwan_eq K Ω ℓ hℓ ι ρ hC).mp hs,
      fun hs => (ladicHasSwan_iff_ladicSwan_eq K Ω ℓ hℓ ι ρ hA).mpr (hs A hA)⟩,
    fun ι' => ladicHasSwan_iff_of_embeddings K Ω ℓ ladicWeilTransport hℓ ι' ι ρ,
    fun χ => ladicHasSwan_unramifiedTwist_iff K Ω ℓ hℓ ι χ ρ⟩

end Langlands.Henniart.Laumon
