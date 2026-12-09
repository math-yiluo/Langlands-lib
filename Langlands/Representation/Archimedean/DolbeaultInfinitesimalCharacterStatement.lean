import Langlands.Representation.Archimedean.DolbeaultComplex

/-!
# The infinitesimal character on the `𝔭⁻`-invariants and the Dolbeault index

For a pair `(𝔤, K)` with a Hermitian grading (`HermitianGrading`), this file states
`DolbeaultInfinitesimalCharacterStatement`: if `E` embeds `𝔨`-equivariantly into the
`𝔭⁻`-invariants of a `𝔤`-module `F` on which `z ∈ U(𝔤)` acts by `χ`, every `u ∈ U(𝔨)` with
`z − u ∈ U(𝔤) 𝔭⁻` acts on `E` by `χ`; and for `z` central and `Ad(K)`-fixed, the Dolbeault
cohomology (`DolbeaultComplex`) and the index vanish when `z_V − χ` is bijective.

This file states the result and does not prove it. See `DolbeaultInfinitesimalCharacterStatement.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe uK uL uV uE uF

/-- **The infinitesimal character on the `𝔭⁻`-invariants.** For `𝔤` finite-dimensional, a
`𝔤`-module `F`, and a module `E` over `𝔨` embedded by an injective `𝔨`-map `j : E → F` into the
`𝔭⁻`-invariants of `F`:

1. if `z ∈ U(𝔤)` acts on `F` by a scalar `χ` and `u ∈ U(𝔨)` satisfies `z − u ∈ U(𝔤) 𝔭⁻`, then
   `u` acts on `E` by `χ`;
2. if moreover `K` acts on `E` with `σK(k) σ(X) = σ(Ad(k) X) σK(k)`, `z` is central in `U(𝔤)`,
   fixed by `K`, acts on `F` by `χ`, and `z − χ` acts bijectively on a `𝔤`-module `V` with a
   compatible action of `K`, then every cohomology group `H^q(C^•(V; E))` is zero and the index
   `I(V; E)` vanishes when every `C^q(V; E)` is finite-dimensional. -/
def DolbeaultInfinitesimalCharacterStatement : Prop :=
  ∀ {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {P : HarishChandraPair K L} (G : HermitianGrading P)
    {F : Type uF} [AddCommGroup F] [Module ℂ F] (πF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    {E : Type uE} [AddCommGroup E] [Module ℂ E] (σK : Representation ℂ K E)
    (σ : P.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E) (j : E →ₗ[ℂ] F),
    Function.Injective j →
    (∀ (X : P.kAlgebra) (e : E), j (σ X e) = πF (X : L) (j e)) →
    (∀ Y ∈ G.minus, ∀ e : E, πF Y (j e) = 0) →
    (∀ (z : UniversalEnvelopingAlgebra ℂ L) (u : UniversalEnvelopingAlgebra ℂ P.kAlgebra)
        (χ : ℂ),
        UniversalEnvelopingAlgebra.lift ℂ πF z = χ • 1 →
        z - P.envelopingKInclusion u ∈ G.minusLeftIdeal →
        UniversalEnvelopingAlgebra.lift ℂ σ u = χ • 1) ∧
    ((∀ (k : K) (X : P.kAlgebra) (e : E), σK k (σ X e) = σ (P.kAdLieHom k X) (σK k e)) →
      ∀ (z : UniversalEnvelopingAlgebra ℂ L) (χ : ℂ),
        z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →
        (∀ k : K, P.envelopingAd k z = z) →
        UniversalEnvelopingAlgebra.lift ℂ πF z = χ • 1 →
        ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K V)
          (π : L →ₗ⁅ℂ⁆ Module.End ℂ V),
          (∀ (k : K) (X : L) (v : V), ρ k (π X v) = π (P.ad k X) (ρ k v)) →
          Function.Bijective
            ⇑(UniversalEnvelopingAlgebra.lift ℂ π z - χ • (1 : Module.End ℂ V)) →
          (∀ q : ℕ, Subsingleton (G.dolbeaultCohomology ρ π σK σ q)) ∧
            ((∀ q : ℕ, FiniteDimensional ℂ (G.dolbeaultCochains ρ π σK σ q)) →
              G.dolbeaultIndex ρ π σK σ = 0))

end Langlands.Archimedean
