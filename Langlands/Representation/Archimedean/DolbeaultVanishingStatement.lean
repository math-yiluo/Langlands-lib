import Langlands.Representation.Archimedean.DolbeaultComplex

/-!
# Vanishing of the Dolbeault cohomology off the scalar of a central element

For a pair `(𝔤, K)` with a Hermitian grading (`HermitianGrading`), this file states
`DolbeaultVanishingStatement`: if a `𝔨`-part `u` of an `Ad(K)`-fixed central `z ∈ U(𝔤)` acts on
`E` by a scalar `μ` and `z_V − μ` is bijective, the Dolbeault cohomology (`DolbeaultComplex`)
vanishes, and so does the index when the cochain spaces are finite-dimensional.

This file states the result and does not prove it. See `DolbeaultVanishingStatement.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe uK uL uV uE

/-- **Vanishing off the scalar of a central element.** For `𝔤` finite-dimensional, `E` and
`σK` as in `DolbeaultCentreHomotopyStatement`, an element `z` of the centre of `U(𝔤)` fixed by
`K`, a `𝔨`-part `u` of `z` acting on `E` by a scalar `μ`, and a `𝔤`-module `V` with a compatible
action of `K` on which `z − μ` acts bijectively: every cohomology group `H^q(C^•(V; E))` is
zero, and the index `I(V; E)` vanishes when every `C^q(V; E)` is finite-dimensional. -/
def DolbeaultVanishingStatement : Prop :=
  ∀ {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {P : HarishChandraPair K L} (G : HermitianGrading P)
    {E : Type uE} [AddCommGroup E] [Module ℂ E] (σK : Representation ℂ K E)
    (σ : P.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E),
    (∀ (k : K) (X : P.kAlgebra) (e : E), σK k (σ X e) = σ (P.kAdLieHom k X) (σK k e)) →
    ∀ (z : UniversalEnvelopingAlgebra ℂ L) (u : UniversalEnvelopingAlgebra ℂ P.kAlgebra)
      (μ : ℂ),
      z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →
      (∀ k : K, P.envelopingAd k z = z) → G.IsCentreKPart z u →
      UniversalEnvelopingAlgebra.lift ℂ σ u = μ • 1 →
      ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K V)
        (π : L →ₗ⁅ℂ⁆ Module.End ℂ V),
        (∀ (k : K) (X : L) (v : V), ρ k (π X v) = π (P.ad k X) (ρ k v)) →
        Function.Bijective ⇑(UniversalEnvelopingAlgebra.lift ℂ π z - μ • (1 : Module.End ℂ V)) →
        (∀ q : ℕ, Subsingleton (G.dolbeaultCohomology ρ π σK σ q)) ∧
          ((∀ q : ℕ, FiniteDimensional ℂ (G.dolbeaultCochains ρ π σK σ q)) →
            G.dolbeaultIndex ρ π σK σ = 0)

end Langlands.Archimedean
