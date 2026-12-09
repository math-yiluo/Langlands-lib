import Langlands.Representation.Archimedean.DolbeaultComplex

/-!
# The centre of `U(𝔤)` on the Dolbeault complex

For a pair `(𝔤, K)` with a Hermitian grading (`HermitianGrading`), this file states
`DolbeaultCentreHomotopyStatement`: for `z` central in `U(𝔤)` and fixed by `K`, with a `𝔨`-part
`u`, the map `c ↦ z_V ∘ c − c ∘ u_E` on the Dolbeault cochains (`DolbeaultComplex`) is
null-homotopic, by a homotopy natural in `V`. No complete reducibility is assumed.

This file states the result and does not prove it. See `DolbeaultCentreHomotopyStatement.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe uK uL uV uE

/-- **The centre of `U(𝔤)` on the Dolbeault complex.** For `𝔤` finite-dimensional, a module
`E` over `𝔨` with an action `σK` of `K` satisfying `σK(k) σ(X) = σ(Ad(k) X) σK(k)`, an element `z`
of the centre of `U(𝔤)` fixed by `K` and a `𝔨`-part `u` of `z`, there are operators
`h_V : C^{q+1}(V; E) → C^q(V; E)`, one for each `𝔤`-module `V` with an action of `K` (on all
alternating maps, of a fixed universe), such that:

1. `h` is natural on cochains for maps `φ : V → V'` of `𝔤`-modules commuting with `K`, between
   modules satisfying `ρ(k) π(X) = π(Ad(k) X) ρ(k)`;
2. for every such `V`, `h_V` maps cochains to cochains, and on cochains
   `(d̄h + hd̄)c = z_V ∘ c − c ∘ (1 ⊗ u_E)` in degree `q + 1` and `hd̄c = z_V ∘ c − c ∘ u_E` in
   degree `0`.

No hypothesis of complete reducibility on `K` is made. -/
def DolbeaultCentreHomotopyStatement : Prop :=
  ∀ {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {P : HarishChandraPair K L} (G : HermitianGrading P)
    {E : Type uE} [AddCommGroup E] [Module ℂ E] (σK : Representation ℂ K E)
    (σ : P.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E),
    (∀ (k : K) (X : P.kAlgebra) (e : E), σK k (σ X e) = σ (P.kAdLieHom k X) (σK k e)) →
    ∀ (z : UniversalEnvelopingAlgebra ℂ L) (u : UniversalEnvelopingAlgebra ℂ P.kAlgebra),
      z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →
      (∀ k : K, P.envelopingAd k z = z) → G.IsCentreKPart z u →
      ∃ h : ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V], Representation ℂ K V →
          (L →ₗ⁅ℂ⁆ Module.End ℂ V) → ∀ q : ℕ,
          (G.minus [⋀^Fin (q + 1)]→ₗ[ℂ] (E →ₗ[ℂ] V)) →ₗ[ℂ]
            (G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V)),
        (∀ (V V' : Type uV) [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
          (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
          (ρ' : Representation ℂ K V') (π' : L →ₗ⁅ℂ⁆ Module.End ℂ V') (φ : V →ₗ[ℂ] V'),
          (∀ (k : K) (X : L) (v : V), ρ k (π X v) = π (P.ad k X) (ρ k v)) →
          (∀ (k : K) (X : L) (v : V'), ρ' k (π' X v) = π' (P.ad k X) (ρ' k v)) →
          (∀ (X : L) (v : V), φ (π X v) = π' X (φ v)) →
          (∀ (k : K) (v : V), φ (ρ k v) = ρ' k (φ v)) →
          ∀ q : ℕ, ∀ c ∈ G.dolbeaultCochains ρ π σK σ (q + 1),
            h V' ρ' π' q ((LinearMap.llcomp ℂ E V V' φ).compAlternatingMap c) =
              (LinearMap.llcomp ℂ E V V' φ).compAlternatingMap (h V ρ π q c)) ∧
        ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K V)
          (π : L →ₗ⁅ℂ⁆ Module.End ℂ V),
          (∀ (k : K) (X : L) (v : V), ρ k (π X v) = π (P.ad k X) (ρ k v)) →
          (∀ q : ℕ, ∀ c ∈ G.dolbeaultCochains ρ π σK σ (q + 1),
            h V ρ π q c ∈ G.dolbeaultCochains ρ π σK σ q) ∧
          (∀ q : ℕ, ∀ c ∈ G.dolbeaultCochains ρ π σK σ (q + 1),
            ∀ (Y : Fin (q + 1) → G.minus) (e : E),
              G.dolbeaultDifferential π q (h V ρ π q c) Y e +
                  h V ρ π (q + 1) (G.dolbeaultDifferential π (q + 1) c) Y e =
                UniversalEnvelopingAlgebra.lift ℂ π z (c Y e) -
                  c Y (UniversalEnvelopingAlgebra.lift ℂ σ u e)) ∧
          ∀ c ∈ G.dolbeaultCochains ρ π σK σ 0, ∀ (Y : Fin 0 → G.minus) (e : E),
            h V ρ π 0 (G.dolbeaultDifferential π 0 c) Y e =
              UniversalEnvelopingAlgebra.lift ℂ π z (c Y e) -
                c Y (UniversalEnvelopingAlgebra.lift ℂ σ u e)

end Langlands.Archimedean
