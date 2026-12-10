import Langlands.Representation.Archimedean.DolbeaultComplex
import Langlands.Representation.Archimedean.WignerLemma

/-!
# The Casimir homotopy on the Dolbeault complex

For a pair `(𝔤, K)` with a Hermitian grading (`HermitianGrading`) and symmetric, `𝔤`-invariant and
`K`-invariant Casimir data, this file states `DolbeaultCasimirHomotopyStatement`: the differential
`d̄` and the homotopy `h` of `DolbeaultComplex` preserve the cochains, `d̄ ∘ d̄ = 0`, `h` is natural
in the module, and `d̄h + hd̄ = ½ (Ω_V ∘ − − − ∘ (Ω_𝔨 − Z)_E)` on the cochains.

This file states the result and does not prove it. See `DolbeaultCasimirHomotopyStatement.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe uK uL uV uV' uE uι

/-- **The Casimir homotopy.** For symmetric, `𝔤`-invariant and `K`-invariant Casimir data,
a `𝔤`-module `V` with an action `ρ` of `K` satisfying `ρ(k) π(X) = π(Ad(k) X) ρ(k)`, and a module
`E` over `𝔨` with an action of `K`:

1. `d̄` maps cochains to cochains;
2. `d̄ ∘ d̄ = 0` (on all alternating maps);
3. `h` maps cochains to cochains;
4. `h` is natural for maps of `𝔤`-modules `φ : V → V'`: `h(φ ∘ c) = φ ∘ h(c)`;
5. on cochains `c` of degree `q + 1`,
   `(d̄h + hd̄)c = ½ (Ω_V ∘ c − c ∘ (1 ⊗ (Ω_𝔨 − Z)_E))`;
6. on cochains `c` of degree `0`, `hd̄c = ½ (Ω_V ∘ c − c ∘ (Ω_𝔨 − Z)_E)`;
7. if `Ω_𝔨 − Z` acts on `E` by a scalar `c_E`, then on cochains of degree `q + 1`
   `(d̄h + hd̄)c = ½ (Ω_V − c_E) ∘ c`, and `hd̄c = ½ (Ω_V − c_E) ∘ c` in degree `0`.

Here `Ω_V = Σᵢ π(aᵢ) π(bᵢ)` (`casimirOperator`) and `(Ω_𝔨 − Z)_E` is the image of
`casimirKPart a b` under `U(𝔨) → End(E)`. -/
def DolbeaultCasimirHomotopyStatement : Prop :=
  ∀ {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
    {P : HarishChandraPair K L} (G : HermitianGrading P) {ι : Type uι} [Fintype ι]
    {a b : ι → L},
    (∑ i, a i ⊗ₜ[ℂ] b i = ∑ i, b i ⊗ₜ[ℂ] a i) →
    (∀ x : L, ∑ i, (⁅x, a i⁆ ⊗ₜ[ℂ] b i + a i ⊗ₜ[ℂ] ⁅x, b i⁆) = 0) →
    (∀ k : K, ∑ i, P.ad k (a i) ⊗ₜ[ℂ] P.ad k (b i) = ∑ i, a i ⊗ₜ[ℂ] b i) →
    ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K V)
      (π : L →ₗ⁅ℂ⁆ Module.End ℂ V),
      (∀ (k : K) (X : L) (v : V), ρ k (π X v) = π (P.ad k X) (ρ k v)) →
    ∀ {E : Type uE} [AddCommGroup E] [Module ℂ E] (σK : Representation ℂ K E)
      (σ : P.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E),
      (∀ q : ℕ, ∀ c ∈ G.dolbeaultCochains ρ π σK σ q,
        G.dolbeaultDifferential π q c ∈ G.dolbeaultCochains ρ π σK σ (q + 1)) ∧
      (∀ (q : ℕ) (c : G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V)),
        G.dolbeaultDifferential π (q + 1) (G.dolbeaultDifferential π q c) = 0) ∧
      (∀ q : ℕ, ∀ c ∈ G.dolbeaultCochains ρ π σK σ (q + 1),
        G.dolbeaultHomotopy a b π q c ∈ G.dolbeaultCochains ρ π σK σ q) ∧
      (∀ {V' : Type uV'} [AddCommGroup V'] [Module ℂ V'] (π' : L →ₗ⁅ℂ⁆ Module.End ℂ V')
        (φ : V →ₗ[ℂ] V'), (∀ (X : L) (v : V), φ (π X v) = π' X (φ v)) →
        ∀ (q : ℕ) (c : G.minus [⋀^Fin (q + 1)]→ₗ[ℂ] (E →ₗ[ℂ] V)),
          G.dolbeaultHomotopy a b π' q ((LinearMap.llcomp ℂ E V V' φ).compAlternatingMap c) =
            (LinearMap.llcomp ℂ E V V' φ).compAlternatingMap
              (G.dolbeaultHomotopy a b π q c)) ∧
      (∀ q : ℕ, ∀ c ∈ G.dolbeaultCochains ρ π σK σ (q + 1),
        ∀ (Y : Fin (q + 1) → G.minus) (e : E),
          G.dolbeaultDifferential π q (G.dolbeaultHomotopy a b π q c) Y e +
              G.dolbeaultHomotopy a b π (q + 1) (G.dolbeaultDifferential π (q + 1) c) Y e =
            (1 / 2 : ℂ) • (casimirOperator a b π (c Y e) -
              c Y (UniversalEnvelopingAlgebra.lift ℂ σ (G.casimirKPart a b) e))) ∧
      (∀ c ∈ G.dolbeaultCochains ρ π σK σ 0, ∀ (Y : Fin 0 → G.minus) (e : E),
        G.dolbeaultHomotopy a b π 0 (G.dolbeaultDifferential π 0 c) Y e =
          (1 / 2 : ℂ) • (casimirOperator a b π (c Y e) -
            c Y (UniversalEnvelopingAlgebra.lift ℂ σ (G.casimirKPart a b) e))) ∧
      ∀ cE : ℂ, UniversalEnvelopingAlgebra.lift ℂ σ (G.casimirKPart a b) = cE • 1 →
        (∀ q : ℕ, ∀ c ∈ G.dolbeaultCochains ρ π σK σ (q + 1),
          ∀ (Y : Fin (q + 1) → G.minus) (e : E),
            G.dolbeaultDifferential π q (G.dolbeaultHomotopy a b π q c) Y e +
                G.dolbeaultHomotopy a b π (q + 1) (G.dolbeaultDifferential π (q + 1) c) Y e =
              (1 / 2 : ℂ) • (casimirOperator a b π (c Y e) - cE • c Y e)) ∧
        ∀ c ∈ G.dolbeaultCochains ρ π σK σ 0, ∀ (Y : Fin 0 → G.minus) (e : E),
          G.dolbeaultHomotopy a b π 0 (G.dolbeaultDifferential π 0 c) Y e =
            (1 / 2 : ℂ) • (casimirOperator a b π (c Y e) - cE • c Y e)

end Langlands.Archimedean
