import Langlands.Representation.Archimedean.HermitianGrading
import Langlands.Representation.Archimedean.CochainWedgeContraction
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The Dolbeault complex of a `(𝔤, K)`-module for a Hermitian grading

Let `G` be a Hermitian grading of a pair `P = (𝔤, K)` (`HermitianGrading`), with eigenspaces
`𝔭⁺` and `𝔭⁻`. For a `𝔤`-module `V` with an action of `K` and a module `E` over `𝔨` with an
action of `K`, the Dolbeault cochains of degree `q` are the linear maps
`Λ^q 𝔭⁻ ⊗ E → V` equivariant for `K` and `𝔨`, written as alternating `q`-linear maps
`c : (𝔭⁻)^q → Hom(E, V)` (`dolbeaultCochains`). The differential is
`(d̄c)(Y₀, …, Y_q)(e) = Σ_j (−1)^j Y_j · c(Y₀, …, Ŷ_j, …, Y_q)(e)` (`dolbeaultDifferential`), the
Chevalley–Eilenberg differential of the abelian Lie algebra `𝔭⁻` with coefficients in
`Hom(E, V)`, defined on all alternating maps. For a finite family of pairs `(aᵢ, bᵢ)` the
operator `(hc)(Y₁, …, Y_q)(e) = Σᵢ pr₊(aᵢ) · c(pr₋(bᵢ), Y₁, …, Y_q)(e)` (`dolbeaultHomotopy`),
also defined on all alternating maps, lowers the degree by one. The actions on `V` and on `E`
are independent data. When they are compatible, for instance when
`ρ(k) π(Y) = π(Ad(k) Y) ρ(k)` for `k ∈ K` and `Y ∈ 𝔭⁻`, `d̄` maps cochains to cochains; and for
genuine pair modules `V` and `E` the cochains with `d̄` form the relative complex of the pair
`(𝔨 ⊕ 𝔭⁻, K)` with coefficients in `Hom(E, V)`, `𝔭⁻` acting on `E` by `0`. The file defines
the cocycles, the coboundaries and their quotient (the cohomology of the complex when `d̄`
preserves the cochains and `d̄ ∘ d̄ = 0`), and the index `Σ_q (−1)^q dim C^q`
(`dolbeaultIndex`). See `DolbeaultComplex.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe uK uL uV uE uM uN uι

/-- The derivation `D` acting on the arguments of a function of `q` arguments:
`(D ⋆ g)(Y₁, …, Y_q) = Σ_j g(Y₁, …, D Y_j, …, Y_q)`. For an alternating map `g`, read as a
linear map on `Λ^q`, `D ⋆ g` is `g` composed with the action of `D` on `Λ^q` by derivations. -/
def argumentDerivation {N : Type uN} [AddCommGroup N] [Module ℂ N] {M : Type uM}
    [AddCommGroup M] [Module ℂ M] {q : ℕ} (D : N →ₗ[ℂ] N) (g : (Fin q → N) → M) :
    (Fin q → N) → M :=
  fun Y => ∑ j, g (Function.update Y j (D (Y j)))

theorem argumentDerivation_apply {N : Type uN} [AddCommGroup N] [Module ℂ N] {M : Type uM}
    [AddCommGroup M] [Module ℂ M] {q : ℕ} (D : N →ₗ[ℂ] N) (g : (Fin q → N) → M)
    (Y : Fin q → N) :
    argumentDerivation D g Y = ∑ j, g (Function.update Y j (D (Y j))) :=
  rfl

variable {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
  {P : HarishChandraPair K L}

namespace HermitianGrading

variable (G : HermitianGrading P) {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {E : Type uE} [AddCommGroup E] [Module ℂ E]

/-! ## Cochains -/

/-- **The Dolbeault cochains** `C^q(V; E)`: the alternating `q`-linear maps
`c : (𝔭⁻)^q → Hom(E, V)`, that is, the linear maps `Λ^q 𝔭⁻ ⊗ E → V`, that are equivariant for
`𝔨`, `X · c(Y)(e) = Σ_j c(Y₁, …, [X, Y_j], …, Y_q)(e) + c(Y)(X · e)` for `X ∈ 𝔨`, and for `K`,
`c(Ad(k) Y₁, …, Ad(k) Y_q)(k · e) = k · c(Y)(e)`. Here `π` and `ρ` are the actions of `𝔤` and
`K` on `V`, and `σ` and `σK` those of `𝔨` and `K` on `E`. -/
def dolbeaultCochains (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (σK : Representation ℂ K E) (σ : P.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E) (q : ℕ) :
    Submodule ℂ (G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V)) where
  carrier := {c | (∀ (X : P.kAlgebra) (Y : Fin q → G.minus) (e : E),
      π (X : L) (c Y e) =
        argumentDerivation (G.minusBracket X) (fun Y' => c Y' e) Y + c Y (σ X e)) ∧
    ∀ (k : K) (Y : Fin q → G.minus) (e : E),
      c (fun j => G.minusAd k (Y j)) (σK k e) = ρ k (c Y e)}
  zero_mem' := ⟨fun X Y e => by simp [argumentDerivation], fun k Y e => by simp⟩
  add_mem' {c d} hc hd := by
    refine ⟨fun X Y e => ?_, fun k Y e => ?_⟩
    · simp only [add_apply, LinearMap.add_apply, map_add, hc.1 X Y e,
        hd.1 X Y e, argumentDerivation, Finset.sum_add_distrib]
      abel
    · simp only [add_apply, LinearMap.add_apply, map_add, hc.2 k Y e,
        hd.2 k Y e]
  smul_mem' t c hc := by
    refine ⟨fun X Y e => ?_, fun k Y e => ?_⟩
    · simp only [smul_apply, LinearMap.smul_apply, map_smul, hc.1 X Y e,
        argumentDerivation, Finset.smul_sum, smul_add]
    · simp only [smul_apply, LinearMap.smul_apply, map_smul, hc.2 k Y e]

/-! ## The differential and the homotopy -/

/-- `Y ↦ (φ ↦ π(Y) ∘ φ)`, from `𝔭⁻` to the endomorphisms of `Hom(E, V)`. -/
def minusPostcomposition (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) :
    G.minus →ₗ[ℂ] Module.End ℂ (E →ₗ[ℂ] V) :=
  (LinearMap.llcomp ℂ E V V).comp ((π : L →ₗ[ℂ] Module.End ℂ V).comp G.minus.subtype)

@[simp]
theorem minusPostcomposition_apply (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (Y : G.minus)
    (φ : E →ₗ[ℂ] V) (e : E) : G.minusPostcomposition π Y φ e = π (Y : L) (φ e) :=
  rfl

/-- **The Dolbeault differential**
`(d̄c)(Y₀, …, Y_q)(e) = Σ_j (−1)^j Y_j · c(Y₀, …, Ŷ_j, …, Y_q)(e)`, on all alternating maps
`(𝔭⁻)^q → Hom(E, V)`: the wedge operator `wedgeOperator` of `Y ↦ π(Y) ∘ −`. -/
def dolbeaultDifferential (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (q : ℕ) :
    (G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V)) →ₗ[ℂ]
      (G.minus [⋀^Fin (q + 1)]→ₗ[ℂ] (E →ₗ[ℂ] V)) where
  toFun c := wedgeOperator (G.minusPostcomposition π) c
  map_add' c d := by
    ext Y e
    simp [wedgeOperator_apply, Finset.sum_add_distrib]
  map_smul' t c := by
    ext Y e
    simp [wedgeOperator_apply, Finset.smul_sum, smul_comm t]

theorem dolbeaultDifferential_apply (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (q : ℕ)
    (c : G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V)) (Y : Fin (q + 1) → G.minus) (e : E) :
    G.dolbeaultDifferential π q c Y e =
      ∑ j : Fin (q + 1), ((-1 : ℤ) ^ (j : ℕ)) • π (Y j : L) (c (Fin.removeNth j Y) e) := by
  simp [dolbeaultDifferential, wedgeOperator_apply]

variable {ι : Type uι} [Fintype ι]

/-- `i ↦ (φ ↦ π(pr₊(aᵢ)) ∘ φ)`, endomorphisms of `Hom(E, V)`. -/
def plusPostcomposition (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (a : ι → L) (i : ι) :
    Module.End ℂ (E →ₗ[ℂ] V) :=
  LinearMap.llcomp ℂ E V V (π (G.projPlus (a i)))

/-- **The Casimir homotopy** `(hc)(Y₁, …, Y_q)(e) = Σᵢ pr₊(aᵢ) · c(pr₋(bᵢ), Y₁, …, Y_q)(e)`, on
all alternating maps `(𝔭⁻)^(q+1) → Hom(E, V)`: the contraction `contractionOperator` along the
family `pr₋(bᵢ)` followed by `π(pr₊(aᵢ))`. For the Casimir tensor `Σᵢ aᵢ ⊗ bᵢ` of a
nondegenerate invariant form, `Σᵢ pr₊(aᵢ) ⊗ pr₋(bᵢ) = Σ_a X_a ⊗ Y^a` for dual bases `X_a` of
`𝔭⁺` and `Y^a` of `𝔭⁻`, and `h` is `(hc)(ω ⊗ e) = Σ_a X_a · c(Y^a ∧ ω ⊗ e)`. -/
def dolbeaultHomotopy (a b : ι → L) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (q : ℕ) :
    (G.minus [⋀^Fin (q + 1)]→ₗ[ℂ] (E →ₗ[ℂ] V)) →ₗ[ℂ]
      (G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V)) where
  toFun c := contractionOperator (G.plusPostcomposition π a) (G.minusFamily b) c
  map_add' c d := by
    ext Y e
    simp [contractionOperator_apply, Finset.sum_add_distrib]
  map_smul' t c := by
    ext Y e
    simp [contractionOperator_apply, Finset.smul_sum]

theorem dolbeaultHomotopy_apply (a b : ι → L) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (q : ℕ)
    (c : G.minus [⋀^Fin (q + 1)]→ₗ[ℂ] (E →ₗ[ℂ] V)) (Y : Fin q → G.minus) (e : E) :
    G.dolbeaultHomotopy a b π q c Y e =
      ∑ i, π (G.projPlus (a i)) (c (Fin.cons (G.minusFamily b i) Y) e) := by
  simp [dolbeaultHomotopy, contractionOperator_apply, plusPostcomposition]

/-! ## Cohomology and index -/

/-- The cocycles of degree `q`: cochains with `d̄c = 0`. -/
def dolbeaultCocycles (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (σK : Representation ℂ K E) (σ : P.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E) (q : ℕ) :
    Submodule ℂ (G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V)) :=
  G.dolbeaultCochains ρ π σK σ q ⊓ LinearMap.ker (G.dolbeaultDifferential (E := E) π q)

/-- The coboundaries of degree `q`, as a submodule of the cocycles: `0` in degree `0`, and in
degree `q + 1` the cocycles `d̄c` with `c` a cochain of degree `q`. -/
def dolbeaultCoboundaries (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (σK : Representation ℂ K E) (σ : P.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E) :
    (q : ℕ) → Submodule ℂ (G.dolbeaultCocycles ρ π σK σ q)
  | 0 => ⊥
  | q + 1 =>
    { carrier := {z | ∃ c ∈ G.dolbeaultCochains ρ π σK σ q,
        G.dolbeaultDifferential π q c = (z : G.minus [⋀^Fin (q + 1)]→ₗ[ℂ] (E →ₗ[ℂ] V))}
      zero_mem' := ⟨0, Submodule.zero_mem _, by simp⟩
      add_mem' := by
        rintro z w ⟨c, hc, hz⟩ ⟨d, hd, hw⟩
        exact ⟨c + d, Submodule.add_mem _ hc hd, by simp [hz, hw]⟩
      smul_mem' := by
        rintro t z ⟨c, hc, hz⟩
        exact ⟨t • c, Submodule.smul_mem _ t hc, by simp [hz]⟩ }

instance dolbeaultCocyclesAddCommGroup (ρ : Representation ℂ K V)
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (σK : Representation ℂ K E)
    (σ : P.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E) (q : ℕ) :
    AddCommGroup (G.dolbeaultCocycles ρ π σK σ q) :=
  Submodule.addCommGroup _

/-- The quotient of the cocycles of degree `q` by the coboundaries. When `d̄` maps cochains to
cochains (for instance under `ρ(k) π(Y) = π(Ad(k) Y) ρ(k)`) and `d̄ ∘ d̄ = 0`, it is the
cohomology `H^q` of the Dolbeault complex `C^•(V; E)`. -/
abbrev dolbeaultCohomology (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (σK : Representation ℂ K E) (σ : P.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E) (q : ℕ) : Type _ :=
  G.dolbeaultCocycles ρ π σK σ q ⧸ G.dolbeaultCoboundaries ρ π σK σ q

/-- **The Dolbeault index** `I(V; E) = Σ_{q = 0}^{dim 𝔭⁻} (−1)^q dim C^q(V; E)`. It is the
index of the complex when `𝔭⁻` and every `C^q(V; E)` are finite-dimensional; otherwise
`Module.finrank` gives `0` for the infinite-dimensional terms. -/
def dolbeaultIndex (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (σK : Representation ℂ K E) (σ : P.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E) : ℤ :=
  ∑ q ∈ Finset.range (Module.finrank ℂ G.minus + 1),
    (-1) ^ q * (Module.finrank ℂ (G.dolbeaultCochains ρ π σK σ q) : ℤ)

end HermitianGrading

end Langlands.Archimedean
