import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.RepresentationTheory.Basic
import Langlands.Representation.FiniteVectors
import Langlands.Representation.Unitary.Basic
import Langlands.Representation.Archimedean.RelativeLieCohomology

/-!
# Pairs `(𝔤, K)`, `(𝔤, K)`-modules and their relative cohomology

A pair `(𝔤, K)` (Knapp–Vogan 1995, (1.64), printed p. 67) consists of a finite-dimensional
complex Lie algebra `𝔤`, a compact Lie group `K` whose complexified Lie algebra `𝔨` is a
subalgebra of `𝔤`, and an action `Ad` of `K` on `𝔤` by Lie algebra automorphisms extending the
adjoint action of `K`, whose differential is the adjoint action of `𝔨`. The structure
`HarishChandraPair K L` records such data for an abstract group `K`, not required to be
compact: the subalgebra `𝔨`, a subset `𝔤₀` of `𝔤` (the real form, used for unitarity), the
action `Ad`, and a relation saying which curves in `K` through `1` have which tangent vector in
`𝔤`. For a reductive group whose centre has a split part, such as a group of unitary
similitudes, the group `K_∞` of a Shimura datum contains the real points of the centre and is
not compact.

A group has no Lie group structure by itself, so the structure does not force these data to
come from a Lie group. The predicate `HarishChandraPair.IsCompatible` lists formal properties
that the data have when they do, with `𝔤` finite-dimensional, `Ad` continuous and the full
genuine tangent relation: `𝔤₀` is a real form of `𝔤` stable under `Ad`, the tangent
vectors lie in `𝔨 ∩ 𝔤₀` and span `𝔨`, conjugating a curve applies `Ad` to its tangent vector,
and the differential of `Ad` along a curve is the bracket with its tangent vector. These
properties are necessary but not sufficient: they do not make the supplied tangent relation
the genuine one (`HarishChandraPair.md` gives an example on the circle group).

The definitions `IsGKModule`, `IsUnitarizable` and `cohomology` are stated for arbitrary pair
data. They have their classical meanings for *geometric* data: `𝔤` is finite-dimensional, with
its canonical topology; `K` is a Lie group with its Lie group topology; an injective map of
real Lie algebras from the Lie algebra of `K` into `𝔤₀` is given whose complex span is `𝔨`,
so that `𝔨` is the complexification of the whole Lie algebra of `K`; `𝔤₀` is a real form of
`𝔤` stable under `Ad`; `Ad` is continuous, extends the adjoint action of `K` and has
differential `X ↦ [X, -]` on `𝔨`; every curve `γ` with `IsTangent γ X` is differentiable at
`0` with `γ(0) = 1` and with genuine tangent vector `X`; and these tangent vectors span `𝔨`.
For geometric data with `K` compact, `IsGKModule` gives the `(𝔤, K)`-modules of Knapp–Vogan,
(1.86), printed p. 75 (every vector is `K`-finite, the differential of the `K`-action is the
`𝔤`-action on `𝔨`, and `k π(X) k⁻¹ = π(Ad(k) X)`; the derivative is taken along tangent curves
through matrix coefficients, as in the Library's `IsSpecialUnitaryGKModule`), `IsUnitarizable`
gives infinitesimal unitarity (Knapp–Vogan, (0.5), printed p. 6), and `cohomology` gives the
relative cohomology `H^q(𝔤, K; V)` computed by `Hom_K(Λ^q(𝔤/𝔨), V)`. When `𝔨` has an
`Ad(K)`-stable complement `𝔭` in `𝔤`, this complex is the complex `Hom_K(Λ^q 𝔭, V)` of
Knapp–Vogan, (2.127a), printed p. 165; such a complement exists when `K` is compact, `𝔤` is
finite-dimensional and `Ad` is continuous, by averaging a projection onto `𝔨` over `K`. The
cochains are the relative cochains `relativeCochains` of `(𝔤, 𝔨)` that are moreover
`K`-equivariant; `differential_apply_ad` shows that the Chevalley–Eilenberg differential
preserves `K`-equivariance when `k π(X) k⁻¹ = π(Ad(k) X)`. See `HarishChandraPair.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe uK uL uV uW

/-- The data of a pair `(𝔤, K)` (Knapp–Vogan 1995, (1.64)), for an abstract group `K` not
required to be compact: a complex Lie algebra `L = 𝔤`, a Lie subalgebra `𝔨` (the complexified
Lie algebra of `K`), a subset `𝔤₀ ⊆ 𝔤` (the Lie algebra of the real group), an action `Ad` of
`K` on `𝔤` by Lie algebra automorphisms preserving `𝔨`, and the relation `IsTangent γ X`: the
curve `γ : ℝ → K` passes through `1` at `0` and has tangent vector `X ∈ 𝔤` there. The tangent
relation stands for the Lie group structure of `K`, and the fields do not constrain it or `𝔤₀`.
`IsCompatible` lists formal properties that hold when the data come from a Lie group, with `𝔤`
finite-dimensional. -/
structure HarishChandraPair (K : Type uK) [Group K] (L : Type uL) [LieRing L]
    [LieAlgebra ℂ L] where
  /-- The complexified Lie algebra `𝔨` of `K`. -/
  kAlgebra : LieSubalgebra ℂ L
  /-- The real form `𝔤₀` of `𝔤`, the Lie algebra of the real group. -/
  realForm : Set L
  /-- The action `Ad` of `K` on `𝔤`. -/
  ad : Representation ℂ K L
  /-- `Ad(k)` is a Lie algebra automorphism. -/
  ad_lie : ∀ (k : K) (X Y : L), ad k ⁅X, Y⁆ = ⁅ad k X, ad k Y⁆
  /-- `Ad(k)` preserves `𝔨`. -/
  ad_mem_kAlgebra : ∀ (k : K) (X : L), X ∈ kAlgebra → ad k X ∈ kAlgebra
  /-- `IsTangent γ X`: the curve `γ` in `K` passes through `1` at `0` with tangent vector `X`. -/
  IsTangent : (ℝ → K) → L → Prop

namespace HarishChandraPair

variable {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
  (P : HarishChandraPair K L)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-! ## Compatible pair data -/

/-- The pair data `P` are compatible: formal conditions on `𝔤₀`, `Ad` and the tangent relation
that hold when `𝔤` is finite-dimensional, `K` is a Lie group with complexified Lie algebra `𝔨`,
`𝔤₀` is a real form of `𝔤` containing the Lie algebra of `K` and stable under `Ad`, `Ad` is
continuous with the properties (ii) and (iii) of Knapp–Vogan 1995, (1.64), and `IsTangent γ X`
says that `γ` is a curve in `K` differentiable at `0` with `γ(0) = 1` and `γ'(0) = X` (for every
such curve). Without finite dimension the condition `hasDerivAt_ad` can fail even for a smooth
`Ad`, since it tests every linear functional, continuous or not. The conditions are necessary,
not sufficient: they do not say that `IsTangent` is the genuine tangent relation of a Lie group
structure on `K` (see `HarishChandraPair.md`).

* `𝔤₀` is a real Lie subalgebra of `𝔤` whose complexification is `𝔤`: it contains `0`, is
  closed under sums, real multiples and brackets, spans `𝔤` over `ℂ`, and `X, i X ∈ 𝔤₀` only
  for `X = 0`; and every `Ad(k)` preserves `𝔤₀`.
* A tangent curve passes through `1` at `0`, its tangent vector lies in `𝔨 ∩ 𝔤₀`, and the
  tangent vectors span `𝔨` over `ℂ`.
* `Ad` extends the adjoint action of `K` on its Lie algebra: if `γ` has tangent vector `X`,
  then `t ↦ k γ(t) k⁻¹` has tangent vector `Ad(k) X`.
* The differential of `Ad` is the adjoint action of `𝔨`: if `γ` has tangent vector `X`, then
  for every `Y ∈ 𝔤` and every linear functional `ℓ` on `𝔤`, the function `t ↦ ℓ(Ad(γ(t)) Y)`
  has derivative `ℓ([X, Y])` at `0`. -/
structure IsCompatible : Prop where
  /-- `0 ∈ 𝔤₀`. -/
  zero_mem_realForm : (0 : L) ∈ P.realForm
  /-- `𝔤₀` is closed under sums. -/
  add_mem_realForm : ∀ X ∈ P.realForm, ∀ Y ∈ P.realForm, X + Y ∈ P.realForm
  /-- `𝔤₀` is closed under real multiples. -/
  smul_mem_realForm : ∀ (r : ℝ), ∀ X ∈ P.realForm, (r : ℂ) • X ∈ P.realForm
  /-- `𝔤₀` is closed under brackets. -/
  lie_mem_realForm : ∀ X ∈ P.realForm, ∀ Y ∈ P.realForm, ⁅X, Y⁆ ∈ P.realForm
  /-- `𝔤₀` spans `𝔤` over `ℂ`. -/
  span_realForm : Submodule.span ℂ P.realForm = ⊤
  /-- `𝔤₀ ∩ i 𝔤₀ = 0`. -/
  eq_zero_of_I_smul_mem_realForm :
    ∀ X ∈ P.realForm, Complex.I • X ∈ P.realForm → X = 0
  /-- `Ad(k)` preserves `𝔤₀`. -/
  ad_mem_realForm : ∀ (k : K), ∀ X ∈ P.realForm, P.ad k X ∈ P.realForm
  /-- A tangent curve passes through `1` at `0`. -/
  tangent_zero : ∀ (γ : ℝ → K) (X : L), P.IsTangent γ X → γ 0 = 1
  /-- Tangent vectors lie in `𝔨`. -/
  tangent_mem_kAlgebra : ∀ (γ : ℝ → K) (X : L), P.IsTangent γ X → X ∈ P.kAlgebra
  /-- Tangent vectors lie in `𝔤₀`. -/
  tangent_mem_realForm : ∀ (γ : ℝ → K) (X : L), P.IsTangent γ X → X ∈ P.realForm
  /-- The tangent vectors span `𝔨` over `ℂ`. -/
  kAlgebra_le_span_tangent :
    ∀ X ∈ P.kAlgebra, X ∈ Submodule.span ℂ {Y : L | ∃ γ : ℝ → K, P.IsTangent γ Y}
  /-- Conjugating a tangent curve by `k` applies `Ad(k)` to its tangent vector. -/
  tangent_conj : ∀ (γ : ℝ → K) (X : L), P.IsTangent γ X →
    ∀ k : K, P.IsTangent (fun t => k * γ t * k⁻¹) (P.ad k X)
  /-- The differential of `Ad` along a tangent curve is the bracket with its tangent vector. -/
  hasDerivAt_ad : ∀ (γ : ℝ → K) (X : L), P.IsTangent γ X → ∀ (Y : L) (ℓ : L →ₗ[ℂ] ℂ),
    HasDerivAt (fun t => ℓ (P.ad (γ t) Y)) (ℓ ⁅X, Y⁆) 0

/-- For compatible pair data, `𝔨` is the complex span of the tangent vectors. -/
theorem IsCompatible.span_tangent (h : P.IsCompatible) :
    Submodule.span ℂ {Y : L | ∃ γ : ℝ → K, P.IsTangent γ Y} = P.kAlgebra.toSubmodule := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun X hX => h.kAlgebra_le_span_tangent X hX
  rintro Y ⟨γ, hγ⟩
  exact h.tangent_mem_kAlgebra γ Y hγ

/-! ## `(𝔤, K)`-modules -/

/-- `(ρ, π)` satisfies the conditions of a `(𝔤, K)`-module for the pair data `P`
(Knapp–Vogan 1995, (1.86); Getz–Hahn 2024, Definition 4.4.6), in the locally `K`-finite form of
the Library's `IsSpecialUnitaryGKModule`: every vector is `K`-finite (its orbit spans a
finite-dimensional subspace); for every vector `v` and every linear functional `ℓ`,
`k ↦ ℓ(ρ(k) v)` is continuous; along every curve `γ` in `K` through `1` with tangent vector
`X`, the function `t ↦ ℓ(ρ(γ(t)) v)` has derivative `ℓ(π(X) v)` at `0`; and
`ρ(k) π(X) = π(Ad(k) X) ρ(k)`. The derivative condition is tested only along the curves that
`P` relates to a tangent vector. For geometric data (`𝔤` finite-dimensional, `K` a Lie group
with its Lie group topology, `𝔨` the complexification of the whole Lie algebra of `K`, and the
supplied curves genuine with tangent vectors spanning `𝔨`; see `HarishChandraPair.md`), the
continuity condition makes the action on each finite-dimensional `K`-stable subspace smooth
and the derivative condition says that its differential is `π` on `𝔨`. `IsCompatible` alone
does not ensure this. -/
def IsGKModule [TopologicalSpace K] (ρ : Representation ℂ K V)
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  (∀ v : V, FiniteVectors.IsFiniteVector ρ v) ∧
  (∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ), Continuous fun k : K => ℓ (ρ k v)) ∧
  (∀ (γ : ℝ → K) (X : L), P.IsTangent γ X → ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ),
    HasDerivAt (fun t => ℓ (ρ (γ t) v)) (ℓ (π X v)) 0) ∧
  ∀ (k : K) (X : L) (v : V), ρ k (π X v) = π (P.ad k X) (ρ k v)

/-- `(ρ, π)` is unitarizable with respect to the pair data `P`: it admits a positive definite
Hermitian form invariant under `ρ(k)` for every `k ∈ K` and skew under `𝔤₀ = P.realForm`:
`⟨π(X) v, w⟩ + ⟨v, π(X) w⟩ = 0` for `X ∈ 𝔤₀`. When `𝔤₀` is a real form of `𝔤`, as for compatible
data (`IsCompatible`), this is infinitesimal unitarity (Knapp–Vogan 1995, (0.5)). -/
def IsUnitarizable (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  ∃ b : Langlands.InvariantPositiveForm ρ, ∀ X ∈ P.realForm,
    ∀ v w : V, b.inner (π X v) w + b.inner v (π X w) = 0

/-! ## The complex `Hom_K(Λ^q(𝔤/𝔨), V)` and its cohomology -/

/-- The `K`-equivariant alternating `q`-linear maps `f : 𝔤^q → V`:
`f(Ad(k) x₀, …, Ad(k) x_{q-1}) = ρ(k) f(x₀, …, x_{q-1})`. -/
def equivariantCochains (ρ : Representation ℂ K V) (q : ℕ) :
    Submodule ℂ (L [⋀^Fin q]→ₗ[ℂ] V) where
  carrier := {f | ∀ (k : K) (x : Fin q → L), f (fun i => P.ad k (x i)) = ρ k (f x)}
  zero_mem' := by
    intro k x
    simp
  add_mem' {f g} hf hg := by
    intro k x
    simp [hf k x, hg k x]
  smul_mem' c f hf := by
    intro k x
    simp [hf k x]

/-- The cochains `C^q(𝔤, K; V)`: the relative cochains of `(𝔤, 𝔨)` (alternating, vanishing
when one argument lies in `𝔨`, `𝔨`-equivariant) that are `K`-equivariant. The alternating maps
vanishing when one argument lies in `𝔨` and `K`-equivariant are `Hom_K(Λ^q(𝔤/𝔨), V)`. When `𝔨`
has an `Ad(K)`-stable complement `𝔭` (for example, `K` compact, `𝔤` finite-dimensional and `Ad`
continuous), restriction to `𝔭` identifies them with `Hom_K(Λ^q 𝔭, V)`, the cochains of
Knapp–Vogan 1995, (2.127a). For compatible pair
data with `𝔤` finite-dimensional and `(ρ, π)` satisfying `IsGKModule`, such a map is
`𝔨`-equivariant, by differentiation along tangent curves (see `HarishChandraPair.md`). -/
def cochains (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (q : ℕ) :
    Submodule ℂ (L [⋀^Fin q]→ₗ[ℂ] V) :=
  relativeCochains π P.kAlgebra q ⊓ P.equivariantCochains ρ q

/-- The Chevalley–Eilenberg differential preserves `K`-equivariance when
`ρ(k) π(X) = π(Ad(k) X) ρ(k)`: for a `K`-equivariant alternating map `f`,
`(d f)(Ad(k) x₀, …, Ad(k) x_q) = ρ(k) (d f)(x₀, …, x_q)`. -/
theorem differential_apply_ad {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hcov : ∀ (k : K) (X : L) (v : V), ρ k (π X v) = π (P.ad k X) (ρ k v))
    {q : ℕ} {f : L [⋀^Fin q]→ₗ[ℂ] V} (hf : f ∈ P.equivariantCochains ρ q) (k : K)
    (x : Fin (q + 1) → L) :
    chevalleyEilenbergDifferential π q f (fun i => P.ad k (x i)) =
      ρ k (chevalleyEilenbergDifferential π q f x) := by
  simp only [chevalleyEilenbergDifferential_apply, map_add, map_sum, map_zsmul]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hrem : Fin.removeNth j (fun i => P.ad k (x i)) =
        fun i => P.ad k (Fin.removeNth j x i) := rfl
    rw [hrem, hf k, hcov]
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hupd : Function.update (Fin.removeNth j fun i => P.ad k (x i)) i
        ⁅P.ad k (x i.castSucc), P.ad k (x j)⁆ =
        fun i' => P.ad k (Function.update (Fin.removeNth j x) i ⁅x i.castSucc, x j⁆ i') := by
      funext i'
      rw [← P.ad_lie]
      by_cases h : i' = i
      · subst h
        simp
      · simp [Function.update_of_ne h, Fin.removeNth]
    rw [hupd, hf k]

/-- The cocycles of degree `q`: cochains whose Chevalley–Eilenberg differential vanishes. -/
def cocycles (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (q : ℕ) :
    Submodule ℂ (L [⋀^Fin q]→ₗ[ℂ] V) :=
  P.cochains ρ π q ⊓ LinearMap.ker (chevalleyEilenbergDifferential π q)

/-- The coboundaries of degree `q`, as a submodule of the cocycles: none but `0` in degree
`0`, and in degree `q + 1` the cocycles that are the differential of a cochain of degree `q`. -/
def coboundaries (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) :
    (q : ℕ) → Submodule ℂ (P.cocycles ρ π q)
  | 0 => ⊥
  | q + 1 =>
    { carrier := {z | ∃ h ∈ P.cochains ρ π q,
        chevalleyEilenbergDifferential π q h = ⇑(z : L [⋀^Fin (q + 1)]→ₗ[ℂ] V)}
      zero_mem' := ⟨0, Submodule.zero_mem _, by simp⟩
      add_mem' := by
        rintro z w ⟨h, hh, hz⟩ ⟨h', hh', hw⟩
        exact ⟨h + h', Submodule.add_mem _ hh hh', by simp [hz, hw]⟩
      smul_mem' := by
        rintro c z ⟨h, hh, hz⟩
        exact ⟨c • h, Submodule.smul_mem _ c hh, by simp [hz]⟩ }

/-- The relative cohomology `H^q(𝔤, K; V)`: cocycles modulo coboundaries. When
`ρ(k) π(X) = π(Ad(k) X) ρ(k)`, the differential of a cochain is `K`-equivariant
(`differential_apply_ad`), and this is the cohomology of the complex of cochains. -/
abbrev cohomology (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (q : ℕ) :
    Type _ :=
  P.cocycles ρ π q ⧸ P.coboundaries ρ π q

variable {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- `H^q(𝔤, K; V ⊗ W)`: the group `K` acts on `V ⊗ W` by `ρ(k) ⊗ σK(k)` and `X ∈ 𝔤` by
`π(X) ⊗ 1 + 1 ⊗ σ(X)`. The definition takes any representations; it is the relative cohomology
of the tensor product when `(ρ, π)` and `(σK, σ)` are `(𝔤, K)`-modules. -/
abbrev tensorCohomology (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (σK : Representation ℂ K W) (σ : L →ₗ⁅ℂ⁆ Module.End ℂ W) (q : ℕ) : Type _ :=
  P.cohomology (ρ.tprod σK) (lieTensorRepresentation π σ) q

end HarishChandraPair

end Langlands.Archimedean
