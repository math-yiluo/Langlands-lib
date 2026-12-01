import Langlands.AlgebraicGeometry.Modules.PowerContractionKoszul
import Langlands.AlgebraicGeometry.Modules.DerivedSectionsLinear
import Langlands.LinearAlgebra.ShiftedPencilVanishing

/-!
# Pencils of contractions on first cohomology

Let `X` be a scheme over a field `K` (`f : X ⟶ Spec K`), `P` a module sheaf with frames around
every point, and `Vₖ = H¹(X, Pᵏ)`. A map `g : Pᵃ ⟶ 𝒪_X` induces `K`-linear maps
`contractH1 f g n m : Vₙ → Vₘ` for `n = a + m`. This file combines the Koszul injectivity of
the module `PowerContractionKoszul` with the pencil lemma `ShiftedPencil.eventually_subsingleton`.
Both results below assume that `K` is algebraically closed and that every `Vₖ` is
finite-dimensional over `K`:

- `eventually_injective_contractH1`: if `Γ(X, Pᵏ) = 0` for `k > 0`, the stalks are factorial,
  and `g₀` and every member `g₁ - c • g₀` of a pencil of maps `Pᵃ ⟶ 𝒪_X` with `a > 0` have
  local coefficients relatively prime to those of `h`, then the contraction by `h` on `H¹` is
  injective in high degrees.
- `eventually_subsingleton_H1`: if `h₀, h₁ : Pᵇ ⟶ 𝒪_X` with `b > 0`, and the contractions by
  `h₀` and by every `h₁ - c • h₀` are injective on `H¹` in high degrees, then `H¹(X, Pᵏ) = 0`
  for large `k`.

Algebraic closedness is needed in the second result: for a complex elliptic curve viewed over
`ℝ` with `P = 𝒪_X`, the maps `h₀ = 1` and `h₁ = i` in degree one give injective contractions
`h₀` and `h₁ - c • h₀` for every real `c`, while every `Vₖ = H¹(X, 𝒪_X)` is nonzero.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.Modules.DerivedSections

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Modules.PowerContraction

variable {X : Scheme.{u}} {P : X.Modules} {K : Type u} [Field K]
  (f : X ⟶ Spec (CommRingCat.of K))

/-- The local coefficients of `g` and `g'` are relatively prime at every point of the domain
of every frame. -/
def CoeffRelPrime {a b : ℕ} (g : tensorPow P a ⟶ structureSheaf X)
    (g' : tensorPow P b ⟶ structureSheaf X) : Prop :=
  ∀ (W : X.Opens) (e : Γ(P, W)), Scheme.Modules.IsFrameOn e W → ∀ (x : X) (hx : x ∈ W),
    IsRelPrime (X.presheaf.germ W x hx (coeff g e)) (X.presheaf.germ W x hx (coeff g' e))

/-- The `K`-linear map induced on `H¹` by the contraction `contractTo g n m h`. -/
def contractH1 {a : ℕ} (g : tensorPow P a ⟶ structureSheaf X) (n m : ℕ) (h : n = a + m) :
    (relativeCohomology f 1).obj (tensorPow P n) →ₗ[K]
      (relativeCohomology f 1).obj (tensorPow P m) :=
  ((relativeCohomology f 1).map (contractTo g n m h)).hom

variable (hP : ∀ x : X, ∃ (W : X.Opens) (e : Γ(P, W)), x ∈ W ∧ Scheme.Modules.IsFrameOn e W)

include hP in
/-- Contractions by two maps commute on `H¹`. -/
lemma contractH1_comm {a b : ℕ} (g : tensorPow P a ⟶ structureSheaf X)
    (g' : tensorPow P b ⟶ structureSheaf X) (n m m' p : ℕ) (h₁ : n = a + m) (h₂ : m = b + p)
    (h₃ : n = b + m') (h₄ : m' = a + p) (x : (relativeCohomology f 1).obj (tensorPow P n)) :
    contractH1 f g' m p h₂ (contractH1 f g n m h₁ x) =
      contractH1 f g m' p h₄ (contractH1 f g' n m' h₃ x) := by
  have h := congrArg (fun φ => (relativeCohomology f 1).map φ)
    (contractTo_comm hP g g' n m m' p h₁ h₂ h₃ h₄)
  simp only [Functor.map_comp] at h
  exact congrArg (fun φ => φ.hom x) h

include hP in
/-- Contraction on `H¹` is linear in the contracting map. -/
lemma contractH1_sub_smul {a : ℕ} (g g' : tensorPow P a ⟶ structureSheaf X) (c : K)
    (n m : ℕ) (h : n = a + m) :
    contractH1 f (g - scalarHom (scalarsFromBase f c) g') n m h =
      contractH1 f g n m h - c • contractH1 f g' n m h := by
  have hsub : ∀ φ ψ : tensorPow P n ⟶ tensorPow P m,
      (relativeCohomology f 1).map (φ - ψ) =
        (relativeCohomology f 1).map φ - (relativeCohomology f 1).map ψ := fun φ ψ => by
    exact (relativeCohomologyHomLinearMap f 1).map_sub φ ψ
  simp only [contractH1]
  rw [contractTo_sub_smul hP, hsub, relativeCohomology_map_scalarHom,
    ModuleCat.hom_sub, ModuleCat.hom_smul]

variable (hUFD : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
  (hH0 : ∀ k : ℕ, 0 < k → IsZero ((relativeGlobalSections f).obj (tensorPow P k)))

include hP hUFD hH0 in
/-- **Koszul injectivity on `H¹`**, in terms of `contractH1`: for `k > 0`, a class killed by
contractions with two maps whose local coefficients are relatively prime is zero. -/
lemma eq_zero_of_contractH1 {a b : ℕ} (G : tensorPow P a ⟶ structureSheaf X)
    (h : tensorPow P b ⟶ structureSheaf X) (hGh : CoeffRelPrime G h) {k n m₁ m₂ : ℕ}
    (hk : 0 < k) (h₁ : n = a + m₁) (h₂ : m₁ = b + k) (h₃ : n = b + m₂) (h₄ : m₂ = a + k)
    (x : (relativeCohomology f 1).obj (tensorPow P n)) (hx₁ : contractH1 f G n m₁ h₁ x = 0)
    (hx₂ : contractH1 f h n m₂ h₃ x = 0) : x = 0 :=
  relativeCohomology_one_eq_zero_of_contract G h h₁ h₂ h₃ h₄ hP hUFD hGh f (hH0 k hk) x hx₁ hx₂

include hP hUFD hH0 in
/-- **Injectivity of a contraction on `H¹` in high degrees.** Let `K` be algebraically closed,
let `P` have frames around every point, let the stalks of `X` be factorial, and assume
`Γ(X, Pᵏ) = 0` for `k > 0` and that every `H¹(X, Pᵏ)` is finite-dimensional over `K`. Let
`h : Pᵇ ⟶ 𝒪_X` and let `g₀, g₁ : Pᵃ ⟶ 𝒪_X` with `a > 0` be such that `g₀` and every
`g₁ - c • g₀` (`c ∈ K`) have local coefficients relatively prime to those of `h`. Then the
contraction by `h`, `H¹(X, P^(k+b)) → H¹(X, Pᵏ)`, is injective for all large `k`. -/
theorem eventually_injective_contractH1 [IsAlgClosed K]
    [∀ k, FiniteDimensional K ((relativeCohomology f 1).obj (tensorPow P k))]
    {a b : ℕ} (ha : 0 < a) (g₀ g₁ : tensorPow P a ⟶ structureSheaf X)
    (h : tensorPow P b ⟶ structureSheaf X) (hg₀ : CoeffRelPrime g₀ h)
    (hg₁ : ∀ c : K, CoeffRelPrime (g₁ - scalarHom (scalarsFromBase f c) g₀) h) :
    ∃ k₀, ∀ k, k₀ ≤ k → Function.Injective (contractH1 f h (k + b) k (Nat.add_comm k b)) := by
  have hidx : ∀ k, k + a + b = a + (k + b) := fun k => by omega
  -- the kernels of the contraction by `h`
  let U : (k : ℕ) → Submodule K ((relativeCohomology f 1).obj (tensorPow P (k + b))) :=
    fun k => LinearMap.ker (contractH1 f h (k + b) k (Nat.add_comm k b))
  let μ : (tensorPow P a ⟶ structureSheaf X) → ∀ k,
      (relativeCohomology f 1).obj (tensorPow P (k + a + b)) →ₗ[K]
        (relativeCohomology f 1).obj (tensorPow P (k + b)) :=
    fun G k => contractH1 f G (k + a + b) (k + b) (hidx k)
  have hstab : ∀ G k, ∀ x ∈ U (k + a), μ G k x ∈ U k := by
    intro G k x hx
    simp only [U, μ, LinearMap.mem_ker] at hx ⊢
    rw [contractH1_comm f hP G h (k + a + b) (k + b) (k + a) k (hidx k) (Nat.add_comm k b)
      (by omega) (by omega) x, hx, map_zero]
  -- the kernel property used for both `A` and the pencil
  have hker : ∀ G : tensorPow P a ⟶ structureSheaf X, CoeffRelPrime G h → ∀ k, 0 < k →
      ∀ x ∈ U (k + a), μ G k x = 0 → x = 0 := by
    intro G hG k hk x hx hx₁
    exact eq_zero_of_contractH1 f hP hUFD hH0 G h hG hk (hidx k) (Nat.add_comm k b)
      (by omega) (by omega) x hx₁ hx
  let A : ∀ k, U (k + a) →ₗ[K] U k := fun k => (μ g₀ k).restrict (hstab g₀ k)
  let B : ∀ k, U (k + a) →ₗ[K] U k := fun k => (μ g₁ k).restrict (hstab g₁ k)
  have hcomm : ∀ k, (A k).comp (B (k + a)) = (B k).comp (A (k + a)) := by
    intro k
    ext x
    exact contractH1_comm f hP g₁ g₀ (k + a + a + b) (k + a + b) (k + a + b) (k + b)
      (by omega) (by omega) (by omega) (by omega) x.1
  have hA : ∃ k₀, ∀ k, k₀ ≤ k → Function.Injective (A k) := by
    refine ⟨1, fun k hk => (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_⟩
    exact hker g₀ hg₀ k hk x.1 x.2 (congrArg Subtype.val hx)
  have hB : ∀ c : K, ∃ k₁, ∀ k, k₁ ≤ k → Function.Injective (B k - c • A k) := by
    intro c
    refine ⟨1, fun k hk => (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_⟩
    refine hker _ (hg₁ c) k hk x.1 x.2 ?_
    have h1 := congrArg Subtype.val hx
    simp only [μ]
    rw [contractH1_sub_smul f hP]
    exact h1
  obtain ⟨k₂, hk₂⟩ := Langlands.LinearAlgebra.ShiftedPencil.eventually_subsingleton
    (U := fun k => U k) ha A B hcomm hA hB
  refine ⟨k₂, fun k hk => ?_⟩
  have := hk₂ k hk
  exact LinearMap.ker_eq_bot.1 (Submodule.eq_bot_of_subsingleton)

include hP in
/-- **Vanishing of `H¹` in high degrees from two injective contractions.** Let `K` be
algebraically closed, let `P` have frames around every point, and assume that every
`H¹(X, Pᵏ)` is finite-dimensional over `K`. If the contraction by `h₀ : Pᵇ ⟶ 𝒪_X` (`b > 0`)
and the contractions by all members `h₁ - c • h₀` of a pencil are injective on `H¹` in high
degrees, then `H¹(X, Pᵏ) = 0` for all large `k`. -/
theorem eventually_subsingleton_H1 [IsAlgClosed K]
    [∀ k, FiniteDimensional K ((relativeCohomology f 1).obj (tensorPow P k))]
    {b : ℕ} (hb : 0 < b) (h₀ h₁ : tensorPow P b ⟶ structureSheaf X)
    (hinj₀ : ∃ k₀, ∀ k, k₀ ≤ k →
      Function.Injective (contractH1 f h₀ (k + b) k (Nat.add_comm k b)))
    (hinj₁ : ∀ c : K, ∃ k₀, ∀ k, k₀ ≤ k → Function.Injective
      (contractH1 f (h₁ - scalarHom (scalarsFromBase f c) h₀) (k + b) k (Nat.add_comm k b))) :
    ∃ k₂, ∀ k, k₂ ≤ k → Subsingleton ((relativeCohomology f 1).obj (tensorPow P k)) := by
  refine Langlands.LinearAlgebra.ShiftedPencil.eventually_subsingleton
    (U := fun k => (relativeCohomology f 1).obj (tensorPow P k)) hb
    (fun k => contractH1 f h₀ (k + b) k (Nat.add_comm k b))
    (fun k => contractH1 f h₁ (k + b) k (Nat.add_comm k b)) ?_ hinj₀ ?_
  · intro k
    ext x
    exact contractH1_comm f hP h₁ h₀ (k + b + b) (k + b) (k + b) k
      (by omega) (by omega) (by omega) (by omega) x
  · intro c
    obtain ⟨k₀, hk₀⟩ := hinj₁ c
    refine ⟨k₀, fun k hk => ?_⟩
    have := hk₀ k hk
    rwa [contractH1_sub_smul f hP] at this

end Langlands.AlgebraicGeometry.Modules.PowerContraction
