# Point derivations and generators of a maximal ideal modulo its square

The module `Langlands.CommutativeAlgebra.DerivationCotangentGenerators` relates point
derivations at a `k`-point of an algebra to the cotangent space at that point. All
declarations are in the namespace `Langlands.CommutativeAlgebra`.

Throughout, `k` is a field, `R` is a commutative `k`-algebra and `χ : R →ₐ[k] k` is a `k`-point
with kernel `m`. A *point derivation* at `χ` is a `k`-linear map `δ : R → k` with
`δ (a * b) = χ a * δ b + χ b * δ a` for all `a, b`.

## Main results

```lean
theorem ker_le_span_sup_sq_of_derivation (χ : R →ₐ[k] k) {ι : Type*} (p : ι → R)
    (hp0 : ∀ i, χ (p i) = 0)
    (hδ : ∀ δ : R →ₗ[k] k, (∀ a b, δ (a * b) = χ a * δ b + χ b * δ a) →
      (∀ i, δ (p i) = 0) → δ = 0) :
    RingHom.ker χ ≤ Ideal.span (Set.range p) ⊔ RingHom.ker χ ^ 2

theorem eq_zero_of_comp_eq_zero {A S : Type*} [CommRing A] [Algebra k A] [CommRing S]
    [Algebra k S] (χ : S →ₐ[k] k) (f : A →ₐ[k] S)
    (hf : ∀ x : S, ∃ a b : A, f b * x = f a ∧ χ (f b) ≠ 0)
    (δ : S →ₗ[k] k) (hleib : ∀ a b, δ (a * b) = χ a * δ b + χ b * δ a)
    (hδf : ∀ a, δ (f a) = 0) : δ = 0

theorem exists_dual_pair_of_ker {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {ι : Type*} (f : ι → Module.Dual k V) (K : Submodule k V)
    (hK : ∀ i, ∀ v ∈ K, f i v = 0) (hker : ∀ v, (∀ i, f i v = 0) → v ∈ K) :
    ∃ (r : ℕ) (j : Fin r → ι) (D : Fin r → V), Module.finrank k K + r = Module.finrank k V ∧
      (∀ a b, f (j b) (D a) = if a = b then 1 else 0) ∧
      ∀ v, (∀ b, f (j b) v = 0) → v ∈ K
```

The first theorem says: if elements `p_i ∈ m` are such that every point derivation vanishing on
all `p_i` is zero, then the `p_i` generate `m` modulo `m²`. No finiteness hypothesis on `R` or
on the family is needed.

The second theorem says that a point derivation of `S` vanishing on the image of an algebra map
`f : A → S` is zero, provided every `x ∈ S` satisfies `f b * x = f a` for some `a, b ∈ A` with
`χ (f b) ≠ 0`. This hypothesis holds for a quotient of a localization `A_g` at a point where `g`
does not vanish: write `x` as the class of `a / g^j` and take `b = g^j`.

Together they reduce the cotangent condition `m ⊆ span p + m²` on such a quotient of a
localization of `A` to a statement about point derivations of `A`.

The third theorem is linear algebra. Let `f_i` be linear functionals on a finite-dimensional
vector space `V` that all vanish on a subspace `K` and whose common kernel is contained in `K`
(so the common kernel is exactly `K`). Then `r = dim V - dim K` of them, `f_{j_1}, …, f_{j_r}`,
still cut out `K`, and there are vectors `D_1, …, D_r` with `f_{j_b} (D_a) = 1` if `a = b` and
`0` otherwise. The intended use takes `V` to be the point derivations of an algebra, `K` the
derivations coming from a submanifold, and `f_i` the evaluations at elements of an ideal; the
matrix `(f_{j_b} (D_a))` is then the identity matrix, which is invertible as a Jacobian
criterion requires.

## Proofs

*First theorem.* Suppose some `q ∈ m` lies outside `J = span p + m²`. The quotient of `R` by `J`,
viewed as a `k`-vector space, is free, hence projective. So Mathlib's
`Submodule.exists_dual_map_eq_bot_of_notMem` gives a `k`-linear functional `φ` on `R` vanishing
on `J` with `φ q ≠ 0`. Put `δ a = φ (a - χ a)`, where `χ a` is viewed in `R` through the algebra
map. Expanding

`a b - χ(a) χ(b) = (a - χ a)(b - χ b) + χ(a) (b - χ b) + χ(b) (a - χ a)`,

the first term lies in `m² ⊆ J`, so `δ` is a point derivation. It vanishes on each `p_i`, since
`χ (p_i) = 0` and `p_i ∈ J`. But `δ q = φ q ≠ 0` because `χ q = 0`. This contradicts the
hypothesis.

*Second theorem.* For `x` with `f b * x = f a`, the Leibniz rule gives
`0 = δ (f a) = χ (f b) * δ x + χ x * δ (f b) = χ (f b) * δ x`, and `χ (f b) ≠ 0`.

*Third theorem.* Mathlib's `exists_linearIndependent` gives a linearly independent subset `t`
of the range of `f` spanning the same subspace; `t` is finite since `V` is finite-dimensional.
Enumerate it as `g_b = f (j b)` for `b : Fin r`, with `r` the cardinality of `t`. Every `f_i` is
a linear combination of the `g_b`, so a vector killed by all `g_b` is killed by all `f_i` and
lies in `K`. The joint evaluation `Φ = (g_b)_b : V → k^r` is surjective: by
`LinearMap.dualMap_injective_iff` it suffices that the dual map is injective, and a functional
`c` on `k^r` with `c ∘ Φ = 0` gives the relation `∑_b c(e_b) g_b = 0`, so all `c(e_b)` vanish by
linear independence and `c = 0`. Choose `D_a` with `Φ (D_a) = e_a`. The kernel of `Φ` is `K`
(one inclusion is the previous step, the other is the hypothesis that each `f_i` vanishes on
`K`), so rank-nullity gives `dim K + r = dim V`.
