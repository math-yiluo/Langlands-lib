import Langlands.Representation.RealReductive.ThetaStableCartanRootDecomposition
import Langlands.Representation.RealReductive.CartanRootCharacterContinuous
import Langlands.Representation.RealReductive.EllipticCartanZeroGroup
import Langlands.Representation.RealReductive.EllipticRhoCover
import Langlands.Representation.RealReductive.DiscreteSeriesCartanParameterReductionStatement

/-!
# The imaginary signature of a Weyl group element of an elliptic Cartan subalgebra

This module proves `EllipticCartanWeylSignStatement` (`ellipticCartanWeylSign`): if `⁰G` is
connected, `𝔥` is an elliptic Cartan subalgebra, `P` a positive system of its roots, `n ∈ ⁰G`
normalizes the Cartan subgroup with `Ad(n) 𝔥 ⊆ 𝔥`, and `P' = n · P`, then
`ε_I(P, P') = det(Ad(n)|_𝔥)`.

The proof is a determinant computation on `𝔤_ℂ = 𝔥_ℂ ⊕ N`, `N` the sum of the root spaces:

* `det_complexAdjoint_eq_one_of_mem_connectedComponentOfOne`: `det Ad(n) = 1` on `𝔤_ℂ`.
  `Ad(g)` preserves the nondegenerate form `T = complexTraceForm`, so `det(Ad g)² = 1`;
  `g ↦ det Ad(g)` is continuous and the identity component of `⁰G` is
  connected.
* `det_complexAdjoint_restrict_complexCartan`: on `𝔥_ℂ`, `Ad(n)` is the complexification of
  `Ad(n)|_𝔥`, with the same determinant.
* `det_adjoint_restrict_eq_neg_one_pow`: on `N`, in a basis of root vectors `e_α ∈ 𝔤_α`,
  `f_α ∈ 𝔤_{-α}` (`α ∈ P`) with `T(e_α, f_α) = 1`, the matrix of `Ad(n)` is monomial: `Ad(n)`
  maps `𝔤_β` onto `𝔤_{n·β}` (`map_cartanRootSpace_transport`), and the root spaces are lines
  (`finrank_cartanRootSpace_eq_one`). The underlying permutation of `P × Bool` has sign
  `(-1)^{#(n·P \ P)}` (`exists_perm_signedRoot`), and the product of the coefficients is `1`
  since `Ad(n)` preserves `T` (`prod_eq_one_of_pairing`). Hence
  `det(Ad(n)|_𝔥) = (-1)^{#(n·P \ P)}`.
* All roots of an elliptic Cartan subalgebra are imaginary
  (`IsEllipticCartan.isImaginaryCartanRoot`), so `ε_I(P, n·P) = (-1)^{#(n·P \ P)}`.

The computation does not use the structure of the Weyl group as a reflection group: it uses only
`Ad(n) 𝔥 ⊆ 𝔥`, the connectedness of `⁰G`, the θ-stability of `𝔥` and the one-dimensionality of
root spaces.
-/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-! ### Linear algebra -/

/-- **Determinant of a map preserving complementary subspaces**: `det f = det(f|p) · det(f|q)`. -/
theorem det_eq_det_restrict_mul_det_restrict {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (f : Module.End K V) {p q : Submodule K V}
    (hpq : IsCompl p q) (hp : ∀ x ∈ p, f x ∈ p) (hq : ∀ x ∈ q, f x ∈ q) :
    LinearMap.det f = LinearMap.det (f.restrict hp) * LinearMap.det (f.restrict hq) := by
  let e := Submodule.prodEquivOfIsCompl p q hpq
  have h : f = (e : (p × q) →ₗ[K] V) ∘ₗ LinearMap.prodMap (f.restrict hp) (f.restrict hq) ∘ₗ
      (e.symm : V →ₗ[K] (p × q)) := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    simp [e, Submodule.coe_prodEquivOfIsCompl']
  rw [← LinearMap.det_prodMap, ← LinearMap.det_conj _ e, ← h]

/-- **Determinant of a monomial matrix**: the matrix with entries `c i` at the positions
`(σ i, i)` and `0` elsewhere has determinant `sign σ · ∏ c i`. -/
theorem det_monomial {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]
    (σ : Equiv.Perm ι) (c : ι → K) :
    Matrix.det (Matrix.of fun j i => if σ i = j then c i else 0) =
      (Equiv.Perm.sign σ : K) * ∏ i, c i := by
  rw [Matrix.det_apply, Finset.sum_eq_single σ]
  · simp [Units.smul_def]
  · intro τ _ hτ
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ τ i :=
      Function.ne_iff.1 fun h => hτ (Equiv.ext fun i => (congrFun h i).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), smul_zero]
  · intro h
    exact absurd (Finset.mem_univ σ) h

/-- **Determinant of a map permuting the lines of an independent family**: if
`T (v i) = c i • v (π i)` for a linearly independent family `v`, the determinant of `T` on the
span of `v` is `sign π · ∏ c i`. -/
theorem det_restrict_span_of_apply_eq_smul {ι K V : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    [AddCommGroup V] [Module K V] (T : V →ₗ[K] V) {v : ι → V} (hv : LinearIndependent K v)
    (π : Equiv.Perm ι) (c : ι → K) (hT : ∀ i, T (v i) = c i • v (π i))
    (hN : ∀ x ∈ Submodule.span K (Set.range v), T x ∈ Submodule.span K (Set.range v)) :
    LinearMap.det (T.restrict hN) = (Equiv.Perm.sign π : K) * ∏ i, c i := by
  let b := Module.Basis.span hv
  rw [← LinearMap.det_toMatrix b, ← det_monomial π c]
  congr 1
  ext j i
  have hb : T.restrict hN (b i) = c i • b (π i) := by
    apply Subtype.ext
    simp [b, Module.Basis.span_apply, hT]
  rw [LinearMap.toMatrix_apply, hb, map_smul, b.repr_self]
  simp [Finsupp.single_apply]

/-- `sign (s × 1 ∘ (flips)) = ∏ sign(flips)`: the permutation `(α, b) ↦ (s α, e α b)` of
`P × Bool` has the sign of `(α, b) ↦ (α, e α b)`, since `s × id` has sign `sign(s)² = 1`. -/
theorem sign_prodCongrLeft_mul_prodCongrRight {P : Type*} [Fintype P] [DecidableEq P]
    (s : Equiv.Perm P) (e : P → Equiv.Perm Bool) :
    Equiv.Perm.sign ((Equiv.prodCongrLeft fun _ : Bool => s) * Equiv.prodCongrRight e) =
      ∏ α, Equiv.Perm.sign (e α) := by
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_prodCongrLeft, Equiv.Perm.sign_prodCongrRight,
    Fintype.prod_bool, Int.units_mul_self, one_mul]

/-- **Product of the coefficients of a form-preserving monomial map.** Let `T` preserve a
bilinear form `B`, with `T (v i) = c i • v (π i)` for a family `v` indexed by `P × Bool` such
that `B (v (α, b)) (v (α, !b)) = 1`, and `π` mapping each pair `{(α, true), (α, false)}` onto a
pair `{(β, b), (β, !b)}`. Then `∏ c i = 1`. -/
theorem prod_eq_one_of_pairing {P K V : Type*} [Fintype P] [Field K] [AddCommGroup V]
    [Module K V] (B : LinearMap.BilinForm K V) (T : V →ₗ[K] V)
    (hTB : ∀ x y, B (T x) (T y) = B x y) (v : P × Bool → V)
    (hv : ∀ i, B (v i) (v (i.1, !i.2)) = 1) (π : Equiv.Perm (P × Bool))
    (hπ : ∀ α, π (α, false) = ((π (α, true)).1, !(π (α, true)).2)) (c : P × Bool → K)
    (hT : ∀ i, T (v i) = c i • v (π i)) : ∏ i, c i = 1 := by
  rw [Fintype.prod_prod_type]
  refine Finset.prod_eq_one fun α _ => ?_
  rw [Fintype.prod_bool]
  have h1 : B (v (α, true)) (v (α, false)) = 1 := hv (α, true)
  have h := hTB (v (α, true)) (v (α, false))
  rw [hT, hT, hπ] at h
  simp only [map_smul, LinearMap.smul_apply, hv, h1, smul_eq_mul, mul_one] at h
  linear_combination h

/-- A vector of a line is a multiple of any nonzero vector of it. -/
theorem exists_eq_smul_of_finrank_eq_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {L : Submodule K V} (hL : Module.finrank K L = 1) {v X : V} (hv : v ∈ L) (hv0 : v ≠ 0)
    (hX : X ∈ L) : ∃ c : K, X = c • v := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, hv⟩ : L)
    (fun h => hv0 (congrArg Subtype.val h))).1 hL ⟨X, hX⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

namespace RealReductiveGroup

variable {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-! ### `det Ad(n) = 1` on `𝔤_ℂ` -/

/-- `Ad(g)` on `𝔤_ℂ` preserves the nondegenerate form `T`, so `det(Ad g)² = 1`. -/
theorem det_complexAdjoint_mul_self (g : G) :
    LinearMap.det (R.complexAdjoint g).toLinearEquiv.toLinearMap *
      LinearMap.det (R.complexAdjoint g).toLinearEquiv.toLinearMap = 1 :=
  det_mul_det_eq_one_of_pairing R.complexTraceForm
    (fun v hv => eq_zero_of_complexTraceForm_complexDagger (hv _))
    (fun w hw => eq_zero_of_complexTraceForm_complexDagger
      (by rw [complexTraceForm_comm]; exact hw _))
    _ _ (fun v w => R.complexTraceForm_complexAdjoint g v w)

/-- `g ↦ det(Ad g)` on `𝔤_ℂ` is continuous. -/
theorem continuous_det_complexAdjoint :
    Continuous fun g : G => LinearMap.det (R.complexAdjoint g).toLinearEquiv.toLinearMap := by
  let b := Module.finBasis ℂ R.complexLieAlgebra
  have h : (fun g : G => LinearMap.det (R.complexAdjoint g).toLinearEquiv.toLinearMap) =
      fun g => (LinearMap.toMatrix b b (R.complexAdjoint g).toLinearEquiv.toLinearMap).det := by
    funext g
    rw [LinearMap.det_toMatrix]
  rw [h]
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  simp only [LinearMap.toMatrix_apply]
  exact R.continuous_apply_complexAdjoint (b.coord i) (b j)

/-- The determinant of `Ad(n)` on `𝔤_ℂ` is one for `n` in the identity component of `⁰G`. -/
theorem det_complexAdjoint_eq_one_of_mem_connectedComponentOfOne (n : R.zeroGroup)
    (hn : n ∈ Subgroup.connectedComponentOfOne R.zeroGroup) :
    LinearMap.det (R.complexAdjoint (n : G)).toLinearEquiv.toLinearMap = 1 := by
  have h := (isPreconnected_connectedComponent (x := (1 : R.zeroGroup))).eq_one_or_eq_neg_one_of_sq_eq
    (f := fun m : R.zeroGroup => LinearMap.det (R.complexAdjoint (m : G)).toLinearEquiv.toLinearMap)
    ((R.continuous_det_complexAdjoint.comp continuous_subtype_val).continuousOn)
    (fun m _ => by
      simp only [Pi.pow_apply, Pi.one_apply, sq]
      exact det_complexAdjoint_mul_self _)
  rcases h with h | h
  · exact h hn
  · exfalso
    have h1 := h (Subgroup.one_mem (Subgroup.connectedComponentOfOne R.zeroGroup))
    have h2 : ((1 : R.complexLieAlgebra ≃ₗ⁅ℂ⁆ R.complexLieAlgebra).toLinearEquiv :
        Module.End ℂ R.complexLieAlgebra) = LinearMap.id := LinearMap.ext fun _ => rfl
    simp only [OneMemClass.coe_one, map_one] at h1
    rw [h2, LinearMap.det_id] at h1
    norm_num at h1

/-- The determinant of `Ad(n)` on `𝔤_ℂ` is one when `⁰G` is connected. -/
theorem det_complexAdjoint_eq_one (hc : ConnectedSpace R.zeroGroup) (n : R.zeroGroup) :
    LinearMap.det (R.complexAdjoint (n : G)).toLinearEquiv.toLinearMap = 1 := by
  apply R.det_complexAdjoint_eq_one_of_mem_connectedComponentOfOne
  rw [connectedComponentOfOne_eq_top]
  exact Subgroup.mem_top n

/-! ### `Ad(n)` on `𝔥_ℂ` -/

/-- An `Ad(g)`-stable subspace `𝔥` satisfies `Ad(g) 𝔥 = 𝔥`. -/
theorem conjSubalgebra_eq_of_mapsTo {g : G}
    (hg : ∀ X ∈ 𝔥.toSubmodule, R.adjoint g X ∈ 𝔥.toSubmodule) : R.conjSubalgebra g 𝔥 = 𝔥 := by
  have hle : (R.conjSubalgebra g 𝔥).toSubmodule ≤ 𝔥.toSubmodule := by
    rintro _ ⟨X, hX, rfl⟩
    exact hg X hX
  have hrank : Module.finrank ℝ (R.conjSubalgebra g 𝔥).toSubmodule =
      Module.finrank ℝ 𝔥.toSubmodule :=
    LinearEquiv.finrank_map_eq (R.adjoint g) 𝔥.toSubmodule
  exact LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq hle hrank)

/-- `𝔥_ℂ ⊆ 𝔤_ℂ`, the image of `ℂ ⊗ 𝔥`. -/
abbrev complexCartan (𝔥 : LieSubalgebra ℝ R.lieAlgebra) : Submodule ℂ R.complexLieAlgebra :=
  LinearMap.range ((𝔥.toSubmodule.subtype).baseChange ℂ)

/-- `ℂ ⊗ 𝔥 → 𝔤_ℂ` is injective, `ℂ` being flat over `ℝ`. -/
theorem baseChange_subtype_injective (𝔥 : LieSubalgebra ℝ R.lieAlgebra) :
    Function.Injective ((𝔥.toSubmodule.subtype).baseChange ℂ) := by
  rw [LinearMap.baseChange_eq_lTensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective

/-- `Ad(n)` on `𝔤_ℂ` corresponds on `𝔥_ℂ` to the complexification of `Ad(n)|_𝔥`. -/
theorem complexAdjoint_baseChange_subtype {g : G}
    (hg : ∀ X ∈ 𝔥.toSubmodule, R.adjoint g X ∈ 𝔥.toSubmodule) (x : ℂ ⊗[ℝ] 𝔥.toSubmodule) :
    R.complexAdjoint g ((𝔥.toSubmodule.subtype).baseChange ℂ x) =
      (𝔥.toSubmodule.subtype).baseChange ℂ
        (((R.adjoint g).toLinearMap.restrict hg).baseChange ℂ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a y => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]

/-- `Ad(g)` maps `𝔥_ℂ` into itself if it maps `𝔥` into itself. -/
theorem complexAdjoint_mem_complexCartan {g : G}
    (hg : ∀ X ∈ 𝔥.toSubmodule, R.adjoint g X ∈ 𝔥.toSubmodule) :
    ∀ X ∈ R.complexCartan 𝔥,
      (R.complexAdjoint g).toLinearEquiv.toLinearMap X ∈ R.complexCartan 𝔥 := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, (complexAdjoint_baseChange_subtype hg x).symm⟩

/-- **`det(Ad n|_{𝔥_ℂ}) = det(Ad n|_𝔥)`.** -/
theorem det_complexAdjoint_restrict_complexCartan {g : G}
    (hg : ∀ X ∈ 𝔥.toSubmodule, R.adjoint g X ∈ 𝔥.toSubmodule) :
    LinearMap.det ((R.complexAdjoint g).toLinearEquiv.toLinearMap.restrict
        (complexAdjoint_mem_complexCartan hg)) =
      ((LinearMap.det ((R.adjoint g).toLinearMap.restrict hg) : ℝ) : ℂ) := by
  let e := LinearEquiv.ofInjective _ (baseChange_subtype_injective (R := R) 𝔥)
  have h : (R.complexAdjoint g).toLinearEquiv.toLinearMap.restrict
      (complexAdjoint_mem_complexCartan hg) =
      (e : (ℂ ⊗[ℝ] 𝔥.toSubmodule) →ₗ[ℂ] R.complexCartan 𝔥) ∘ₗ
        ((R.adjoint g).toLinearMap.restrict hg).baseChange ℂ ∘ₗ
          (e.symm : R.complexCartan 𝔥 →ₗ[ℂ] (ℂ ⊗[ℝ] 𝔥.toSubmodule)) := by
    apply LinearMap.ext
    intro X
    obtain ⟨x, rfl⟩ := e.surjective X
    apply Subtype.ext
    simp only [LinearMap.coe_restrict_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearEquiv.symm_apply_apply, e, LinearEquiv.ofInjective_apply]
    exact complexAdjoint_baseChange_subtype hg x
  rw [h, LinearMap.det_conj, LinearMap.det_baseChange]
  rfl

/-! ### The roots `±α`, `α ∈ P`, and their permutation by `Ad(n)` -/

/-- The functionals `α` (for `b = true`) and `-α` (for `b = false`), `α` in a finite set `P` of
functionals; for a positive system `P` these are all the roots, each once. -/
def signedRoot (P : Finset (𝔥 →ₗ[ℝ] ℂ)) (i : P × Bool) : 𝔥 →ₗ[ℝ] ℂ :=
  if i.2 then (i.1 : 𝔥 →ₗ[ℝ] ℂ) else -(i.1 : 𝔥 →ₗ[ℝ] ℂ)

/-- For a positive system `P`, the roots `±α`, `α ∈ P`, are distinct. -/
theorem signedRoot_injective {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P) :
    Function.Injective (signedRoot P) := by
  rintro ⟨⟨α, hα⟩, a⟩ ⟨⟨β, hβ⟩, b⟩ h
  cases a <;> cases b <;> simp only [signedRoot, Bool.false_eq_true, ↓reduceIte, neg_inj] at h
  · subst h; rfl
  · exact (hP.2.1 α hα (h ▸ hβ)).elim
  · exact (hP.2.1 β hβ (h ▸ hα)).elim
  · subst h; rfl

/-- For a positive system `P`, each `±α`, `α ∈ P`, is a root. -/
theorem isCartanRoot_signedRoot {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    (i : P × Bool) : R.IsCartanRoot 𝔥 (signedRoot P i) := by
  obtain ⟨⟨α, hα⟩, _ | _⟩ := i
  · exact (hP.1 _).2 (Or.inr (by simpa [signedRoot] using hα))
  · simpa [signedRoot] using hP.isCartanRoot hα

/-- For a positive system `P`, every root is one of `±α`, `α ∈ P`. -/
theorem exists_signedRoot_eq {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    {α : 𝔥 →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot 𝔥 α) : ∃ i, signedRoot P i = α := by
  rcases (hP.1 α).1 hα with h | h
  · exact ⟨(⟨α, h⟩, true), by simp [signedRoot]⟩
  · exact ⟨(⟨-α, h⟩, false), by simp [signedRoot]⟩

open Classical in
/-- **`Ad(g)` permutes the roots `±α`, `α ∈ P`.** If `Ad(g) 𝔥 = 𝔥`, the transport
`τ = cartanRootTransport` of functionals is induced by a permutation `π` of `P × Bool`, which
maps each pair `{(α, true), (α, false)}` onto a pair `{(β, b), (β, !b)}`, and whose sign is
`(-1)^{#(τP \ P)}`: `π = (s × id) ∘ (flips)`, where `s α ∈ P` is the one of `±τα` lying in
`P`, and the pair over `α` is flipped exactly when `τα ∉ P`. -/
theorem exists_perm_signedRoot {g : G} (hg : R.conjSubalgebra g 𝔥 = 𝔥)
    {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P) :
    ∃ π : Equiv.Perm (P × Bool),
      (∀ i, signedRoot P (π i) = R.cartanRootTransport hg (signedRoot P i)) ∧
      (∀ α, π (α, false) = ((π (α, true)).1, !(π (α, true)).2)) ∧
      Equiv.Perm.sign π = (-1) ^ (P.image (R.cartanRootTransport hg) \ P).card := by
  set τ := R.cartanRootTransport hg with hτ
  have hτneg : ∀ x, τ (-x) = -τ x := cartanRootTransport_neg hg
  have hτinj : Function.Injective τ := cartanRootTransport_injective hg
  have hroot : ∀ α ∈ P, R.IsCartanRoot 𝔥 (τ α) := fun α hα =>
    (isCartanRoot_transport_iff hg α).2 (hP.isCartanRoot hα)
  let s₀ : P → P := fun α => if h : τ α ∈ P then ⟨τ α, h⟩ else
    ⟨-τ α, (hP.neg_mem_iff (hroot α α.2)).2 h⟩
  have hs₀ : Function.Injective s₀ := by
    intro α β h
    have h' := congrArg Subtype.val h
    simp only [s₀] at h'
    split_ifs at h' with h1 h2 h2
    · exact Subtype.ext (hτinj h')
    · have h3 : (α : 𝔥 →ₗ[ℝ] ℂ) = -β := hτinj (h'.trans (cartanRootTransport_neg hg _).symm)
      exact (hP.2.1 _ β.2 (h3 ▸ α.2)).elim
    · have h3 : -(α : 𝔥 →ₗ[ℝ] ℂ) = β := hτinj ((cartanRootTransport_neg hg _).trans h')
      exact (hP.2.1 _ α.2 (h3 ▸ β.2)).elim
    · exact Subtype.ext (hτinj (neg_inj.1 h'))
  let s : Equiv.Perm P := Equiv.ofBijective s₀ (Finite.injective_iff_bijective.1 hs₀)
  let e : P → Equiv.Perm Bool := fun α => if τ α ∈ P then 1 else Equiv.swap true false
  refine ⟨(Equiv.prodCongrLeft fun _ => s) * Equiv.prodCongrRight e, ?_, ?_, ?_⟩
  · rintro ⟨α, b⟩
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.prodCongrRight_apply,
      Equiv.prodCongrLeft_apply, s, Equiv.ofBijective_apply, s₀, e]
    by_cases h : τ α ∈ P <;> cases b <;> simp [signedRoot, h, hτneg]
  · intro α
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.prodCongrRight_apply,
      Equiv.prodCongrLeft_apply, e]
    by_cases h : τ α ∈ P <;> simp [h]
  · have hcard : (Finset.univ.filter fun α : P => τ α ∉ P).card = (P.image τ \ P).card := by
      refine Finset.card_bij (fun α _ => τ α) ?_ ?_ ?_
      · intro α hα
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
        exact Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ α.2, hα⟩
      · intro α _ β _ h
        exact Subtype.ext (hτinj h)
      · intro β hβ
        obtain ⟨hβ1, hβ2⟩ := Finset.mem_sdiff.1 hβ
        obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hβ1
        exact ⟨⟨α, hα⟩, by simpa using hβ2, rfl⟩
    rw [sign_prodCongrLeft_mul_prodCongrRight, ← hcard]
    simp only [e, apply_ite, Equiv.Perm.sign_one, Equiv.Perm.sign_swap', Bool.true_eq_false,
      ↓reduceIte]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]

/-! ### `Ad(n)` on the root part of `𝔤_ℂ` -/

/-- **`𝔤_ℂ = 𝔥_ℂ ⊕ N`** for `N` spanned by nonzero vectors of the root spaces of the roots `±α`,
`α ∈ P`. -/
theorem isCompl_complexCartan_span (hh : R.IsThetaStableCartan 𝔥) {P : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) {v : P × Bool → R.complexLieAlgebra}
    (hv : ∀ i, v i ∈ R.cartanRootSpace 𝔥 (signedRoot P i)) (hv0 : ∀ i, v i ≠ 0) :
    IsCompl (R.complexCartan 𝔥) (Submodule.span ℂ (Set.range v)) := by
  have hle : Submodule.span ℂ (Set.range v) ≤ ⨆ i, R.cartanRootSpace 𝔥 (signedRoot P i) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (le_iSup (fun j => R.cartanRootSpace 𝔥 (signedRoot P j)) i) (hv i)
  have hge : (⨆ i, R.cartanRootSpace 𝔥 (signedRoot P i)) ≤ Submodule.span ℂ (Set.range v) := by
    refine iSup_le fun i X hX => ?_
    obtain ⟨c, rfl⟩ := exists_eq_smul_of_finrank_eq_one
      (R.finrank_cartanRootSpace_eq_one hh (isCartanRoot_signedRoot hP i)) (hv i) (hv0 i) hX
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩)
  constructor
  · exact (disjoint_range_iSup_cartanRootSpace hh.1
      fun i => (isCartanRoot_signedRoot hP i).1).mono_right hle
  · rw [codisjoint_iff_le_sup]
    exact (top_le_range_sup_iSup_cartanRootSpace hh (signedRoot P)
      fun α hα => exists_signedRoot_eq hP hα).trans (sup_le_sup_left hge _)

open Classical in
/-- **`det(Ad n|_𝔥) = (-1)^{#(n·P \ P)}`** for a θ-stable Cartan subalgebra `𝔥`, a positive
system `P` of its roots, and `n` in the identity component of `⁰G` with `Ad(n) 𝔥 ⊆ 𝔥`. On
`𝔤_ℂ = 𝔥_ℂ ⊕ N`, `det Ad(n) = 1`, and on `N` the matrix of `Ad(n)` in a basis of root vectors
`e_α ∈ 𝔤_α`, `f_α ∈ 𝔤_{-α}` with `T(e_α, f_α) = 1` is monomial with coefficient product `1`. -/
theorem det_adjoint_restrict_eq_neg_one_pow_of_mem_connectedComponentOfOne
    (hh : R.IsThetaStableCartan 𝔥) {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    (n : R.zeroGroup) (hn₀ : n ∈ Subgroup.connectedComponentOfOne R.zeroGroup)
    (hn : ∀ X ∈ 𝔥.toSubmodule, R.adjoint (n : G) X ∈ 𝔥.toSubmodule) :
    ((LinearMap.det ((R.adjoint (n : G)).toLinearMap.restrict hn) : ℝ) : ℂ) =
      (-1) ^ (P.image (R.cartanRootTransport (conjSubalgebra_eq_of_mapsTo hn)) \ P).card := by
  have hg := conjSubalgebra_eq_of_mapsTo hn
  obtain ⟨π, hπ, hπpair, hsign⟩ := exists_perm_signedRoot hg hP
  set T := (R.complexAdjoint (n : G)).toLinearEquiv.toLinearMap with hT
  have hd := daggerLie_mem_of_isThetaStableCartan hh
  have hex : ∀ α : P, ∃ X ∈ R.cartanRootSpace 𝔥 α, X ≠ 0 := fun α =>
    Submodule.exists_mem_ne_zero_of_ne_bot (hP.isCartanRoot α.2).2
  choose e he he0 using hex
  have hτe := fun α => complexDagger_mem_neg_and_ne_zero hd (he α) (he0 α)
  let f : P → R.complexLieAlgebra := fun α =>
    (R.complexTraceForm (e α) (R.complexDagger (e α)))⁻¹ • R.complexDagger (e α)
  have hef : ∀ α, R.complexTraceForm (e α) (f α) = 1 := fun α => by
    simp only [f, map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ (hτe α).2
  let v : P × Bool → R.complexLieAlgebra := fun i => if i.2 then e i.1 else f i.1
  have hv : ∀ i, v i ∈ R.cartanRootSpace 𝔥 (signedRoot P i) := by
    rintro ⟨α, _ | _⟩
    · show f α ∈ R.cartanRootSpace 𝔥 (-(α : 𝔥 →ₗ[ℝ] ℂ))
      exact Submodule.smul_mem _ _ (hτe α).1
    · exact he α
  have hv0 : ∀ i, v i ≠ 0 := by
    rintro ⟨α, _ | _⟩
    · show f α ≠ 0
      intro h0
      have := hef α
      rw [h0, map_zero] at this
      exact zero_ne_one this
    · exact he0 α
  have hvB : ∀ i, R.complexTraceForm (v i) (v (i.1, !i.2)) = 1 := by
    rintro ⟨α, _ | _⟩
    · show R.complexTraceForm (f α) (e α) = 1
      rw [complexTraceForm_comm]
      exact hef α
    · exact hef α
  have hli : LinearIndependent ℂ v :=
    (iSupIndep_cartanRootSpace_comp hh.1 (signedRoot_injective hP)).linearIndependent _ hv hv0
  have hc' : ∀ i, ∃ c : ℂ, T (v i) = c • v (π i) := fun i =>
    exists_eq_smul_of_finrank_eq_one
      (R.finrank_cartanRootSpace_eq_one hh (isCartanRoot_signedRoot hP (π i))) (hv (π i))
      (hv0 (π i)) (by rw [hπ i]; exact complexAdjoint_mem_cartanRootSpace_transport hg (hv i))
  choose c hcv using hc'
  have hN : ∀ x ∈ Submodule.span ℂ (Set.range v), T x ∈ Submodule.span ℂ (Set.range v) := by
    intro x hx
    have hle : Submodule.span ℂ (Set.range v) ≤ (Submodule.span ℂ (Set.range v)).comap T := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, hcv i]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨π i, rfl⟩)
    exact hle hx
  have hdet := det_eq_det_restrict_mul_det_restrict T (isCompl_complexCartan_span hh hP hv hv0)
    (complexAdjoint_mem_complexCartan hn) hN
  have hdet1 : LinearMap.det T = 1 := R.det_complexAdjoint_eq_one_of_mem_connectedComponentOfOne n hn₀
  have hdet2 : LinearMap.det (T.restrict (complexAdjoint_mem_complexCartan hn)) =
      ((LinearMap.det ((R.adjoint (n : G)).toLinearMap.restrict hn) : ℝ) : ℂ) :=
    det_complexAdjoint_restrict_complexCartan hn
  rw [hdet1, hdet2, det_restrict_span_of_apply_eq_smul T hli π c hcv,
    prod_eq_one_of_pairing R.complexTraceForm T (R.complexTraceForm_complexAdjoint _) v hvB π
      hπpair c hcv, hsign, mul_one] at hdet
  push_cast at hdet
  have hs : ((-1 : ℂ) ^ (P.image (R.cartanRootTransport hg) \ P).card) *
      (-1) ^ (P.image (R.cartanRootTransport hg) \ P).card = 1 := by
    rw [← mul_pow]
    simp
  linear_combination (-(-1 : ℂ) ^ (P.image (R.cartanRootTransport hg) \ P).card) * hdet -
    ((LinearMap.det ((R.adjoint (n : G)).toLinearMap.restrict hn) : ℝ) : ℂ) * hs

open Classical in
/-- The determinant formula for Weyl elements of a connected norm-one group. -/
theorem det_adjoint_restrict_eq_neg_one_pow (hc : ConnectedSpace R.zeroGroup)
    (hh : R.IsThetaStableCartan 𝔥) {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    (n : R.zeroGroup) (hn : ∀ X ∈ 𝔥.toSubmodule, R.adjoint (n : G) X ∈ 𝔥.toSubmodule) :
    ((LinearMap.det ((R.adjoint (n : G)).toLinearMap.restrict hn) : ℝ) : ℂ) =
      (-1) ^ (P.image (R.cartanRootTransport (conjSubalgebra_eq_of_mapsTo hn)) \ P).card :=
  R.det_adjoint_restrict_eq_neg_one_pow_of_mem_connectedComponentOfOne hh hP n (by
    rw [connectedComponentOfOne_eq_top]
    exact Subgroup.mem_top n) hn

open Classical in
/-- For a representative in the identity component of `⁰G`, the imaginary signature of an
elliptic Cartan Weyl element is the determinant of its adjoint action on the Cartan. -/
theorem ellipticCartanWeylSign_of_mem_connectedComponentOfOne (h𝔥 : R.IsEllipticCartan 𝔥)
    {P P' : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    (n : R.zeroGroup) (hn₀ : n ∈ Subgroup.connectedComponentOfOne R.zeroGroup)
    (hn : ∀ X ∈ 𝔥.toSubmodule, R.adjoint (n : G) X ∈ 𝔥.toSubmodule)
    (hP' : R.IsConjugatePositiveSystem 𝔥 n P P') :
    R.imaginarySignature 𝔥 P P' =
      ((LinearMap.det ((R.adjoint (n : G)).toLinearMap.restrict hn) : ℝ) : ℂ) := by
  have hg := conjSubalgebra_eq_of_mapsTo hn
  obtain rfl := (isConjugatePositiveSystem_iff_eq_image hg P P').1 hP'
  rw [R.det_adjoint_restrict_eq_neg_one_pow_of_mem_connectedComponentOfOne h𝔥.1 hP n hn₀ hn,
    imaginarySignature, Finset.filter_true_of_mem]
  intro α hα
  obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hα).1
  exact h𝔥.isImaginaryCartanRoot ((isCartanRoot_transport_iff hg β).2 (hP.isCartanRoot hβ))

end RealReductiveGroup

open RealReductiveGroup in
/-- **The imaginary signature of a Weyl group element of an elliptic Cartan subalgebra is its
determinant**: `EllipticCartanWeylSignStatement` holds for every `R`. All roots of an elliptic
Cartan subalgebra are imaginary, so `ε_I(P, n·P) = (-1)^{#(n·P \ P)}`, which is
`det(Ad n|_𝔥)` by `det_adjoint_restrict_eq_neg_one_pow`. -/
theorem ellipticCartanWeylSign (R : RealReductiveGroup 𝔸 G) : EllipticCartanWeylSignStatement R := by
  classical
  intro hc 𝔥 h𝔥 P hP n _ hn P' hP'
  apply R.ellipticCartanWeylSign_of_mem_connectedComponentOfOne h𝔥 hP n ?_ hn hP'
  rw [connectedComponentOfOne_eq_top]
  exact Subgroup.mem_top n

end Langlands.RealReductive
