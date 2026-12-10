import Langlands.Representation.Archimedean.AdmissibleGKSchur
import Langlands.Representation.FiniteVectors
import Langlands.Representation.Unitary.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Invariant pairings into unitary admissible modules are represented by intertwiners

Let `ρ₁` be a representation of a topological group `K` on a complex vector space `V` whose
vectors are `K`-finite with continuous matrix coefficients, and let `ρ₂` be a unitary
representation of `K` on a complex inner product space `E` that is admissible
(`IsAdmissibleGKModule`) and whose vectors are `K`-finite. Every `K`-invariant sesquilinear
pairing `B : V × E → ℂ`, linear in the first and conjugate linear in the second variable, is
of the form `B(y, u) = ⟪u, S y⟫` for a unique `K`-equivariant linear map `S : V → E`
(`exists_intertwiner_of_invariant_pairing`). If `B` is moreover invariant under Lie algebra
actions `π₁`, `π₂` for which `π₂` is skew, then `S` intertwines `π₁` and `π₂`
(`intertwines_lie_of_inner_eq`).
-/

noncomputable section

open Module

open scoped InnerProductSpace ComplexConjugate

namespace Langlands.Archimedean

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace InvariantPairing

universe uK uL uV uE

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- On a finite-dimensional subspace `W`, a conjugate-linear form is the inner product against
an element of `W`. -/
theorem exists_mem_forall_inner_eq (W : Submodule ℂ E) [FiniteDimensional ℂ W]
    (φ : E →ₗ⋆[ℂ] ℂ) : ∃ w ∈ W, ∀ u ∈ W, φ u = ⟪u, w⟫_ℂ := by
  let b := stdOrthonormalBasis ℂ W
  refine ⟨∑ i, φ (b i) • ((b i : W) : E),
    Submodule.sum_mem _ fun i _ => W.smul_mem _ (b i).2, fun u hu => ?_⟩
  have hu : u = ∑ i, ⟪((b i : W) : E), u⟫_ℂ • ((b i : W) : E) := by
    have h := congrArg Subtype.val (b.sum_repr' ⟨u, hu⟩)
    simpa [Submodule.coe_inner] using h.symm
  conv_lhs => rw [hu]
  simp only [map_sum, map_smulₛₗ, inner_sum, inner_smul_right, smul_eq_mul, inner_conj_symm]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Two elements of a subspace `W` with the same inner products against `W` are equal. -/
theorem eq_of_mem_of_forall_inner_eq (W : Submodule ℂ E) {w w' : E} (hw : w ∈ W) (hw' : w' ∈ W)
    (h : ∀ u ∈ W, ⟪u, w⟫_ℂ = ⟪u, w'⟫_ℂ) : w = w' := by
  have h0 := h (w - w') (W.sub_mem hw hw')
  rw [← sub_eq_zero, ← inner_sub_right, inner_self_eq_zero, sub_eq_zero] at h0
  exact h0

variable {K : Type uK} [Group K] [TopologicalSpace K]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- **Representability of invariant pairings.** Let `ρ₁` act on `V` with `K`-finite vectors
and continuous matrix coefficients, and let `ρ₂` act unitarily and admissibly on the inner
product space `E` with `K`-finite vectors. A `K`-invariant pairing `B`, linear in `V` and
conjugate linear in `E`, is `B(y, u) = ⟪u, S y⟫` for a `K`-equivariant linear `S : V → E`. -/
theorem exists_intertwiner_of_invariant_pairing (ρ₁ : Representation ℂ K V)
    (ρ₂ : Representation ℂ K E) (B : V →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ)
    (hB : ∀ (k : K) (y : V) (u : E), B (ρ₁ k y) (ρ₂ k u) = B y u)
    (hunit : ∀ (k : K) (u u' : E), ⟪ρ₂ k u, ρ₂ k u'⟫_ℂ = ⟪u, u'⟫_ℂ)
    (hadm : IsAdmissibleGKModule ρ₂)
    (hfin₁ : ∀ y : V, FiniteVectors.IsFiniteVector ρ₁ y)
    (hcont₁ : ∀ (y : V) (ℓ : V →ₗ[ℂ] ℂ), Continuous fun k : K => ℓ (ρ₁ k y))
    (hfin₂ : ∀ u : E, FiniteVectors.IsFiniteVector ρ₂ u) :
    ∃ S : V →ₗ[ℂ] E, (∀ (y : V) (u : E), B y u = ⟪u, S y⟫_ℂ) ∧
      ∀ (k : K) (y : V), S (ρ₁ k y) = ρ₂ k (S y) := by
  -- the inner product against `ρ₂ k u'` moves `ρ₂ k` to the other side
  have hmove : ∀ (k : K) (a c : E), ⟪a, ρ₂ k c⟫_ℂ = ⟪ρ₂ k⁻¹ a, c⟫_ℂ := by
    intro k a c
    rw [← hunit k (ρ₂ k⁻¹ a) c, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]
  have hBmove : ∀ (k : K) (z : V) (a : E), B (ρ₁ k z) a = B z (ρ₂ k⁻¹ a) := by
    intro k z a
    rw [← hB k z (ρ₂ k⁻¹ a), ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]
  -- the representative of `B y` on all of `E`
  have hrep : ∀ y : V, ∃ s : E, ∀ u : E, B y u = ⟪u, s⟫_ℂ := by
    intro y
    -- the finite-dimensional orbit span of `y` as a matrix representation
    set F := FiniteVectors.orbitSpan ρ₁ y
    have hF : ∀ (k : K), ∀ w ∈ F, ρ₁ k w ∈ F := fun k w hw =>
      (FiniteVectors.orbitSubrepresentation ρ₁ y).apply_mem_toSubmodule k hw
    have : FiniteDimensional ℂ F := hfin₁ y
    set d := finrank ℂ F
    let bF : Basis (Fin d) ℂ F := Module.finBasis ℂ F
    set τ := GKModuleDensity.matrixRep F hF bF
    have hτ : Continuous τ := GKModuleDensity.continuous_matrixRep F hF bF hcont₁
    have hJ : FiniteDimensional ℂ (gkIntertwiners ρ₂ d τ) := hadm d τ hτ
    set r := finrank ℂ (gkIntertwiners ρ₂ d τ)
    let bJ : Basis (Fin r) ℂ (gkIntertwiners ρ₂ d τ) := Module.finBasis ℂ _
    -- the finite-dimensional subspace swept out by the intertwiners
    set E₀ : Submodule ℂ E := ⨆ i : Fin r,
      LinearMap.range ((bJ i : gkIntertwiners ρ₂ d τ) : (Fin d → ℂ) →ₗ[ℂ] E) with hE₀
    have : FiniteDimensional ℂ E₀ := by
      rw [hE₀]
      infer_instance
    have hmemE₀ : ∀ T ∈ gkIntertwiners ρ₂ d τ, ∀ x, T x ∈ E₀ := by
      intro T hT x
      have hT' : T = ∑ i, bJ.repr ⟨T, hT⟩ i •
          ((bJ i : gkIntertwiners ρ₂ d τ) : (Fin d → ℂ) →ₗ[ℂ] E) := by
        have h1 : T = ((⟨T, hT⟩ : gkIntertwiners ρ₂ d τ) : (Fin d → ℂ) →ₗ[ℂ] E) := rfl
        conv_lhs => rw [h1, ← bJ.sum_repr ⟨T, hT⟩]
        rw [Submodule.coe_sum]
        rfl
      rw [hT', LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [LinearMap.smul_apply]
      exact E₀.smul_mem _ ((le_iSup (fun i : Fin r => LinearMap.range
        ((bJ i : gkIntertwiners ρ₂ d τ) : (Fin d → ℂ) →ₗ[ℂ] E)) i) ⟨x, rfl⟩)
    -- `B y` vanishes on the orthogonal complement of `E₀`
    have hperp : ∀ u ∈ E₀ᗮ, B y u = 0 := by
      intro u hu
      set U := FiniteVectors.orbitSpan ρ₂ u
      have hU : ∀ (k : K), ∀ w ∈ U, ρ₂ k w ∈ U := fun k w hw =>
        (FiniteVectors.orbitSubrepresentation ρ₂ u).apply_mem_toSubmodule k hw
      have : FiniteDimensional ℂ U := hfin₂ u
      let e := stdOrthonormalBasis ℂ U
      -- the representative of `B z` on `U`, linear in `z`
      let w : V →ₗ[ℂ] E :=
        { toFun := fun z => ∑ i, B z ((e i : U) : E) • ((e i : U) : E)
          map_add' := by
            intro z z'
            simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := by
            intro c z
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.smul_sum, smul_smul] }
      have hwU : ∀ z, w z ∈ U := fun z => by
        change (∑ i, B z ((e i : U) : E) • ((e i : U) : E)) ∈ U
        exact Submodule.sum_mem _ fun i _ => U.smul_mem _ (e i).2
      have hwrep : ∀ z, ∀ u' ∈ U, B z u' = ⟪u', w z⟫_ℂ := by
        intro z u' hu'
        have hu'' : u' = ∑ i, ⟪((e i : U) : E), u'⟫_ℂ • ((e i : U) : E) := by
          have h := congrArg Subtype.val (e.sum_repr' ⟨u', hu'⟩)
          simpa [Submodule.coe_inner] using h.symm
        conv_lhs => rw [hu'']
        change _ = ⟪u', ∑ i, B z ((e i : U) : E) • ((e i : U) : E)⟫_ℂ
        simp only [map_sum, map_smulₛₗ, inner_sum, inner_smul_right, smul_eq_mul,
          inner_conj_symm]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have hwK : ∀ (k : K) (z : V), w (ρ₁ k z) = ρ₂ k (w z) := by
        intro k z
        refine eq_of_mem_of_forall_inner_eq U (hwU _) (hU k _ (hwU z)) fun u' hu' => ?_
        rw [← hwrep _ u' hu', hmove, ← hwrep z _ (hU k⁻¹ u' hu'), hBmove]
      have hT : w ∘ₗ GKModuleDensity.inclusion F bF ∈ gkIntertwiners ρ₂ d τ := by
        intro k x
        simp only [LinearMap.coe_comp, Function.comp_apply]
        rw [GKModuleDensity.inclusion_mem F hF bF k x, hwK]
      have hy : y = GKModuleDensity.inclusion F bF
          (bF.equivFun ⟨y, FiniteVectors.self_mem_orbitSpan ρ₁ y⟩) := by
        simp [GKModuleDensity.inclusion]
      have hwy : w y ∈ E₀ := by
        rw [hy]
        exact hmemE₀ _ hT _
      rw [hwrep y u (FiniteVectors.self_mem_orbitSpan ρ₂ u), ← inner_conj_symm,
        (Submodule.mem_orthogonal E₀ u).1 hu _ hwy, map_zero]
    -- the representative on `E₀` represents `B y` everywhere
    obtain ⟨s, hsE₀, hs⟩ := exists_mem_forall_inner_eq E₀ (B y)
    refine ⟨s, fun u => ?_⟩
    obtain ⟨p, hp, q, hq, rfl⟩ := E₀.exists_add_mem_mem_orthogonal u
    rw [map_add, hs p hp, hperp q hq, inner_add_left, ← inner_conj_symm q s,
      (Submodule.mem_orthogonal E₀ q).1 hq s hsE₀, map_zero]
  choose S₀ hS₀ using hrep
  have hlin_add : ∀ y y', S₀ (y + y') = S₀ y + S₀ y' := by
    intro y y'
    refine ext_inner_left ℂ fun u => ?_
    rw [← hS₀, inner_add_right, ← hS₀, ← hS₀, map_add, LinearMap.add_apply]
  have hlin_smul : ∀ (c : ℂ) y, S₀ (c • y) = c • S₀ y := by
    intro c y
    refine ext_inner_left ℂ fun u => ?_
    rw [← hS₀, inner_smul_right, ← hS₀, map_smul, LinearMap.smul_apply, smul_eq_mul]
  let S : V →ₗ[ℂ] E := ⟨⟨S₀, hlin_add⟩, hlin_smul⟩
  refine ⟨S, hS₀, fun k y => ?_⟩
  refine ext_inner_left ℂ fun u => ?_
  change ⟪u, S₀ (ρ₁ k y)⟫_ℂ = ⟪u, ρ₂ k (S₀ y)⟫_ℂ
  rw [← hS₀, hmove, ← hS₀, hBmove]

/-- A map representing a pairing that is invariant under `π₁` and `π₂`, with `π₂` skew,
intertwines `π₁` and `π₂`. -/
theorem intertwines_lie_of_inner_eq {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
    (π₁ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (π₂ : L →ₗ⁅ℂ⁆ Module.End ℂ E)
    (B : V →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (S : V →ₗ[ℂ] E) (hS : ∀ (y : V) (u : E), B y u = ⟪u, S y⟫_ℂ)
    (X : L) (hBX : ∀ (y : V) (u : E), B (π₁ X y) u + B y (π₂ X u) = 0)
    (hskew : ∀ u u' : E, ⟪π₂ X u, u'⟫_ℂ + ⟪u, π₂ X u'⟫_ℂ = 0) (y : V) :
    S (π₁ X y) = π₂ X (S y) := by
  refine ext_inner_left ℂ fun u => ?_
  have h1 := hBX y u
  have h2 := hskew u (S y)
  rw [hS, hS] at h1
  linear_combination h1 - h2

/-- **Representability for an abstract invariant form.** The statement of
`exists_intertwiner_of_invariant_pairing` for a `K`-invariant positive definite Hermitian form
`b` on `E` in place of an inner product space structure. -/
theorem exists_intertwiner_of_invariantPositiveForm {F : Type uE} [AddCommGroup F] [Module ℂ F]
    (ρ₁ : Representation ℂ K V) (ρ₂ : Representation ℂ K F) (b : InvariantPositiveForm ρ₂)
    (B : V →ₗ[ℂ] F →ₗ⋆[ℂ] ℂ)
    (hB : ∀ (k : K) (y : V) (u : F), B (ρ₁ k y) (ρ₂ k u) = B y u)
    (hadm : IsAdmissibleGKModule ρ₂)
    (hfin₁ : ∀ y : V, FiniteVectors.IsFiniteVector ρ₁ y)
    (hcont₁ : ∀ (y : V) (ℓ : V →ₗ[ℂ] ℂ), Continuous fun k : K => ℓ (ρ₁ k y))
    (hfin₂ : ∀ u : F, FiniteVectors.IsFiniteVector ρ₂ u) :
    ∃ S : V →ₗ[ℂ] F, (∀ (y : V) (u : F), B y u = b.inner u (S y)) ∧
      ∀ (k : K) (y : V), S (ρ₁ k y) = ρ₂ k (S y) := by
  let _ : InnerProductSpace.Core ℂ F := b.toInnerProductCore
  let _ : NormedAddCommGroup F := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let _ : InnerProductSpace ℂ F := InnerProductSpace.ofCore _
  exact exists_intertwiner_of_invariant_pairing ρ₁ ρ₂ B hB b.invariant hadm hfin₁ hcont₁ hfin₂

omit [TopologicalSpace K] in
/-- The Lie algebra intertwining of `intertwines_lie_of_inner_eq` for an abstract positive
definite Hermitian form `b` on the target. -/
theorem intertwines_lie_of_form_eq {F : Type uE} [AddCommGroup F] [Module ℂ F] {L : Type uL}
    [LieRing L] [LieAlgebra ℂ L] {ρ₂ : Representation ℂ K F} (b : InvariantPositiveForm ρ₂)
    (π₁ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (π₂ : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (B : V →ₗ[ℂ] F →ₗ⋆[ℂ] ℂ) (S : V →ₗ[ℂ] F) (hS : ∀ (y : V) (u : F), B y u = b.inner u (S y))
    (X : L) (hBX : ∀ (y : V) (u : F), B (π₁ X y) u + B y (π₂ X u) = 0)
    (hskew : ∀ u u' : F, b.inner (π₂ X u) u' + b.inner u (π₂ X u') = 0) (y : V) :
    S (π₁ X y) = π₂ X (S y) := by
  let _ : InnerProductSpace.Core ℂ F := b.toInnerProductCore
  let _ : NormedAddCommGroup F := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let _ : InnerProductSpace ℂ F := InnerProductSpace.ofCore _
  exact intertwines_lie_of_inner_eq π₁ π₂ B S hS X hBX hskew y

section FormLemmas

variable {F : Type uE} [AddCommGroup F] [Module ℂ F] {ρ : Representation ℂ K F}

omit [TopologicalSpace K] in
theorem form_add_right (b : InvariantPositiveForm ρ) (u w w' : F) :
    b.inner u (w + w') = b.inner u w + b.inner u w' := by
  let _ : InnerProductSpace.Core ℂ F := b.toInnerProductCore
  let _ : NormedAddCommGroup F := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let _ : InnerProductSpace ℂ F := InnerProductSpace.ofCore _
  exact inner_add_right u w w'

omit [TopologicalSpace K] in
theorem form_smul_right (b : InvariantPositiveForm ρ) (u w : F) (c : ℂ) :
    b.inner u (c • w) = c * b.inner u w := by
  let _ : InnerProductSpace.Core ℂ F := b.toInnerProductCore
  let _ : NormedAddCommGroup F := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let _ : InnerProductSpace ℂ F := InnerProductSpace.ofCore _
  exact inner_smul_right u w c

omit [TopologicalSpace K] in
theorem form_self_eq_ofReal (b : InvariantPositiveForm ρ) (u : F) :
    b.inner u u = ((RCLike.re (b.inner u u) : ℝ) : ℂ) := by
  let _ : InnerProductSpace.Core ℂ F := b.toInnerProductCore
  let _ : NormedAddCommGroup F := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let _ : InnerProductSpace ℂ F := InnerProductSpace.ofCore _
  exact (inner_self_ofReal_re (𝕜 := ℂ) u).symm

omit [TopologicalSpace K] in
theorem form_self_re_pos (b : InvariantPositiveForm ρ) {u : F} (hu : u ≠ 0) :
    0 < RCLike.re (b.inner u u) := by
  let _ : InnerProductSpace.Core ℂ F := b.toInnerProductCore
  let _ : NormedAddCommGroup F := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let _ : InnerProductSpace ℂ F := InnerProductSpace.ofCore _
  exact re_inner_self_pos (𝕜 := ℂ) |>.2 hu

end FormLemmas

/-- **Schur's lemma for invariant forms.** Let `(ρ₁, π₁)` be an irreducible admissible
`(𝔤, K)`-module with `K`-finite vectors and continuous matrix coefficients, carrying an invariant
positive form `b₁`, and let `b₂` be an invariant positive form for `(ρ₂, π₂)`. Suppose both
forms are skew under `π₁(X)`, `π₂(X)` for `X` in a set spanning `L`. An injective linear map
`S` intertwining `ρ` and `π` on that set carries `b₂` to a positive multiple of `b₁`. -/
theorem exists_pos_form_eq_of_intertwiner {F : Type uE} [AddCommGroup F] [Module ℂ F]
    {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
    {ρ₁ : Representation ℂ K V} {π₁ : L →ₗ⁅ℂ⁆ Module.End ℂ V} (b₁ : InvariantPositiveForm ρ₁)
    {ρ₂ : Representation ℂ K F} {π₂ : L →ₗ⁅ℂ⁆ Module.End ℂ F} (b₂ : InvariantPositiveForm ρ₂)
    (hirr : IsIrreducibleGKModule ρ₁ π₁) (hadm : IsAdmissibleGKModule ρ₁)
    (hfin : ∀ y : V, FiniteVectors.IsFiniteVector ρ₁ y)
    (hcont : ∀ (y : V) (ℓ : V →ₗ[ℂ] ℂ), Continuous fun k : K => ℓ (ρ₁ k y))
    (s : Set L) (hs : Submodule.span ℂ s = ⊤)
    (hskew₁ : ∀ X ∈ s, ∀ y y' : V, b₁.inner (π₁ X y) y' + b₁.inner y (π₁ X y') = 0)
    (hskew₂ : ∀ X ∈ s, ∀ u u' : F, b₂.inner (π₂ X u) u' + b₂.inner u (π₂ X u') = 0)
    (S : V →ₗ[ℂ] F) (hSK : ∀ (k : K) (y : V), S (ρ₁ k y) = ρ₂ k (S y))
    (hSL : ∀ X ∈ s, ∀ y : V, S (π₁ X y) = π₂ X (S y)) (hS : Function.Injective S) :
    ∃ c : ℝ, 0 < c ∧ ∀ y y' : V, b₂.inner (S y) (S y') = (c : ℂ) * b₁.inner y y' := by
  let B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ := LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
    (fun y u => b₂.inner (S u) (S y))
    (fun y y' u => by simp only [map_add, form_add_right])
    (fun c y u => by simp only [map_smul, form_smul_right, RingHom.id_apply, smul_eq_mul])
    (fun y u u' => by simp only [map_add, b₂.add_left])
    (fun c y u => by simp only [map_smul, b₂.smul_left, smul_eq_mul])
  have hB : ∀ (k : K) (y u : V), B (ρ₁ k y) (ρ₁ k u) = B y u := by
    intro k y u
    change b₂.inner (S (ρ₁ k u)) (S (ρ₁ k y)) = b₂.inner (S u) (S y)
    rw [hSK, hSK, b₂.invariant]
  obtain ⟨T, hT, hTK⟩ := exists_intertwiner_of_invariantPositiveForm ρ₁ ρ₁ b₁ B hB hadm hfin
    hcont hfin
  have hTs : ∀ X ∈ s, ∀ y : V, T (π₁ X y) = π₁ X (T y) := by
    intro X hX y
    refine intertwines_lie_of_form_eq b₁ π₁ π₁ B T hT X (fun y u => ?_) (hskew₁ X hX) y
    change b₂.inner (S u) (S (π₁ X y)) + b₂.inner (S (π₁ X u)) (S y) = 0
    rw [hSL X hX, hSL X hX, add_comm]
    exact hskew₂ X hX (S u) (S y)
  have hTL : ∀ X : L, Commute T (π₁ X) := by
    intro X
    have hX : X ∈ Submodule.span ℂ s := hs ▸ Submodule.mem_top
    refine LinearMap.ext fun y => ?_
    change T (π₁ X y) = π₁ X (T y)
    induction hX using Submodule.span_induction generalizing y with
    | mem X hX => exact hTs X hX y
    | zero => simp
    | add X Z _ _ hX hZ => simp only [map_add, LinearMap.add_apply, hX, hZ]
    | smul c X _ hX => simp only [map_smul, LinearMap.smul_apply, hX]
  obtain ⟨c, hc⟩ := hirr.exists_eq_algebraMap_of_commute hadm hfin hcont T
    (fun k => LinearMap.ext fun y => hTK k y) hTL
  have hform : ∀ y y' : V, b₂.inner (S y) (S y') = c * b₁.inner y y' := by
    intro y y'
    have h := hT y' y
    change b₂.inner (S y) (S y') = b₁.inner y (T y') at h
    rw [h, hc, Module.algebraMap_end_apply, form_smul_right]
  have : Nontrivial V := hirr.1
  obtain ⟨y, hy⟩ := exists_ne (0 : V)
  have hSy : S y ≠ 0 := fun h => hy (hS (h.trans (map_zero S).symm))
  have h1 := form_self_re_pos b₁ hy
  have h2 := form_self_re_pos b₂ hSy
  set r₁ := RCLike.re (b₁.inner y y)
  set r₂ := RCLike.re (b₂.inner (S y) (S y))
  have hyy := hform y y
  rw [form_self_eq_ofReal b₂ (S y), form_self_eq_ofReal b₁ y] at hyy
  have hc' : c = ((r₂ / r₁ : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, hyy, mul_div_assoc, div_self (Complex.ofReal_ne_zero.2 h1.ne'),
      mul_one]
  exact ⟨r₂ / r₁, div_pos h2 h1, fun y y' => by rw [hform, hc']⟩

section Intertwiners

variable {F : Type uE} [AddCommGroup F] [Module ℂ F] {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
  {ρ₁ : Representation ℂ K V} {π₁ : L →ₗ⁅ℂ⁆ Module.End ℂ V}
  {ρ₂ : Representation ℂ K F} {π₂ : L →ₗ⁅ℂ⁆ Module.End ℂ F}

omit [TopologicalSpace K] in
/-- A linear map intertwining `π₁` and `π₂` on a set spanning `L` intertwines them on `L`. -/
theorem intertwines_of_span_eq_top (S : V →ₗ[ℂ] F) {s : Set L}
    (hs : Submodule.span ℂ s = ⊤) (hSL : ∀ X ∈ s, ∀ y : V, S (π₁ X y) = π₂ X (S y))
    (X : L) (y : V) : S (π₁ X y) = π₂ X (S y) := by
  have hX : X ∈ Submodule.span ℂ s := hs ▸ Submodule.mem_top
  induction hX using Submodule.span_induction with
  | mem X hX => exact hSL X hX y
  | zero => simp
  | add X Z _ _ hX hZ => simp only [map_add, LinearMap.add_apply, hX, hZ]
  | smul c X _ hX => simp only [map_smul, LinearMap.smul_apply, hX]

omit [TopologicalSpace K] in
/-- A nonzero `(𝔤, K)`-intertwiner out of an irreducible module is injective. -/
theorem injective_of_isIrreducibleGKModule (hirr : IsIrreducibleGKModule ρ₁ π₁)
    (S : V →ₗ[ℂ] F) (hSK : ∀ (k : K) (y : V), S (ρ₁ k y) = ρ₂ k (S y))
    (hSL : ∀ (X : L) (y : V), S (π₁ X y) = π₂ X (S y)) (hS : S ≠ 0) :
    Function.Injective S := by
  rw [← LinearMap.ker_eq_bot]
  refine (hirr.2 (LinearMap.ker S) (fun k y hy => ?_) (fun X y hy => ?_)).resolve_right
    fun h => hS (LinearMap.ker_eq_top.mp h)
  · rw [LinearMap.mem_ker] at hy ⊢
    rw [hSK, hy, map_zero]
  · rw [LinearMap.mem_ker] at hy ⊢
    rw [hSL, hy, map_zero]

omit [TopologicalSpace K] in
/-- A nonzero `(𝔤, K)`-intertwiner into an irreducible module is surjective. -/
theorem surjective_of_isIrreducibleGKModule (hirr : IsIrreducibleGKModule ρ₂ π₂)
    (S : V →ₗ[ℂ] F) (hSK : ∀ (k : K) (y : V), S (ρ₁ k y) = ρ₂ k (S y))
    (hSL : ∀ (X : L) (y : V), S (π₁ X y) = π₂ X (S y)) (hS : S ≠ 0) :
    Function.Surjective S := by
  rw [← LinearMap.range_eq_top]
  refine (hirr.2 (LinearMap.range S) (fun k u hu => ?_) (fun X u hu => ?_)).resolve_left
    fun h => hS (LinearMap.range_eq_bot.mp h)
  · obtain ⟨y, rfl⟩ := hu
    exact ⟨ρ₁ k y, hSK k y⟩
  · obtain ⟨y, rfl⟩ := hu
    exact ⟨π₁ X y, hSL X y⟩

end Intertwiners

end InvariantPairing

end Langlands.Archimedean
