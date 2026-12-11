import Langlands.Covering.KazhdanPatterson.KPThetaSemilocalWhittakerFactorizationStatement
import Langlands.Covering.KazhdanPatterson.KPSemilocalWhittakerSpanning
import Langlands.Covering.KazhdanPatterson.KPSemilocalKirillovUniquenessProof
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceExceptionalRealization
import Langlands.Representation.Tensor.OneFactor
import Langlands.Covering.KazhdanPatterson.KPThetaLocalWhittakerProof
import Langlands.Covering.KazhdanPatterson.KPWhittakerCharacterScaling

/-!
# Part (b) of Theorem II.2.5 of Kazhdan and Patterson

Kazhdan and Patterson (*Metaplectic forms*, §II.2, pp. 126–127) prove part (b) of their
Theorem II.2.5 from a factorization of the space `V_θ` of the residues over a finite set `S` of
places. This module derives part (b) from the semilocal factorization
`KPThetaSemilocalWhittakerFactorizationProperties` and part (a)
(`exists_borelWhittakerCoefficient_ne_zero_of_exceptional`) by semilocal Kirillov uniqueness
(`kpSemilocalKirillovUniqueness`). It proves `KPThetaWhittakerCriteriaProperties` from
`KPThetaFiniteComponentProperties`, `KPExceptionalResidueProperties` and the semilocal
factorization (`kpThetaWhittakerCriteriaProperties_of_semilocalFactorization`), and
`KPThetaWhittakerCriteriaStatement` from the three corresponding statements
(`kpThetaWhittakerCriteria_of_semilocalFactorization`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open HarmonicAnalysis (UnitaryAdditiveCharacter)
open scoped Manifold TensorProduct

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open private borelWhittakerCoefficient_map_linear from
  Langlands.Covering.KazhdanPatterson.KPSemilocalWhittakerSpanning
open private kpStandardLocalCharacter exists_scale_kpStandardLocalCharacter from
  Langlands.Covering.KazhdanPatterson.KPThetaLocalWhittakerProof

universe u

section TensorFactor

variable {ι : Type*} [DecidableEq ι] {Vt : ι → Type*} [∀ i, AddCommGroup (Vt i)]
  [∀ i, Module ℂ (Vt i)]

/-- The operator acting by `A` on the factor at `i` of `⨂ᵢ Vᵢ` sends a pure tensor to the pure tensor
with the factor at `i` replaced by its image. -/
theorem map_mulSingle_tprod (i : ι) (A : Module.End ℂ (Vt i)) (y : ∀ j, Vt j) :
    PiTensorProduct.map (Pi.mulSingle i A) (PiTensorProduct.tprod ℂ y) =
      PiTensorProduct.tprod ℂ (Function.update y i (A (y i))) := by
  rw [PiTensorProduct.map_tprod]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    rw [Pi.mulSingle_eq_same, Function.update_self]
  · rw [Pi.mulSingle_eq_of_ne hj, Function.update_of_ne hj]
    rfl

/-- Operators on distinct factors of `⨂ᵢ Vᵢ` commute. -/
theorem map_mulSingle_commute {i j : ι} (hij : i ≠ j) (A : Module.End ℂ (Vt i))
    (B : Module.End ℂ (Vt j)) :
    PiTensorProduct.map (Pi.mulSingle i A) * PiTensorProduct.map (Pi.mulSingle j B) =
      PiTensorProduct.map (Pi.mulSingle j B) * PiTensorProduct.map (Pi.mulSingle i A) := by
  rw [← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
  congr 1
  exact (Pi.mulSingle_commute (f := fun k => Module.End ℂ (Vt k)) hij A B).eq

/-- The operator acting on the factor at `i` by a scalar `a` is multiplication by `a`. -/
theorem map_mulSingle_smul_one (i : ι) (a : ℂ) :
    PiTensorProduct.map (Pi.mulSingle i (a • (1 : Module.End ℂ (Vt i)))) = a • 1 := by
  ext y
  simp only [LinearMap.compMultilinearMap_apply, map_mulSingle_tprod, LinearMap.smul_apply,
    Module.End.one_apply]
  rw [MultilinearMap.map_update_smul, Function.update_eq_self]

/-- The operator acting on the factor at `i` by an operator that is multiplication by `a` is
multiplication by `a`. -/
theorem map_mulSingle_eq_smul_one (i : ι) (A : Module.End ℂ (Vt i)) (a : ℂ)
    (hA : ∀ x, A x = a • x) :
    PiTensorProduct.map (Pi.mulSingle i A) = a • 1 := by
  have h : A = a • 1 := LinearMap.ext fun x => by rw [hA]; rfl
  rw [h, map_mulSingle_smul_one]

/-- A representation of `G` on `⨂ⱼ Vⱼ` acting through a smooth representation on the factor at
`i` is smooth. -/
theorem isSmooth_of_map_mulSingle {G : Type*} [Group G] [TopologicalSpace G] (i : ι)
    (ρi : Representation ℂ G (Vt i)) (hρi : IsSmooth ρi)
    (ρT : Representation ℂ G (⨂[ℂ] j, Vt j))
    (hρT : ∀ g, ρT g = PiTensorProduct.map (Pi.mulSingle i (ρi g))) : IsSmooth ρT := by
  have htop : smoothVectors ρT = ⊤ := by
    rw [eq_top_iff, ← PiTensorProduct.span_tprod_eq_top, Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    obtain ⟨H, hH⟩ := hρi (y i)
    refine ⟨H, ?_⟩
    rw [fixedVectors, Representation.mem_invariants] at hH ⊢
    intro g
    have hg := hH g
    simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype] at hg ⊢
    rw [hρT, map_mulSingle_tprod, hg, Function.update_eq_self]
  intro x
  have hx : x ∈ smoothVectors ρT := htop ▸ Submodule.mem_top
  exact hx

/-- Scaling the operator on the factor at `i` scales the operator on `⨂ⱼ Vⱼ`. -/
theorem map_mulSingle_smul (i : ι) (A : Module.End ℂ (Vt i)) (a : ℂ) :
    PiTensorProduct.map (Pi.mulSingle i (a • A)) = a • PiTensorProduct.map (Pi.mulSingle i A) := by
  ext y
  simp only [LinearMap.compMultilinearMap_apply, map_mulSingle_tprod, LinearMap.smul_apply]
  rw [MultilinearMap.map_update_smul]

/-- **The rank-one operator on a factor.** For a linear form `μ` and a vector `y₀` of the factor
`V_{i₀}`, the operator on `⨂ⱼ Vⱼ` acting on the factor at `i₀` by `x ↦ μ x • y₀`. -/
def tensorFactorRankOne (i₀ : ι) (μ : Module.Dual ℂ (Vt i₀)) (y₀ : Vt i₀) :
    Module.End ℂ (⨂[ℂ] j, Vt j) :=
  PiTensorProduct.map (Pi.mulSingle i₀ (μ.smulRight y₀))

/-- `tensorFactorRankOne i₀ μ y₀` sends `⊗ⱼ zⱼ` to `μ z_{i₀}` times the pure tensor with the factor
at `i₀` replaced by `y₀`. -/
theorem tensorFactorRankOne_tprod (i₀ : ι) (μ : Module.Dual ℂ (Vt i₀)) (y₀ : Vt i₀)
    (z : ∀ j, Vt j) :
    tensorFactorRankOne i₀ μ y₀ (PiTensorProduct.tprod ℂ z) =
      μ (z i₀) • PiTensorProduct.tprod ℂ (Function.update z i₀ y₀) := by
  rw [tensorFactorRankOne, map_mulSingle_tprod, LinearMap.smulRight_apply,
    MultilinearMap.map_update_smul]

/-- `tensorFactorRankOne i₀ μ y₀` commutes with the operators on the other factors. -/
theorem tensorFactorRankOne_commute {i₀ j : ι} (hj : j ≠ i₀) (μ : Module.Dual ℂ (Vt i₀))
    (y₀ : Vt i₀) (B : Module.End ℂ (Vt j)) :
    tensorFactorRankOne i₀ μ y₀ * PiTensorProduct.map (Pi.mulSingle j B) =
      PiTensorProduct.map (Pi.mulSingle j B) * tensorFactorRankOne i₀ μ y₀ :=
  map_mulSingle_commute hj.symm _ _

/-- If `μ ∘ A = a • μ`, then `tensorFactorRankOne i₀ μ y₀` composed with the operator `A` on the
factor at `i₀` is `a • tensorFactorRankOne i₀ μ y₀`. -/
theorem tensorFactorRankOne_mul_self (i₀ : ι) (μ : Module.Dual ℂ (Vt i₀)) (y₀ : Vt i₀)
    (A : Module.End ℂ (Vt i₀)) (a : ℂ) (hA : ∀ x, μ (A x) = a * μ x) :
    tensorFactorRankOne i₀ μ y₀ * PiTensorProduct.map (Pi.mulSingle i₀ A) =
      a • tensorFactorRankOne i₀ μ y₀ := by
  ext z
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, LinearMap.smul_apply,
    map_mulSingle_tprod, tensorFactorRankOne_tprod, Function.update_self, Function.update_idem, hA,
    mul_smul]

/-- If a linear form `L` on `⨂ⱼ Vⱼ` satisfies `L ∘ tensorFactorRankOne i₀ μ (y i₀) = d • L` and
`L (⊗ⱼ yⱼ) ≠ 0`, then `μ` is a multiple of the linear form `x ↦ L (⊗ⱼ y'ⱼ)`, where `y'` is `y`
with the factor at `i₀` replaced by `x`. -/
theorem eq_smul_of_comp_tensorFactorRankOne (i₀ : ι) (μ : Module.Dual ℂ (Vt i₀))
    (L : Module.Dual ℂ (⨂[ℂ] j, Vt j)) (y : ∀ j, Vt j) (d : ℂ)
    (h : L ∘ₗ tensorFactorRankOne i₀ μ (y i₀) = d • L)
    (hL : L (PiTensorProduct.tprod ℂ y) ≠ 0) :
    μ = (d / L (PiTensorProduct.tprod ℂ y)) • (L ∘ₗ (PiTensorProduct.tprod ℂ).toLinearMap y i₀) := by
  ext x
  have hx := LinearMap.congr_fun h (PiTensorProduct.tprod ℂ (Function.update y i₀ x))
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, tensorFactorRankOne_tprod,
    Function.update_self, Function.update_idem, Function.update_eq_self, map_smul,
    smul_eq_mul] at hx
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, MultilinearMap.toLinearMap_apply,
    smul_eq_mul]
  field_simp
  linear_combination hx

omit [DecidableEq ι] in
/-- A linear form on `⨂ⱼ Vⱼ` that is nonzero somewhere is nonzero at a pure tensor. -/
theorem exists_tprod_apply_ne_zero (L : Module.Dual ℂ (⨂[ℂ] j, Vt j)) {y : ⨂[ℂ] j, Vt j}
    (hy : L y ≠ 0) : ∃ yt : ∀ j, Vt j, L (PiTensorProduct.tprod ℂ yt) ≠ 0 := by
  by_contra h
  push Not at h
  have hy0 : L y = 0 := by
    clear hy
    induction y using PiTensorProduct.induction_on with
    | smul_tprod a f => rw [map_smul, h f, smul_zero]
    | add x x' hx hx' => rw [map_add, hx, hx', add_zero]
  exact hy hy0

/-- If `L (⊗ⱼ yⱼ) ≠ 0`, then `x ↦ L (⊗ⱼ y'ⱼ)` (`y'` is `y` with the factor at `i` replaced by `x`)
is nonzero. -/
theorem comp_tprod_ne_zero (L : Module.Dual ℂ (⨂[ℂ] j, Vt j)) (y : ∀ j, Vt j)
    (hy : L (PiTensorProduct.tprod ℂ y) ≠ 0) (i : ι) :
    L ∘ₗ (PiTensorProduct.tprod ℂ).toLinearMap y i ≠ 0 := by
  intro h
  apply hy
  have h' := LinearMap.congr_fun h (y i)
  rwa [LinearMap.comp_apply, MultilinearMap.toLinearMap_apply, Function.update_eq_self,
    LinearMap.zero_apply] at h'

section Equivariance

variable {N : Type*} (c : N → ℂ) (T : N → Module.End ℂ (⨂[ℂ] j, Vt j))

/-- If `L` transforms by `c` under operators `T u` acting on the factor at `w ≠ i₀`, so does
`L ∘ tensorFactorRankOne i₀ μ y₀`. -/
theorem comp_tensorFactorRankOne_apply_of_ne {i₀ w : ι} (hw : w ≠ i₀)
    (B : N → Module.End ℂ (Vt w)) (hT : ∀ u, T u = PiTensorProduct.map (Pi.mulSingle w (B u)))
    (μ : Module.Dual ℂ (Vt i₀)) (y₀ : Vt i₀) (L : Module.Dual ℂ (⨂[ℂ] j, Vt j))
    (hL : ∀ u x, L (T u x) = c u * L x) (u : N) (x : ⨂[ℂ] j, Vt j) :
    (L ∘ₗ tensorFactorRankOne i₀ μ y₀) (T u x) = c u * (L ∘ₗ tensorFactorRankOne i₀ μ y₀) x := by
  have h := LinearMap.congr_fun (tensorFactorRankOne_commute hw μ y₀ (B u)) x
  rw [Module.End.mul_apply, Module.End.mul_apply, ← hT] at h
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h, hL]

/-- If `μ` transforms by `c` under operators `A u` on the factor at `i₀`, then for every `L`,
`L ∘ tensorFactorRankOne i₀ μ y₀` transforms by `c` under the induced operators on `⨂ⱼ Vⱼ`. -/
theorem comp_tensorFactorRankOne_apply_self (i₀ : ι) (A : N → Module.End ℂ (Vt i₀))
    (hT : ∀ u, T u = PiTensorProduct.map (Pi.mulSingle i₀ (A u)))
    (μ : Module.Dual ℂ (Vt i₀)) (hμ : ∀ u x, μ (A u x) = c u * μ x) (y₀ : Vt i₀)
    (L : Module.Dual ℂ (⨂[ℂ] j, Vt j)) (u : N) (x : ⨂[ℂ] j, Vt j) :
    (L ∘ₗ tensorFactorRankOne i₀ μ y₀) (T u x) = c u * (L ∘ₗ tensorFactorRankOne i₀ μ y₀) x := by
  have h := LinearMap.congr_fun (tensorFactorRankOne_mul_self i₀ μ y₀ (A u) (c u) (hμ u)) x
  rw [Module.End.mul_apply, LinearMap.smul_apply, ← hT] at h
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h, map_smul, smul_eq_mul]

/-- If `L` transforms by `c` under operators `T u` acting by `A u` on the factor at `i₀`, then for
every `y`, `x ↦ L (⊗ⱼ y'ⱼ)` (`y'` is `y` with the factor at `i₀` replaced by `x`) transforms by
`c` under the `A u`. -/
theorem comp_tprod_apply (i₀ : ι) (A : N → Module.End ℂ (Vt i₀))
    (hT : ∀ u, T u = PiTensorProduct.map (Pi.mulSingle i₀ (A u)))
    (L : Module.Dual ℂ (⨂[ℂ] j, Vt j)) (hL : ∀ u x, L (T u x) = c u * L x) (y : ∀ j, Vt j)
    (u : N) (x : Vt i₀) :
    (L ∘ₗ (PiTensorProduct.tprod ℂ).toLinearMap y i₀) (A u x) =
      c u * (L ∘ₗ (PiTensorProduct.tprod ℂ).toLinearMap y i₀) x := by
  have h := hL u (PiTensorProduct.tprod ℂ (Function.update y i₀ x))
  rw [hT, map_mulSingle_tprod, Function.update_self, Function.update_idem] at h
  rw [LinearMap.comp_apply, LinearMap.comp_apply, MultilinearMap.toLinearMap_apply,
    MultilinearMap.toLinearMap_apply, h]

end Equivariance

end TensorFactor

section MirabolicKernel

variable {ι : Type*} {F : ι → Type u} [∀ i, Field (F i)] {r n : ℕ}
  {σ : ∀ i, CentralTwoCocycle (GeneralLinear (r + 1) (F i)) (rootsOfUnity n (F i))}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : ∀ i, Representation ℂ (σ i).Extension V}
  {ℓ : Module.Dual ℂ V}

/-- A linear form vanishes on its semilocal Kirillov kernel. -/
theorem apply_eq_zero_of_mem_kpSemilocalMirabolicKernel {y : V}
    (hy : y ∈ kpSemilocalMirabolicKernel σ ρ ℓ) : ℓ y = 0 :=
  hy 1 (Submonoid.one_mem _)

/-- The semilocal Kirillov kernel is stable under the mirabolic preimages. -/
theorem apply_mem_kpSemilocalMirabolicKernel {i : ι} {p : (σ i).Extension}
    (hp : p ∈ kpMirabolicPreimage (σ i)) {y : V} (hy : y ∈ kpSemilocalMirabolicKernel σ ρ ℓ) :
    ρ i p y ∈ kpSemilocalMirabolicKernel σ ρ ℓ := by
  intro a ha
  exact hy (a * ρ i p) (Submonoid.mul_mem _ ha
    (Submonoid.subset_closure (Set.mem_iUnion.2 ⟨i, ⟨⟨p, hp⟩, rfl⟩⟩)))

end MirabolicKernel

section DualTensor

variable {G : Type*} [Group G] {V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M]
  [Module ℂ M]

/-- If `μ (ρ g v) = a * μ v` for all `v`, then the linear form `v ⊗ m ↦ μ v * m' m` on `V ⊗ M`
transforms by `a` under `ρ g ⊗ 1`. -/
theorem dualDistrib_firstFactor_apply (ρ : Representation ℂ G V) (μ : Module.Dual ℂ V)
    (m' : Module.Dual ℂ M) (g : G) (a : ℂ) (hμ : ∀ v, μ (ρ g v) = a * μ v) (x : V ⊗[ℂ] M) :
    TensorProduct.dualDistrib ℂ V M (μ ⊗ₜ m') (BinaryTensor.firstFactor ρ M g x) =
      a * TensorProduct.dualDistrib ℂ V M (μ ⊗ₜ m') x := by
  induction x using TensorProduct.inductionOn with
  | tmul v m =>
    rw [BinaryTensor.firstFactor_tmul, TensorProduct.dualDistrib_apply,
      TensorProduct.dualDistrib_apply, hμ, mul_assoc]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, mul_add]

/-- A nonzero vector of a complex vector space has a linear form that is nonzero on it. -/
theorem exists_dual_apply_ne_zero {m : M} (hm : m ≠ 0) : ∃ m' : Module.Dual ℂ M, m' m ≠ 0 := by
  by_contra h
  push Not at h
  exact hm ((Module.forall_dual_apply_eq_zero_iff ℂ m).1 h)

/-- A submodule spanned by one nonzero vector has rank `1`. -/
theorem rank_eq_one_of_eq_span_singleton {W : Submodule ℂ M} {f : M} (h : W = ℂ ∙ f)
    (hf : f ≠ 0) : Module.rank ℂ W = 1 := by
  subst h
  rw [rank_span_set ((linearIndepOn_singleton_iff ℂ (v := id)).2 hf), Cardinal.mk_singleton]

/-- A vector at which a homogeneous function (`f (a • x) = a * f x`) is nonzero is nonzero. -/
theorem ne_zero_of_apply_ne_zero_of_map_smul (f : M → ℂ) (hf : ∀ (a : ℂ) x, f (a • x) = a * f x)
    {x : M} (hx : f x ≠ 0) : x ≠ 0 := by
  rintro rfl
  apply hx
  rw [← zero_smul ℂ (0 : M), hf, zero_mul]

/-- A property of vectors that holds on a set and at `0`, and is stable under sums and scalar
multiples, holds on the span of the set. -/
theorem forall_mem_span_of_forall {T : Set M} (p : M → Prop) (h0 : p 0)
    (hadd : ∀ x y, p x → p y → p (x + y)) (hsmul : ∀ (a : ℂ) x, p x → p (a • x))
    (hT : ∀ x ∈ T, p x) {x : M} (hx : x ∈ Submodule.span ℂ T) : p x :=
  Submodule.span_induction hT h0 (fun x y _ _ => hadd x y) (fun a x _ => hsmul a x) hx

end DualTensor

section Places

variable {K : Type u} [Field K] [NumberField K]

/-- Only finitely many finite places `v` of a number field have `|n|_v ≠ 1`, for `n ≠ 0`: these are
the prime ideals dividing `n`. -/
theorem finite_setOf_adicAbv_natCast_ne_one {n : ℕ} (hn : n ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | HeightOneSpectrum.adicAbv K v (n : K) ≠ 1}.Finite := by
  have hI : Ideal.span {(n : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hn
  refine (Ideal.finite_factors hI).subset fun v hv => ?_
  simp only [Set.mem_ofPred_eq] at hv ⊢
  rw [Ideal.dvd_span_singleton]
  by_contra h
  apply hv
  have h1 := v.adicAbv_coe_eq_one_iff (K := K)
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v) (n : 𝓞 K)
  rw [map_natCast] at h1
  exact h1.2 h

/-- At a finite place `v` of `K`, the Whittaker functionals on a representation of a cover of
`GL_{r+1}(K_v)` for any two nontrivial characters of `K_v` form spaces of the same dimension: every
nontrivial character of `K_v` is `x ↦ ψ₀ (a * x)` for a unit `a`, where `ψ₀` is the component at
`v` of the standard character of `𝔸_K` (`rank_kpWhittakerFunctionals_scale`). -/
theorem rank_kpWhittakerFunctionals_eq_of_finitePlace (v : HeightOneSpectrum (𝓞 K)) {r n : ℕ}
    {σ : CentralTwoCocycle (GeneralLinear (r + 1) (HeightOneSpectrum.adicAbv K v).Completion)
      (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion)}
    (D : LocalSplitData (projection σ)) (hn : (n : (HeightOneSpectrum.adicAbv K v).Completion) ≠ 0)
    (ψ₁ ψ₂ : UnitaryAdditiveCharacter (HeightOneSpectrum.adicAbv K v).Completion)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ σ.Extension V) :
    Module.rank ℂ (kpWhittakerFunctionals σ D hn ψ₁ π) =
      Module.rank ℂ (kpWhittakerFunctionals σ D hn ψ₂ π) := by
  obtain ⟨a₁, ha₁⟩ := exists_scale_kpStandardLocalCharacter v ψ₁
  obtain ⟨a₂, ha₂⟩ := exists_scale_kpStandardLocalCharacter v ψ₂
  let rankFor (χ : UnitaryAdditiveCharacter (HeightOneSpectrum.adicAbv K v).Completion) :=
    Module.rank ℂ (kpWhittakerFunctionals σ D hn χ π)
  change rankFor ψ₁ = rankFor ψ₂
  calc rankFor ψ₁ = rankFor ((kpStandardLocalCharacter v).scale a₁) := congrArg rankFor ha₁.symm
    _ = rankFor (kpStandardLocalCharacter v) :=
      (rank_kpWhittakerFunctionals_scale D hn (kpStandardLocalCharacter v) a₁ π).symm
    _ = rankFor ((kpStandardLocalCharacter v).scale a₂) :=
      rank_kpWhittakerFunctionals_scale D hn (kpStandardLocalCharacter v) a₂ π
    _ = rankFor ψ₂ := congrArg rankFor ha₂

end Places

section Coordinates

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

/-- The coordinate at `v` of the image of an element `p` of the local cover at `v`. -/
theorem placeCoordinate_kpFinitePlaceAdelicEmbedding_of_ne (v : HeightOneSpectrum (𝓞 K))
    (p : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
    {w : KTheory.NumberFieldPlace K} (hw : w ≠ .inl v) :
    (D₀).placeCoordinate w (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs p) =
      1 := by
  rw [RestrictedProductCocycleData.placeCoordinate_apply]
  exact kpFinitePlaceAdelicEmbedding_right_of_ne hζ c hc ρ hJ s hs v p hw

/-- Every element of `GL_{r+1}(K_v)` is the coordinate at `v` of the image of an element of the
local cover at `v`. -/
theorem exists_placeCoordinate_kpFinitePlaceAdelicEmbedding_eq (v : HeightOneSpectrum (𝓞 K))
    (y : GeneralLinear (r + 1) (placeCompletion K (.inl v))) :
    ∃ p : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension,
      (D₀).placeCoordinate (.inl v)
        (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs p) = y := by
  classical
  refine ⟨WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs
    (NormalizedTwoCocycle.Extension.sectionMap ((D₀).localCocycle (.inl v)) y), ?_⟩
  change (D₀).placeCoordinate (.inl v) ((D₀).localEmbedding (.inl v)
    ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs).symm
      (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs
        (NormalizedTwoCocycle.Extension.sectionMap ((D₀).localCocycle (.inl v)) y)))) = y
  rw [MulEquiv.symm_apply_apply, RestrictedProductCocycleData.placeCoordinate_localEmbedding,
    NormalizedTwoCocycle.Extension.projection_sectionMap]

/-- An element `p` of the local cover at `v` lies in the preimage of the mirabolic subgroup when
the coordinate at `v` of its image in the adelic cover is mirabolic. -/
theorem mem_kpMirabolicPreimage_of_placeCoordinate (v : HeightOneSpectrum (𝓞 K))
    (p : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
    (hp : (D₀).placeCoordinate (.inl v)
        (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs p) ∈
      GeneralLinear.mirabolic r (placeCompletion K (.inl v))) :
    p ∈ kpMirabolicPreimage (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) := by
  rw [RestrictedProductCocycleData.placeCoordinate_apply,
    kpFinitePlaceAdelicEmbedding_right_self] at hp
  exact hp

/-- Let `S` be a finite set of finite places and `H v` a subgroup of `GL_{r+1}(K_v)` for each `v`.
A property `Q` of elements of the adelic cover that holds at the elements with trivial coordinates
at the places of `S`, and that is preserved by right multiplication by `j_v p` for `v ∈ S` and `p`
in the local cover at `v` with `j_v p` over `H v` at `v`, holds at every element whose coordinate
at each `v ∈ S` lies in `H v`. -/
theorem forall_of_placeCoordinate_mem (S : Finset (HeightOneSpectrum (𝓞 K)))
    (H : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (GeneralLinear (r + 1) (placeCompletion K (.inl v))))
    (Q : (D₀).cocycle.Extension → Prop)
    (h1 : ∀ e, (∀ v ∈ S, (D₀).placeCoordinate (.inl v) e = 1) → Q e)
    (hmul : ∀ v ∈ S, ∀ p : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension,
      (D₀).placeCoordinate (.inl v)
          (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs p) ∈ H v →
        ∀ e, Q e → Q (e * WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs p))
    (e : (D₀).cocycle.Extension)
    (he : ∀ v ∈ S, (D₀).placeCoordinate (.inl v) e ∈ H v) : Q e := by
  classical
  induction S using Finset.induction_on generalizing Q e with
  | empty => exact h1 e (fun v hv => absurd hv (Finset.notMem_empty v))
  | insert a S' ha ih =>
    -- For `x` with coordinate in `H a` at `a`, choose `p x` with `j_a (p x)` over that coordinate.
    choose p hp using fun x : (D₀).cocycle.Extension =>
      exists_placeCoordinate_kpFinitePlaceAdelicEmbedding_eq hζ c hc ρ hJ s hs a
        ((D₀).placeCoordinate (.inl a) x)
    set j := WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ a c hc ρ hJ s hs
    have hlift : ∀ x : (D₀).cocycle.Extension, (D₀).placeCoordinate (.inl a) x ∈ H a →
        Q (x * (j (p x))⁻¹) → Q x := by
      intro x hx hQ
      have h := hmul a (Finset.mem_insert_self a S') (p x) (by rw [hp x]; exact hx) _ hQ
      rwa [inv_mul_cancel_right] at h
    have hcoord : ∀ x : (D₀).cocycle.Extension, ∀ w ∈ S',
        (D₀).placeCoordinate (.inl w) (x * (j (p x))⁻¹) = (D₀).placeCoordinate (.inl w) x := by
      intro x w hw
      have hwa : (.inl w : KTheory.NumberFieldPlace K) ≠ .inl a := fun h =>
        ha (Sum.inl_injective h ▸ hw)
      rw [map_mul, map_inv, placeCoordinate_kpFinitePlaceAdelicEmbedding_of_ne hζ c hc ρ hJ s hs a
        _ hwa, inv_one, mul_one]
    refine ih (fun x => (D₀).placeCoordinate (.inl a) x ∈ H a → Q x) ?_ ?_ e
      (fun v hv => he v (Finset.mem_insert_of_mem hv)) (he a (Finset.mem_insert_self a S'))
    · intro x hx hxa
      refine hlift x hxa (h1 _ fun w hw => ?_)
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rw [map_mul, map_inv, hp x, mul_inv_cancel]
      · rw [hcoord x w hw]
        exact hx w hw
    · intro v hv q hq x hQ hxa
      have hva : (.inl a : KTheory.NumberFieldPlace K) ≠ .inl v := fun h =>
        ha (Sum.inl_injective h ▸ hv)
      have hxa' : (D₀).placeCoordinate (.inl a) x ∈ H a := by
        rwa [map_mul, placeCoordinate_kpFinitePlaceAdelicEmbedding_of_ne hζ c hc ρ hJ s hs v _ hva,
          mul_one] at hxa
      exact hmul v (Finset.mem_insert_of_mem hv) q hq x (hQ hxa')

end Coordinates

section Realization

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ}
  {hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K v))}
  {ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker →* rootsOfUnity n K}
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (placeCompletion K v))}
  {hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings v)}
  {s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension}
  {hs : ∀ v (x : J v), (s v x).right = x.val}

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  {ε : rootsOfUnity n K →* ℂˣ} {hε : Function.Injective ε}
  {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} {S : Finset (HeightOneSpectrum (𝓞 K))}
open Classical in
private theorem kpRealizationTensorRep_apply_classical
    (R : ∀ w : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω w) (v : S)
    (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension) :
    kpRealizationTensorRep R v g =
      PiTensorProduct.map (Pi.mulSingle (M := fun w : S => Module.End ℂ (R w).space.obj) v
        ((R v).space.obj.obj.ρ g)) :=
  rfl

/-- The action of the local cover at `v` on `⊗_{w ∈ S} V(R w)` is the action of `R v` on the
factor at `v`. -/
theorem kpRealizationTensorRep_apply [DecidableEq S]
    (R : ∀ w : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω w) (v : S)
    (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension) :
    kpRealizationTensorRep R v g =
      PiTensorProduct.map (Pi.mulSingle (M := fun w : S => Module.End ℂ (R w).space.obj) v
        ((R v).space.obj.obj.ρ g)) := by
  refine (kpRealizationTensorRep_apply_classical R v g).trans (congrArg PiTensorProduct.map ?_)
  congr
  exact Subsingleton.elim _ _

/-- The action of the local cover at `v` on `⊗_{w ∈ S} V(R w)` is smooth. -/
theorem isSmooth_kpRealizationTensorRep
    (R : ∀ w : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω w) (v : S) :
    letI := (R v).Dv.topology
    IsSmooth (kpRealizationTensorRep R v) := by
  classical
  let := (R v).Dv.topology
  exact isSmooth_of_map_mulSingle (Vt := fun w : S => (R w).space.obj) v
    (R v).space.obj.obj.ρ (R v).space.obj.property _ (kpRealizationTensorRep_apply R v)

/-- The central elements `μ_n` act on `⊗_{w ∈ S} V(R w)` through the coefficient character. -/
theorem kpRealizationTensorRep_inl
    (R : ∀ w : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω w) (v : S)
    (a : rootsOfUnity n (HeightOneSpectrum.adicAbv K (v : HeightOneSpectrum (𝓞 K))).Completion)
    (y : KPRealizationTensorSpace R) :
    kpRealizationTensorRep R v
        (NormalizedTwoCocycle.Extension.inl (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
          a) y =
      ((kpFinitePlaceCoefficientCharacter hζ v ε hε).val a : ℂ) • y := by
  classical
  refine (congrArg (fun T : Module.End ℂ (KPRealizationTensorSpace R) => T y)
    (kpRealizationTensorRep_apply R v _)).trans ?_
  have hA : ∀ x, (R v).space.obj.obj.ρ
      (NormalizedTwoCocycle.Extension.inl (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
        a) x = ((kpFinitePlaceCoefficientCharacter hζ v ε hε).val a : ℂ) • x :=
    (R v).space.property a
  exact congrArg (fun T : Module.End ℂ (KPRealizationTensorSpace R) => T y)
    (map_mulSingle_eq_smul_one (Vt := fun w : S => (R w).space.obj) v _ _ hA)

/-- The actions of the local covers at distinct places on `⊗_{w ∈ S} V(R w)` commute. -/
theorem kpRealizationTensorRep_commute
    (R : ∀ w : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω w) {v w : S} (hvw : v ≠ w)
    (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
    (h : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w c hc ρ).Extension) :
    (kpRealizationTensorRep R v g * kpRealizationTensorRep R w h :
        Module.End ℂ (KPRealizationTensorSpace R)) =
      kpRealizationTensorRep R w h * kpRealizationTensorRep R v g := by
  classical
  refine (congrArg₂ (· * ·) (kpRealizationTensorRep_apply R v g)
    (kpRealizationTensorRep_apply R w h)).trans ?_
  refine (map_mulSingle_commute (Vt := fun w : S => (R w).space.obj) hvw _ _).trans ?_
  exact (congrArg₂ (· * ·) (kpRealizationTensorRep_apply R w h)
    (kpRealizationTensorRep_apply R v g)).symm

/-- The operator on `⊗_{w ∈ S} V(R w)` acting on the factor at `v₀` by `x ↦ μ x • y₀`
(`tensorFactorRankOne`). -/
abbrev kpRealizationTensorRankOne [DecidableEq S]
    (R : ∀ w : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω w) (v₀ : S)
    (μ : Module.Dual ℂ (R v₀).space.obj) (y₀ : (R v₀).space.obj) :
    Module.End ℂ (KPRealizationTensorSpace R) :=
  tensorFactorRankOne (Vt := fun w : S => (R w).space.obj) v₀ μ y₀

/-- Composing a Whittaker functional for the action at `w` with the rank-one operator on the
factor at another place `v₀` gives a Whittaker functional for the action at `w`. -/
theorem comp_kpRealizationTensorRankOne_mem_of_ne [DecidableEq S]
    (R : ∀ w : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω w) {v₀ w : S} (hw : w ≠ v₀)
    (μ : Module.Dual ℂ (R v₀).space.obj) (y₀ : (R v₀).space.obj)
    (ψw : UnitaryAdditiveCharacter
      (HeightOneSpectrum.adicAbv K (w : HeightOneSpectrum (𝓞 K))).Completion)
    {L : Module.Dual ℂ (KPRealizationTensorSpace R)}
    (hL : L ∈ kpWhittakerFunctionals (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w c hc ρ)
      (R w).Dv (kpFinitePlace_natCast_ne_zero (w : HeightOneSpectrum (𝓞 K))) ψw (kpRealizationTensorRep R w)) :
    L ∘ₗ kpRealizationTensorRankOne R v₀ μ y₀ ∈
      kpWhittakerFunctionals (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w c hc ρ)
        (R w).Dv (kpFinitePlace_natCast_ne_zero (w : HeightOneSpectrum (𝓞 K))) ψw (kpRealizationTensorRep R w) := by
  rw [mem_kpWhittakerFunctionals] at hL ⊢
  have key := comp_tensorFactorRankOne_apply_of_ne (Vt := fun w : S => (R w).space.obj) _
    (fun u : kpWhittakerSubgroup (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w c hc ρ)
      (R w).Dv (kpFinitePlace_natCast_ne_zero (w : HeightOneSpectrum (𝓞 K))) =>
        kpRealizationTensorRep R w u.val) hw
    (fun u => (R w).space.obj.obj.ρ u.val) (fun u => kpRealizationTensorRep_apply R w u.val)
    μ y₀ L hL
  intro u x
  exact key u x

/-- Composing any linear form with the rank-one operator `x ↦ μ x • y₀` on the factor at `v₀`, for
a Whittaker functional `μ` of `V(R v₀)`, gives a Whittaker functional for the action at `v₀`. -/
theorem comp_kpRealizationTensorRankOne_mem_self [DecidableEq S]
    (R : ∀ w : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω w) (v₀ : S)
    (ψ₀ : UnitaryAdditiveCharacter
      (HeightOneSpectrum.adicAbv K (v₀ : HeightOneSpectrum (𝓞 K))).Completion)
    {μ : Module.Dual ℂ (R v₀).space.obj}
    (hμ : μ ∈ kpWhittakerFunctionals (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v₀ c hc ρ)
      (R v₀).Dv (kpFinitePlace_natCast_ne_zero (v₀ : HeightOneSpectrum (𝓞 K))) ψ₀ (R v₀).space.obj.obj.ρ)
    (y₀ : (R v₀).space.obj) (L : Module.Dual ℂ (KPRealizationTensorSpace R)) :
    L ∘ₗ kpRealizationTensorRankOne R v₀ μ y₀ ∈
      kpWhittakerFunctionals (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v₀ c hc ρ)
        (R v₀).Dv (kpFinitePlace_natCast_ne_zero (v₀ : HeightOneSpectrum (𝓞 K))) ψ₀ (kpRealizationTensorRep R v₀) := by
  rw [mem_kpWhittakerFunctionals] at hμ ⊢
  have key := comp_tensorFactorRankOne_apply_self (Vt := fun w : S => (R w).space.obj) _
    (fun u : kpWhittakerSubgroup (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v₀ c hc ρ)
      (R v₀).Dv (kpFinitePlace_natCast_ne_zero (v₀ : HeightOneSpectrum (𝓞 K))) =>
        kpRealizationTensorRep R v₀ u.val) v₀
    (fun u => (R v₀).space.obj.obj.ρ u.val) (fun u => kpRealizationTensorRep_apply R v₀ u.val)
    μ hμ y₀ L
  intro u x
  exact key u x

/-- For a Whittaker functional `L` for the action at `v₀` and `y ∈ ∏_w V(R w)`, the linear form
`x ↦ L (⊗_w y'_w)` on `V(R v₀)`, where `y'` is `y` with the factor at `v₀` replaced by `x`, is a
Whittaker functional. -/
theorem comp_tprod_mem_kpWhittakerFunctionals [DecidableEq S]
    (R : ∀ w : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω w) (v₀ : S)
    (ψ₀ : UnitaryAdditiveCharacter
      (HeightOneSpectrum.adicAbv K (v₀ : HeightOneSpectrum (𝓞 K))).Completion)
    {L : Module.Dual ℂ (KPRealizationTensorSpace R)}
    (hL : L ∈ kpWhittakerFunctionals (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v₀ c hc ρ)
      (R v₀).Dv (kpFinitePlace_natCast_ne_zero (v₀ : HeightOneSpectrum (𝓞 K))) ψ₀ (kpRealizationTensorRep R v₀))
    (y : ∀ w : S, (R w).space.obj) :
    L ∘ₗ (PiTensorProduct.tprod ℂ).toLinearMap y v₀ ∈
      kpWhittakerFunctionals (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v₀ c hc ρ)
        (R v₀).Dv (kpFinitePlace_natCast_ne_zero (v₀ : HeightOneSpectrum (𝓞 K))) ψ₀ (R v₀).space.obj.obj.ρ := by
  rw [mem_kpWhittakerFunctionals] at hL ⊢
  have key := comp_tprod_apply (Vt := fun w : S => (R w).space.obj) _
    (fun u : kpWhittakerSubgroup (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v₀ c hc ρ)
      (R v₀).Dv (kpFinitePlace_natCast_ne_zero (v₀ : HeightOneSpectrum (𝓞 K))) =>
        kpRealizationTensorRep R v₀ u.val) v₀
    (fun u => (R v₀).space.obj.obj.ρ u.val) (fun u => kpRealizationTensorRep_apply R v₀ u.val) L
    hL y
  intro u x
  exact key u x

/-- Composing a Whittaker functional `L` for the actions at all places of `S` with the rank-one
operator `x ↦ μ x • y₀` on the factor at `v₀`, for a Whittaker functional `μ` of `V(R v₀)`, gives a
Whittaker functional for the action at every place of `S`. -/
theorem comp_kpRealizationTensorRankOne_mem [DecidableEq S]
    (R : ∀ w : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω w) (v₀ : S)
    (ψ' : ∀ w : S, UnitaryAdditiveCharacter
      (HeightOneSpectrum.adicAbv K (w : HeightOneSpectrum (𝓞 K))).Completion)
    {μ : Module.Dual ℂ (R v₀).space.obj}
    (hμ : μ ∈ kpWhittakerFunctionals (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v₀ c hc ρ)
      (R v₀).Dv (kpFinitePlace_natCast_ne_zero (v₀ : HeightOneSpectrum (𝓞 K))) (ψ' v₀)
      (R v₀).space.obj.obj.ρ)
    (y₀ : (R v₀).space.obj) {L : Module.Dual ℂ (KPRealizationTensorSpace R)}
    (hL : ∀ w : S, L ∈ kpWhittakerFunctionals
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w c hc ρ) (R w).Dv
      (kpFinitePlace_natCast_ne_zero (w : HeightOneSpectrum (𝓞 K))) (ψ' w)
      (kpRealizationTensorRep R w)) (w : S) :
    L ∘ₗ kpRealizationTensorRankOne R v₀ μ y₀ ∈ kpWhittakerFunctionals
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w c hc ρ) (R w).Dv
      (kpFinitePlace_natCast_ne_zero (w : HeightOneSpectrum (𝓞 K))) (ψ' w)
      (kpRealizationTensorRep R w) := by
  rcases eq_or_ne w v₀ with rfl | hw
  · exact comp_kpRealizationTensorRankOne_mem_self R w (ψ' w) hμ y₀ L
  · exact comp_kpRealizationTensorRankOne_mem_of_ne R hw μ y₀ (ψ' w) (hL w)

/-- **Semilocal Kirillov uniqueness on `⊗_{w ∈ S} V(R w)`** (`kpSemilocalKirillovUniqueness`): a
linear form `μ'` that is a Whittaker functional for the action at every place of `S` and vanishes
on the semilocal Kirillov kernel of another such form `L` is a multiple of `L`. -/
theorem exists_eq_smul_of_kpSemilocalMirabolicKernel
    (R : ∀ w : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω w)
    (ψ' : ∀ w : S, UnitaryAdditiveCharacter
      (HeightOneSpectrum.adicAbv K (w : HeightOneSpectrum (𝓞 K))).Completion)
    {L μ' : Module.Dual ℂ (KPRealizationTensorSpace R)}
    (hL : ∀ w : S, L ∈ kpWhittakerFunctionals
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w c hc ρ) (R w).Dv
      (kpFinitePlace_natCast_ne_zero (w : HeightOneSpectrum (𝓞 K))) (ψ' w)
      (kpRealizationTensorRep R w))
    (hμ' : ∀ w : S, μ' ∈ kpWhittakerFunctionals
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w c hc ρ) (R w).Dv
      (kpFinitePlace_natCast_ne_zero (w : HeightOneSpectrum (𝓞 K))) (ψ' w)
      (kpRealizationTensorRep R w))
    (hvan : ∀ t ∈ kpSemilocalMirabolicKernel
        (fun w : S => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w c hc ρ)
        (kpRealizationTensorRep R) L, μ' t = 0) :
    ∃ d : ℂ, μ' = d • L :=
  kpSemilocalKirillovUniqueness S
    (fun w : S => (HeightOneSpectrum.adicAbv K (w : HeightOneSpectrum (𝓞 K))).Completion) r n
    (fun w : S => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w c hc ρ)
    (fun w : S => (R w).Dv) (fun w : S => kpFinitePlace_natCast_ne_zero (w : HeightOneSpectrum (𝓞 K)))
    (fun w : S => (kpFinitePlaceCoefficientCharacter hζ w ε hε).val) ψ'
    (KPRealizationTensorSpace R) (kpRealizationTensorRep R)
    (fun w => isSmooth_kpRealizationTensorRep R w)
    (fun w a y => kpRealizationTensorRep_inl R w a y)
    (fun _ _ hvw g h => kpRealizationTensorRep_commute R hvw g h) L μ' hL hμ' hvan

/-- **The Whittaker functionals at a place of `S`, by semilocal Kirillov uniqueness.** Let `L` be a
linear form on `⊗_{w ∈ S} V(R w)` that is a Whittaker functional for the action at every `w ∈ S`
(for characters `ψ' w`), with `L (⊗_w y_w) ≠ 0`. Suppose that every linear form that is a
Whittaker functional for the action at every `w ∈ S` vanishes on the semilocal Kirillov kernel of
`L`. Then at each
`v₀ ∈ S` the Whittaker functionals on `V(R v₀)` for `ψ' v₀` are the multiples of
`x ↦ L (⊗_w y'_w)`, where `y'` is `y` with the factor at `v₀` replaced by `x`. -/
theorem kpWhittakerFunctionals_eq_span_of_forall_kernel [DecidableEq S]
    (R : ∀ w : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω w) (v₀ : S)
    (ψ' : ∀ w : S, UnitaryAdditiveCharacter
      (HeightOneSpectrum.adicAbv K (w : HeightOneSpectrum (𝓞 K))).Completion)
    {L : Module.Dual ℂ (KPRealizationTensorSpace R)}
    (hL : ∀ w : S, L ∈ kpWhittakerFunctionals
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w c hc ρ) (R w).Dv
      (kpFinitePlace_natCast_ne_zero (w : HeightOneSpectrum (𝓞 K))) (ψ' w)
      (kpRealizationTensorRep R w))
    (y : ∀ w : S, (R w).space.obj) (hy : L (PiTensorProduct.tprod ℂ y) ≠ 0)
    (hvan : ∀ μ' : Module.Dual ℂ (KPRealizationTensorSpace R),
      (∀ w : S, μ' ∈ kpWhittakerFunctionals
        (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w c hc ρ) (R w).Dv
        (kpFinitePlace_natCast_ne_zero (w : HeightOneSpectrum (𝓞 K))) (ψ' w)
        (kpRealizationTensorRep R w)) →
      ∀ t ∈ kpSemilocalMirabolicKernel
        (fun w : S => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w c hc ρ)
        (kpRealizationTensorRep R) L, μ' t = 0) :
    kpWhittakerFunctionals (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v₀ c hc ρ)
        (R v₀).Dv (kpFinitePlace_natCast_ne_zero (v₀ : HeightOneSpectrum (𝓞 K))) (ψ' v₀)
        (R v₀).space.obj.obj.ρ =
      ℂ ∙ (L ∘ₗ (PiTensorProduct.tprod ℂ).toLinearMap y v₀) := by
  refine le_antisymm (fun μ hμ => ?_) ?_
  · have hall := comp_kpRealizationTensorRankOne_mem R v₀ ψ' hμ (y v₀) hL
    have hv := hvan _ hall
    have hex := exists_eq_smul_of_kpSemilocalMirabolicKernel R ψ' hL hall hv
    obtain ⟨d, hd⟩ := hex
    have key := eq_smul_of_comp_tensorFactorRankOne (Vt := fun w : S => (R w).space.obj) v₀ μ L y d
      hd hy
    rw [key]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact comp_tprod_mem_kpWhittakerFunctionals R v₀ (ψ' v₀) (hL v₀) y

/-- **Rank one at a place of `S` from semilocal Kirillov uniqueness.** Let `L ≠ 0` be a linear form
on `⊗_{w ∈ S} V(R w)` that is a Whittaker functional for the action at every `w ∈ S` (for
characters `ψ' w`), and suppose that every linear form that is a Whittaker functional for the
action at every `w ∈ S` vanishes on the semilocal Kirillov kernel of `L`. Then at each `v₀ ∈ S`
the Whittaker functionals on `V(R v₀)` for `ψ' v₀` form a space of dimension `1`. -/
theorem rank_kpWhittakerFunctionals_eq_one_of_forall_kernel [DecidableEq S]
    (R : ∀ w : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω w) (v₀ : S)
    (ψ' : ∀ w : S, UnitaryAdditiveCharacter
      (HeightOneSpectrum.adicAbv K (w : HeightOneSpectrum (𝓞 K))).Completion)
    {L : Module.Dual ℂ (KPRealizationTensorSpace R)}
    (hL : ∀ w : S, L ∈ kpWhittakerFunctionals
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w c hc ρ) (R w).Dv
      (kpFinitePlace_natCast_ne_zero (w : HeightOneSpectrum (𝓞 K))) (ψ' w)
      (kpRealizationTensorRep R w))
    {y : KPRealizationTensorSpace R} (hy : L y ≠ 0)
    (hvan : ∀ μ' : Module.Dual ℂ (KPRealizationTensorSpace R),
      (∀ w : S, μ' ∈ kpWhittakerFunctionals
        (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w c hc ρ) (R w).Dv
        (kpFinitePlace_natCast_ne_zero (w : HeightOneSpectrum (𝓞 K))) (ψ' w)
        (kpRealizationTensorRep R w)) →
      ∀ t ∈ kpSemilocalMirabolicKernel
        (fun w : S => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w c hc ρ)
        (kpRealizationTensorRep R) L, μ' t = 0) :
    Module.rank ℂ (kpWhittakerFunctionals
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v₀ c hc ρ) (R v₀).Dv
      (kpFinitePlace_natCast_ne_zero (v₀ : HeightOneSpectrum (𝓞 K))) (ψ' v₀)
      (R v₀).space.obj.obj.ρ) = 1 := by
  have hex := exists_tprod_apply_ne_zero (Vt := fun w : S => (R w).space.obj) L hy
  obtain ⟨yt, hyt⟩ := hex
  have hspan := kpWhittakerFunctionals_eq_span_of_forall_kernel R v₀ ψ' hL yt hyt hvan
  have hne := comp_tprod_ne_zero (Vt := fun w : S => (R w).space.obj) L yt hyt v₀
  exact rank_eq_one_of_eq_span_singleton hspan hne

end Realization

section Global

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ}
  {hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K v))}
  {ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker →* rootsOfUnity n K}
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (placeCompletion K v))}
  {hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings v)}
  {s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension}
  {hs : ∀ v (x : J v), (s v x).right = x.val}

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (hOpen : ∀ᶠ w in Filter.cofinite,
    IsOpen ((D₀).liftedLevel w : Set ((D₀).localCocycle w).Extension))
  (hπ : ∀ w, IsLocalHomeomorph (projection ((D₀).localCocycle w)))
  (σ : RationalGL K (r + 1) →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K (r + 1) γ)
  (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
  {ε : rootsOfUnity n K →* ℂˣ} {hε : Function.Injective ε}
  {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} {S : Finset (HeightOneSpectrum (𝓞 K))}

/-- **Whittaker functionals vanish on the semilocal Kirillov kernel** (Kazhdan and Patterson,
p. 126). Let `Φ` send `(⊗_{w ∈ S} V(R w)) ⊗ M` injectively to continuous functions on the adelic
cover that are left invariant under `σ`, intertwining the action at each `w ∈ S` with right
translation by `j_w`, and suppose that the Whittaker coefficient of `Φ (y ⊗ m)` at every element
with trivial coordinates at the places of `S` is `L y * c' e m`. Then every Whittaker functional
`μ` for the action at a place `w ∈ S` vanishes on the semilocal Kirillov kernel of `L`, provided
`M ≠ 0`. -/
theorem kpWhittakerFunctional_eq_zero_of_mem_kpSemilocalMirabolicKernel
    (R : ∀ w : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω w)
    (ψ : AddChar (Adeles K) Circle) (hψc : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hψ1 : ∃ x, ψ x ≠ 1)
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (Φ : KPRealizationTensorSpace R ⊗[ℂ] M →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ))
    (hΦc : ∀ x, @Continuous _ _ (D₀).adelicTopology _ (Φ x))
    (hΦs : ∀ x γ e, Φ x (σ γ * e) = Φ x e) (hΦinj : Function.Injective Φ)
    (hΦπ : ∀ (v : S) (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
      (x : KPRealizationTensorSpace R ⊗[ℂ] M) (e : (D₀).cocycle.Extension),
      Φ (TensorProduct.map (kpRealizationTensorRep R v g) LinearMap.id x) e =
        Φ x (e * WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs g))
    (L : Module.Dual ℂ (KPRealizationTensorSpace R)) (c' : (D₀).cocycle.Extension → M → ℂ)
    (hfac : ∀ e : (D₀).cocycle.Extension,
      (∀ v ∈ S, (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) e = 1) →
      ∀ (y : KPRealizationTensorSpace R) (m : M),
        (letI := (D₀).adelicTopology
         borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ
          (Φ (y ⊗ₜ m)) e) = L y * c' e m)
    {m : M} (hm : m ≠ 0) (w : S)
    (ψw : UnitaryAdditiveCharacter
      (HeightOneSpectrum.adicAbv K (w : HeightOneSpectrum (𝓞 K))).Completion)
    {μ : Module.Dual ℂ (KPRealizationTensorSpace R)}
    (hμ : μ ∈ kpWhittakerFunctionals (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w c hc ρ)
      (R w).Dv (kpFinitePlace_natCast_ne_zero (w : HeightOneSpectrum (𝓞 K))) ψw
      (kpRealizationTensorRep R w))
    {t : KPRealizationTensorSpace R}
    (ht : t ∈ kpSemilocalMirabolicKernel
      (fun w : S => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w c hc ρ)
      (kpRealizationTensorRep R) L) :
    μ t = 0 := by
  obtain ⟨m', hm'⟩ := exists_dual_apply_ne_zero hm
  let S' : Finset (KTheory.NumberFieldPlace K) := S.map Function.Embedding.inl
  -- `t ⊗ m` lies in the kernel of the Whittaker coefficients on the mirabolic preimages at `S`.
  have hx : t ⊗ₜ m ∈ kpPlacesWhittakerKernel hζ c hc ρ hJ s hs hOpen hπ σ hσ hA S' ψ hψc hψK Φ
      hΦc hΦs := by
    rw [mem_kpPlacesWhittakerKernel]
    intro e he
    have he' : ∀ v ∈ S, (D₀).placeCoordinate (.inl v) e ∈
        GeneralLinear.mirabolic r (placeCompletion K (.inl v)) := fun v hv =>
      (mem_kpPlaceMirabolicPreimage _).1
        ((mem_kpPlacesMirabolicPreimage _).1 he _ (Finset.mem_map_of_mem _ hv))
    refine forall_of_placeCoordinate_mem hζ c hc ρ hJ s hs S
      (fun v => GeneralLinear.mirabolic r (placeCompletion K (.inl v)))
      (fun e => ∀ t' ∈ kpSemilocalMirabolicKernel
        (fun w : S => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w c hc ρ)
        (kpRealizationTensorRep R) L, (letI := (D₀).adelicTopology
          borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ
            (Φ (t' ⊗ₜ m)) e) = 0) ?_ ?_ e he' t ht
    · intro e he t' ht'
      rw [hfac e he t' m, apply_eq_zero_of_mem_kpSemilocalMirabolicKernel ht', zero_mul]
    · intro v hv p hp e hQ t' ht'
      have hp' := mem_kpMirabolicPreimage_of_placeCoordinate hζ c hc ρ hJ s hs v p hp
      have hρt := apply_mem_kpSemilocalMirabolicKernel (i := (⟨v, hv⟩ : S)) hp' ht'
      have h := hQ _ hρt
      let := (D₀).adelicTopology
      have hfun : (fun x => Φ (t' ⊗ₜ m)
          (x * WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs p)) =
          Φ (kpRealizationTensorRep R ⟨v, hv⟩ p t' ⊗ₜ m) := by
        funext x
        rw [← hΦπ ⟨v, hv⟩ p, TensorProduct.map_tmul, LinearMap.id_apply]
      have key := borelWhittakerCoefficient_mul_right
        (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ (Φ (t' ⊗ₜ m))
        (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs p) e
      rw [hfun] at key
      exact key.symm.trans h
  have hℓ : TensorProduct.dualDistrib ℂ _ M (μ ⊗ₜ m') ∈ kpWhittakerFunctionals
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w c hc ρ) (R w).Dv
      (kpFinitePlace_natCast_ne_zero (w : HeightOneSpectrum (𝓞 K))) ψw
      (BinaryTensor.firstFactor (kpRealizationTensorRep R w) M) := by
    rw [mem_kpWhittakerFunctionals] at hμ ⊢
    intro u x
    exact dualDistrib_firstFactor_apply _ μ m' u.val _ (hμ u) x
  have hsm : letI := (R w).Dv.topology
      IsSmooth (BinaryTensor.firstFactor (kpRealizationTensorRep R w) M) := by
    let := (R w).Dv.topology
    exact BinaryTensor.isSmooth_firstFactor (isSmooth_kpRealizationTensorRep R w)
  have h0 := kpWhittakerFunctional_eq_zero_of_mem_kpPlacesWhittakerKernel hζ
    (w : HeightOneSpectrum (𝓞 K)) c hc ρ hJ s hs hOpen hπ σ hσ hA (R w).Dv S'
    (Finset.mem_map_of_mem _ w.2) ψ hψc hψK hψ1
    (BinaryTensor.firstFactor (kpRealizationTensorRep R w) M)
    hsm Φ hΦc hΦs
    (fun g x e => hΦπ w g x e) ψw hℓ
    (by rw [LinearMap.ker_eq_bot.2 hΦinj]; exact bot_le) hx
  rw [TensorProduct.dualDistrib_apply] at h0
  exact (mul_eq_zero.1 h0).resolve_right hm'

/-- The Whittaker coefficient of `Φ x` at `e * j_v p` is the Whittaker coefficient of
`Φ ((R_v(p) ⊗ 1) x)` at `e`, when `Φ` intertwines the action at `v` with right translation. -/
theorem borelWhittakerCoefficient_mul_kpFinitePlaceAdelicEmbedding
    (R : ∀ w : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω w)
    (ψ : AddChar (Adeles K) Circle) {M : Type*} [AddCommGroup M] [Module ℂ M]
    (Φ : KPRealizationTensorSpace R ⊗[ℂ] M →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ))
    (hΦπ : ∀ (v : S) (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
      (x : KPRealizationTensorSpace R ⊗[ℂ] M) (e : (D₀).cocycle.Extension),
      Φ (TensorProduct.map (kpRealizationTensorRep R v g) LinearMap.id x) e =
        Φ x (e * WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs g))
    (v : S) (p : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
    (x : KPRealizationTensorSpace R ⊗[ℂ] M) (e : (D₀).cocycle.Extension) :
    (letI := (D₀).adelicTopology
     borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ (Φ x)
      (e * WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs p)) =
    (letI := (D₀).adelicTopology
     borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ
      (Φ (TensorProduct.map (kpRealizationTensorRep R v p) LinearMap.id x)) e) := by
  let := (D₀).adelicTopology
  have hfun : (fun g => Φ x
      (g * WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs p)) =
      Φ (TensorProduct.map (kpRealizationTensorRep R v p) LinearMap.id x) :=
    funext fun g => (hΦπ v p x g).symm
  have key := borelWhittakerCoefficient_mul_right
    (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ (Φ x)
    (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs p) e
  rw [hfun] at key
  exact key.symm

/-- **A nonzero Whittaker coefficient at a pure tensor and an element trivial at `S`.** If the
Whittaker coefficient of some `Φ x` is not identically zero, then the Whittaker coefficient of
some `Φ (y ⊗ m)` is nonzero at an element of the adelic cover with trivial coordinates at the places
of `S`: the elements with trivial coordinates at `S` and the images `j_v p` for `v ∈ S` generate
the adelic cover, and the latter act through the action on `⊗_{w ∈ S} V(R w)`. -/
theorem exists_borelWhittakerCoefficient_tmul_ne_zero
    (R : ∀ w : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω w)
    (ψ : AddChar (Adeles K) Circle) (hψc : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1)
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (Φ : KPRealizationTensorSpace R ⊗[ℂ] M →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ))
    (hΦc : ∀ x, @Continuous _ _ (D₀).adelicTopology _ (Φ x))
    (hΦs : ∀ x γ e, Φ x (σ γ * e) = Φ x e)
    (hΦπ : ∀ (v : S) (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
      (x : KPRealizationTensorSpace R ⊗[ℂ] M) (e : (D₀).cocycle.Extension),
      Φ (TensorProduct.map (kpRealizationTensorRep R v g) LinearMap.id x) e =
        Φ x (e * WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs g))
    (hne : ∃ (x : KPRealizationTensorSpace R ⊗[ℂ] M) (e : (D₀).cocycle.Extension),
      (letI := (D₀).adelicTopology
       borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ
        (Φ x) e) ≠ 0) :
    ∃ (y : KPRealizationTensorSpace R) (m : M) (e : (D₀).cocycle.Extension),
      (∀ v ∈ S, (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) e = 1) ∧
      (letI := (D₀).adelicTopology
       borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ
        (Φ (y ⊗ₜ m)) e) ≠ 0 := by
  have hlin := borelWhittakerCoefficient_map_linear hζ c hc ρ hJ s hs hOpen hπ σ hσ hA ψ hψc hψK
    Φ hΦc hΦs
  by_contra h
  push Not at h
  obtain ⟨x, e, hxe⟩ := hne
  refine hxe (forall_of_placeCoordinate_mem hζ c hc ρ hJ s hs S (fun _ => ⊤)
    (fun e => ∀ x, (letI := (D₀).adelicTopology
      borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ
        (Φ x) e) = 0) ?_ ?_ e (fun _ _ => Subgroup.mem_top _) x)
  · intro e he x
    induction x using TensorProduct.inductionOn with
    | tmul y m => exact h y m e he
    | add x x' hx hx' => rw [hlin.1 x x' e, hx, hx', add_zero]
  · intro v hv p _ e hQ x
    rw [borelWhittakerCoefficient_mul_kpFinitePlaceAdelicEmbedding hOpen hπ σ hσ hA R ψ Φ hΦπ
      ⟨v, hv⟩ p x e]
    exact hQ _

/-- **Rank one at the places of `S` from the semilocal factorization** (Kazhdan and Patterson,
pp. 126–127). Let `Φ`, `L` and `c'` be as in `KPThetaSemilocalWhittakerFactorizationProperties`:
`Φ` is injective, intertwines the actions at the places of `S` with right translation, and the
Whittaker coefficient of `Φ (y ⊗ m)` at elements with trivial coordinates at `S` is `L y * c' e m`,
where `L` is a Whittaker functional for characters `ψ' w` at every `w ∈ S`. If this Whittaker
coefficient is nonzero for some `y`, `m` and `e`, then at every `v₀ ∈ S` the Whittaker functionals
on `V(R v₀)` for `ψ' v₀` form a space of dimension `1`. -/
theorem rank_kpWhittakerFunctionals_eq_one_of_factorization [DecidableEq S]
    (R : ∀ w : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω w) (v₀ : S)
    (ψ : AddChar (Adeles K) Circle) (hψc : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hψ1 : ∃ x, ψ x ≠ 1)
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (Φ : KPRealizationTensorSpace R ⊗[ℂ] M →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ))
    (hΦc : ∀ x, @Continuous _ _ (D₀).adelicTopology _ (Φ x))
    (hΦs : ∀ x γ e, Φ x (σ γ * e) = Φ x e) (hΦinj : Function.Injective Φ)
    (hΦπ : ∀ (v : S) (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
      (x : KPRealizationTensorSpace R ⊗[ℂ] M) (e : (D₀).cocycle.Extension),
      Φ (TensorProduct.map (kpRealizationTensorRep R v g) LinearMap.id x) e =
        Φ x (e * WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs g))
    (L : Module.Dual ℂ (KPRealizationTensorSpace R)) (c' : (D₀).cocycle.Extension → M → ℂ)
    (hfac : ∀ e : (D₀).cocycle.Extension,
      (∀ v ∈ S, (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) e = 1) →
      ∀ (y : KPRealizationTensorSpace R) (m : M),
        (letI := (D₀).adelicTopology
         borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ
          (Φ (y ⊗ₜ m)) e) = L y * c' e m)
    (ψ' : ∀ w : S, UnitaryAdditiveCharacter
      (HeightOneSpectrum.adicAbv K (w : HeightOneSpectrum (𝓞 K))).Completion)
    (hL : ∀ w : S, L ∈ kpWhittakerFunctionals
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w c hc ρ) (R w).Dv
      (kpFinitePlace_natCast_ne_zero (w : HeightOneSpectrum (𝓞 K))) (ψ' w)
      (kpRealizationTensorRep R w))
    {y : KPRealizationTensorSpace R} {m : M} {e : (D₀).cocycle.Extension}
    (he : ∀ v ∈ S, (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) e = 1)
    (hW : (letI := (D₀).adelicTopology
      borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ
        (Φ (y ⊗ₜ m)) e) ≠ 0) :
    Module.rank ℂ (kpWhittakerFunctionals
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v₀ c hc ρ) (R v₀).Dv
      (kpFinitePlace_natCast_ne_zero (v₀ : HeightOneSpectrum (𝓞 K))) (ψ' v₀)
      (R v₀).space.obj.obj.ρ) = 1 := by
  have hlin := borelWhittakerCoefficient_map_linear hζ c hc ρ hJ s hs hOpen hπ σ hσ hA ψ hψc hψK
    Φ hΦc hΦs
  have htm : y ⊗ₜ[ℂ] m ≠ 0 := ne_zero_of_apply_ne_zero_of_map_smul
    (fun x => letI := (D₀).adelicTopology
      borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ (Φ x) e)
    (fun a x => hlin.2 a x e) hW
  have hm : m ≠ 0 := by
    rintro rfl
    exact htm (TensorProduct.tmul_zero _ _)
  have hLy : L y ≠ 0 := fun h0 => hW ((hfac e he y m).trans (by rw [h0, zero_mul]))
  have hvan : ∀ μ' : Module.Dual ℂ (KPRealizationTensorSpace R),
      (∀ w : S, μ' ∈ kpWhittakerFunctionals
        (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w c hc ρ) (R w).Dv
        (kpFinitePlace_natCast_ne_zero (w : HeightOneSpectrum (𝓞 K))) (ψ' w)
        (kpRealizationTensorRep R w)) →
      ∀ t ∈ kpSemilocalMirabolicKernel
        (fun w : S => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w c hc ρ)
        (kpRealizationTensorRep R) L, μ' t = 0 := fun μ' hμ' t ht =>
    kpWhittakerFunctional_eq_zero_of_mem_kpSemilocalMirabolicKernel hOpen hπ σ hσ hA R ψ hψc
      hψK hψ1 Φ hΦc hΦs hΦinj hΦπ L c' hfac hm v₀ (ψ' v₀) (hμ' v₀) ht
  exact rank_kpWhittakerFunctionals_eq_one_of_forall_kernel R v₀ ψ' hL hLy hvan

/-- **Rank one at the places of `S` from the semilocal factorization** (Kazhdan and Patterson,
pp. 126–127), in the form of `KPThetaSemilocalWhittakerFactorizationProperties`. Let `T` be a set
of continuous functions on the adelic cover that are left invariant under `σ`, one of which has a
Whittaker coefficient that is not identically zero, and let `Φ` be an injective linear map from
`(⊗_{w ∈ S} V(R w)) ⊗ M` onto the span of `T` that intertwines the actions at the places of `S`
with right translation. Suppose that a linear form `L` is a Whittaker functional at every `w ∈ S`
for some nontrivial character of `K_w`, and that the Whittaker coefficient of `Φ (y ⊗ m)` at
elements with trivial coordinates at `S` is `L y * c' e m`. Then at every `v₀ ∈ S`, for every
nontrivial character `ψv` of `K_{v₀}`, the `ψv`-Whittaker functionals on `V(X)` for the
realization `X = R v₀` form a space of dimension `1`. -/
theorem rank_kpWhittakerFunctionals_eq_one_of_range_eq_span [DecidableEq S]
    (R : ∀ w : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω w) (v₀ : S)
    (ψ : AddChar (Adeles K) Circle) (hψc : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hψ1 : ∃ x, ψ x ≠ 1)
    (T : Set ((D₀).cocycle.Extension → ℂ))
    (hTc : ∀ f ∈ T, @Continuous _ _ (D₀).adelicTopology _ f)
    (hTs : ∀ f ∈ T, ∀ γ e, f (σ γ * e) = f e)
    (hTne : ∃ f ∈ T, (letI := (D₀).adelicTopology
      borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ f) ≠ 0)
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (Φ : KPRealizationTensorSpace R ⊗[ℂ] M →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ))
    (hΦinj : Function.Injective Φ) (hrange : LinearMap.range Φ = Submodule.span ℂ T)
    (hΦπ : ∀ (v : S) (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
      (x : KPRealizationTensorSpace R ⊗[ℂ] M) (e : (D₀).cocycle.Extension),
      Φ (TensorProduct.map (kpRealizationTensorRep R v g) LinearMap.id x) e =
        Φ x (e * WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs g))
    (L : Module.Dual ℂ (KPRealizationTensorSpace R))
    (hL : ∀ (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ S),
      ∃ ψv : UnitaryAdditiveCharacter (HeightOneSpectrum.adicAbv K v).Completion,
        L ∈ kpWhittakerFunctionals (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
          (R ⟨v, hv⟩).Dv (kpFinitePlace_natCast_ne_zero v) ψv
          (kpRealizationTensorRep R ⟨v, hv⟩))
    (c' : (D₀).cocycle.Extension → M → ℂ)
    (hfac : ∀ e : (D₀).cocycle.Extension,
      (∀ v ∈ S, (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) e = 1) →
      ∀ (y : KPRealizationTensorSpace R) (m : M),
        (letI := (D₀).adelicTopology
         borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ
          (Φ (y ⊗ₜ m)) e) = L y * c' e m)
    (X : KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v₀) (hX : R v₀ = X)
    (ψv : UnitaryAdditiveCharacter
      (HeightOneSpectrum.adicAbv K (v₀ : HeightOneSpectrum (𝓞 K))).Completion) :
    Module.rank ℂ (kpWhittakerFunctionals
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v₀ c hc ρ) X.Dv
      (kpFinitePlace_natCast_ne_zero (v₀ : HeightOneSpectrum (𝓞 K))) ψv X.space.obj.obj.ρ) = 1 := by
  subst hX
  have hmem : ∀ x, Φ x ∈ Submodule.span ℂ T := fun x => hrange ▸ LinearMap.mem_range_self Φ x
  have hΦc : ∀ x, @Continuous _ _ (D₀).adelicTopology _ (Φ x) := by
    let := (D₀).adelicTopology
    exact fun x => forall_mem_span_of_forall (fun f => Continuous f) continuous_const
      (fun f g hf hg => hf.add hg) (fun a f hf => hf.const_smul a) hTc (hmem x)
  have hΦs : ∀ x γ e, Φ x (σ γ * e) = Φ x e := fun x =>
    forall_mem_span_of_forall (fun f => ∀ γ e, f (σ γ * e) = f e) (fun _ _ => rfl)
      (fun f g hf hg γ e => by simp only [Pi.add_apply, hf γ e, hg γ e])
      (fun a f hf γ e => by simp only [Pi.smul_apply, hf γ e]) hTs (hmem x)
  have hne : ∃ (x : KPRealizationTensorSpace R ⊗[ℂ] M) (e : (D₀).cocycle.Extension),
      (letI := (D₀).adelicTopology
       borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ
        (Φ x) e) ≠ 0 := by
    obtain ⟨f, hf, hWf⟩ := hTne
    obtain ⟨e, he⟩ := Function.ne_iff.1 hWf
    have hfr : f ∈ LinearMap.range Φ := hrange ▸ Submodule.subset_span hf
    obtain ⟨x, rfl⟩ := hfr
    exact ⟨x, e, he⟩
  have hL2 : ∀ w : S, ∃ ψv : UnitaryAdditiveCharacter
      (HeightOneSpectrum.adicAbv K (w : HeightOneSpectrum (𝓞 K))).Completion,
      L ∈ kpWhittakerFunctionals (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w c hc ρ)
        (R w).Dv (kpFinitePlace_natCast_ne_zero (w : HeightOneSpectrum (𝓞 K))) ψv
        (kpRealizationTensorRep R w) := by
    set_option maxRecDepth 20000 in
    exact Subtype.forall.2 hL
  choose ψ' hL' using hL2
  have hex := exists_borelWhittakerCoefficient_tmul_ne_zero hOpen hπ σ hσ hA R ψ hψc hψK Φ hΦc
    hΦs hΦπ hne
  obtain ⟨y, m, e, he, hW⟩ := hex
  have h1 := rank_kpWhittakerFunctionals_eq_one_of_factorization hOpen hπ σ hσ hA R v₀ ψ hψc hψK
    hψ1 Φ hΦc hΦs hΦinj hΦπ L c' hfac ψ' hL' he hW
  exact (rank_kpWhittakerFunctionals_eq_of_finitePlace (v₀ : HeightOneSpectrum (𝓞 K)) (R v₀).Dv
    _ ψv (ψ' v₀) _).trans h1

end Global

section Assembly

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)

omit [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension] in
/-- An irreducible realization of `V₀(ω_v)` (`KPFinitePlaceIrreducibleRealization`) gives a
realization in the sense of `KPFinitePlaceRealization`, by forgetting irreducibility. -/
theorem nonempty_kpFinitePlaceRealization_of_irreducible {ω : kpPowerCenterPreimage D₀ c →* ℂˣ}
    {v : HeightOneSpectrum (𝓞 K)}
    (h : KPFinitePlaceIrreducibleRealization hζ c hc ρ hJ s hs ε hε ω v) :
    Nonempty (KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v) := by
  obtain ⟨Dv, hDv, P, hP, g, hg, μ, hμ, I, hI, -⟩ := h
  with_reducible exact ⟨⟨Dv, hDv, P, hP, g, hg, μ, hμ, I, hI⟩⟩

omit [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension] in
/-- `KPFinitePlaceWhittakerRankSatisfies` is monotone in the predicate on dimensions. -/
theorem KPFinitePlaceWhittakerRankSatisfies.mono {ω : kpPowerCenterPreimage D₀ c →* ℂˣ}
    {v : HeightOneSpectrum (𝓞 K)} {p q : Cardinal.{u} → Prop} (hpq : ∀ x, p x → q x)
    (h : KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω v p) :
    KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω v q :=
  fun Dv hDv P hP g hg μ hμ I hI ψ => hpq _ (h Dv hDv P hP g hg μ hμ I hI ψ)

variable [CompactSpace (AdeleQuotient K)]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
  (σ : RationalGL K (r + 1) →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K (r + 1) γ)

/-- **Theorem II.2.5 of Kazhdan and Patterson from its global inputs.** For the adelic cover `D₀`
built with the Hilbert symbol of Kazhdan and Patterson, assume `KPThetaFiniteComponentProperties`,
`KPExceptionalResidueProperties` and the semilocal factorization
`KPThetaSemilocalWhittakerFactorizationProperties`. Then `KPThetaWhittakerCriteriaProperties`
holds. Part (a) is `exists_borelWhittakerCoefficient_ne_zero_of_exceptional`. For part (b), at a
finite place `v` with `|n|_v ≠ 1` and a realization `R₀` of `V₀(ω_v)`, take `S` the finite set of
finite places `w` with `|n|_w ≠ 1`, the realization `R₀` at `v` and irreducible realizations
(`kpFinitePlaceIrreducibleRealization_of_exceptional`) at the other places of `S`, and the standard
character of `𝔸_K`; the factorization and the nonvanishing Whittaker coefficient of part (a) give
dimension `1` by `rank_kpWhittakerFunctionals_eq_one_of_range_eq_span`. -/
theorem kpThetaWhittakerCriteriaProperties_of_semilocalFactorization
    (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1 + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hfin : KPThetaFiniteComponentProperties hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε)
    (hres : KPExceptionalResidueProperties D₀ c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) σ hσ ε)
    (hfac : KPThetaSemilocalWhittakerFactorizationProperties hζ c hc ρ hJ s hs ε hε hOpen hπ σ
      hσ) :
    KPThetaWhittakerCriteriaProperties hζ c hc ρ hJ s hs ε hε hOpen hπ σ hσ := by
  intro ω l hω hl hωe χ hχ Λ hΛ Eis U hEis hmero θ hθ
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := fun a =>
    Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  have hpartA := fun hWh => exists_borelWhittakerCoefficient_ne_zero_of_exceptional hζ c hc ρ hJ s
    hs ε hε hOpen hπ σ hσ hA hcoeff hfin hres ω l hω hl hωe χ hχ Λ hΛ Eis U hEis hmero θ hθ hWh
  refine ⟨hpartA, fun hWh v => ?_⟩
  by_cases hv : HeightOneSpectrum.adicAbv K v (n : K) = 1
  · exact hWh v hv
  intro Dv hDv P hP g hg
  dsimp only
  intro μ hμ I hI ψv
  classical
  have hfinS := finite_setOf_adicAbv_natCast_ne_one (K := K) (NeZero.ne n)
  let S : Finset (HeightOneSpectrum (𝓞 K)) := hfinS.toFinset
  have hS : ∀ w : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K w (n : K) ≠ 1 → w ∈ S :=
    fun w hw => hfinS.mem_toFinset.2 hw
  have hvS : v ∈ S := hS v hv
  let R₀ : KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v := by
    with_reducible exact ⟨Dv, hDv, P, hP, g, hg, μ, hμ, I, hI⟩
  let Rw : ∀ w : HeightOneSpectrum (𝓞 K), KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω w :=
    fun w => Classical.choice (nonempty_kpFinitePlaceRealization_of_irreducible hζ c hc ρ hJ s hs
      ε hε (kpFinitePlaceIrreducibleRealization_of_exceptional hζ c hc ρ hJ s hs ε hε hOpen hcoeff
        ω hω.1 hω.2.1 hωe w (hπ (.inl w))))
  let R : ∀ w : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω w :=
    fun w => if h : (w : HeightOneSpectrum (𝓞 K)) = v then h ▸ R₀ else Rw w
  have hR : R ⟨v, hvS⟩ = R₀ := dite_eq_left_of_eq_true (eq_true rfl)
  have hWh' : ∀ w : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K w (n : K) = 1 →
      KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω w (0 < ·) := fun w hw =>
    (hWh w hw).mono hζ c hc ρ hJ s hs ε hε
      (fun (x : Cardinal.{u}) (hx : x = 1) => by rw [hx]; exact zero_lt_one)
  have hψc := CuspidalWhittaker.continuous_adelicCharacter K
  have hψK := CuspidalWhittaker.adelicCharacter_algebraMap (K := K)
  have hψ1 := CuspidalWhittaker.exists_adelicCharacter_ne_one K
  have hex₀ := hpartA hWh' (CuspidalWhittaker.adelicCharacter K) hψc hψK hψ1
  obtain ⟨f₀, hf₀, hW₀⟩ := hex₀
  have hsm := (hres ω l hω hl hωe χ hχ Λ hΛ Eis U hEis hmero).2 θ hθ
  have hfac' := hfac ω l hω hl hωe χ hχ Λ hΛ Eis U hEis hmero θ hθ hWh S hS R
    (CuspidalWhittaker.adelicCharacter K) hψc hψK hψ1
  obtain ⟨M, _, _, Φ, L, c', hinj, hrange, hΦπ, hL, hfacW⟩ := hfac'
  have hTc : ∀ f ∈ θ '' kpEisensteinSections D₀ c σ hOpen hπ hA hσ ω,
      @Continuous _ _ (D₀).adelicTopology _ f := by
    rintro _ ⟨f, hf, rfl⟩
    exact (hsm f hf).1.1
  have hTs : ∀ f ∈ θ '' kpEisensteinSections D₀ c σ hOpen hπ hA hσ ω,
      ∀ γ e, f (σ γ * e) = f e := by
    rintro _ ⟨f, hf, rfl⟩
    exact (hsm f hf).1.2.2.1
  set_option maxRecDepth 20000 in
  have key := rank_kpWhittakerFunctionals_eq_one_of_range_eq_span hOpen hπ σ hσ hA R ⟨v, hvS⟩
    (CuspidalWhittaker.adelicCharacter K) hψc hψK hψ1
    (θ '' kpEisensteinSections D₀ c σ hOpen hπ hA hσ ω) hTc hTs
    ⟨θ f₀, ⟨f₀, hf₀, rfl⟩, hW₀⟩ Φ hinj hrange hΦπ L hL c' hfacW R₀ hR ψv
  with_reducible exact key

end Assembly

/-- **Theorem II.2.5 of Kazhdan and Patterson from its three global inputs**: the statements
`KPThetaFiniteComponentStatement` (the finite components of the exceptional representation),
`KPExceptionalResidueStatement` (the residues of the Eisenstein series) and
`KPThetaSemilocalWhittakerFactorizationStatement` (the semilocal factorization of the Whittaker
coefficient) imply `KPThetaWhittakerCriteriaStatement`. -/
theorem kpThetaWhittakerCriteria_of_semilocalFactorization
    (hfin : KPThetaFiniteComponentStatement.{u}) (hres : KPExceptionalResidueStatement.{u})
    (hfac : KPThetaSemilocalWhittakerFactorizationStatement.{u}) :
    KPThetaWhittakerCriteriaStatement.{u} := by
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  exact kpThetaWhittakerCriteriaProperties_of_semilocalFactorization hζ c hc ρ hJ s hs ε hε hOpen
    hπ _ _ hcoeff (hfin K n hζ (r + 1) c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (hres K n hζ (r + 1) c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (hfac K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)

end Langlands.KazhdanPatterson
