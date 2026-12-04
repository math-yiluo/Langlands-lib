import Langlands.Shimura.Unitary.HarrisUnitaryMatsushimaInputs
import Langlands.Shimura.Unitary.HarrisUnitaryQuotientL2
import Langlands.Representation.Archimedean.RelativeCohomologyFiniteVectors
import Langlands.Representation.Archimedean.RelativeCohomologySpectralSum

/-! # Matsushima's decomposition for the norm-one group from its analytic inputs

The theorem `harrisUnitaryMatsushimaSpectrum_of_inputs` derives
`HarrisUnitaryMatsushimaSpectrumStatement` from the four statements of
`HarrisUnitaryMatsushimaInputs`: smooth spectral projections, Harish-Chandra's irreducibility
and admissibility, finiteness of the smooth relative cohomology and separation of coboundaries.
The argument is the proof of Borel–Wallach, Theorem VII.3.2. The smooth projections onto the
summands of the Hilbert decomposition of the right regular representation split the smooth
relative cohomology into the algebraic direct sum of the cohomologies of the smooth parts of
the summands. Each of these agrees with the cohomology of the compact-finite constituent.

This file does not prove the four input statements. See `HarrisUnitaryMatsushimaReduction.md`. -/

noncomputable section

open MeasureTheory
open scoped TensorProduct DirectSum

set_option autoImplicit false

/-! ## Spectral decompositions of relative cohomology with tensor coefficients -/

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

section Tensor

variable {M W J : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
  [Module.Finite ℂ W] {N : J → Type*} [∀ j, AddCommGroup (N j)] [∀ j, Module ℂ (N j)]

/-- If linear maps `p j` separate the points of `M`, the maps `p j ⊗ 1` separate the points
of `M ⊗ W` for finite-dimensional `W`. -/
theorem eq_zero_of_forall_rTensor_eq_zero (p : ∀ j, M →ₗ[ℂ] N j)
    (hp : ∀ f, (∀ j, p j f = 0) → f = 0) {v : M ⊗[ℂ] W}
    (hv : ∀ j, (p j).rTensor W v = 0) : v = 0 := by
  classical
  let b := Module.Free.chooseBasis ℂ W
  let e := TensorProduct.equivFinsuppOfBasisRight (M := M) b
  have he : ∀ j (x : M ⊗[ℂ] W) i,
      TensorProduct.equivFinsuppOfBasisRight (M := N j) b ((p j).rTensor W x) i = p j (e x i) := by
    intro j x i
    induction x using TensorProduct.inductionOn with
    | tmul m w =>
      simp only [e, LinearMap.rTensor_tmul, TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
        map_smul]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  apply e.injective
  rw [map_zero]
  ext i
  rw [Finsupp.zero_apply]
  apply hp
  intro j
  rw [← he, hv j, map_zero, Finsupp.zero_apply]

end Tensor

variable {K L V W : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (P : HarishChandraPair K L) {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V}
    {J : Type*} {Vj : J → Type*} [∀ j, AddCommGroup (Vj j)] [∀ j, Module ℂ (Vj j)]
    {ρj : ∀ j, Representation ℂ K (Vj j)} {πj : ∀ j, L →ₗ⁅ℂ⁆ Module.End ℂ (Vj j)}

/-- Postcomposition with a coefficient intertwiner maps cocycles to cocycles. -/
theorem compAlternatingMap_mem_cocycles {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    {ρ' : Representation ℂ K V'} {π' : L →ₗ⁅ℂ⁆ Module.End ℂ V'}
    (f : coefficientIntertwiners ρ' π' ρ π) {q : ℕ} {z : L [⋀^Fin q]→ₗ[ℂ] V'}
    (hz : z ∈ P.cocycles ρ' π' q) : f.1.compAlternatingMap z ∈ P.cocycles ρ π q := by
  refine ⟨P.compAlternatingMap_mem_cochains f q hz.1, ?_⟩
  have h0 : chevalleyEilenbergDifferential π' q z = 0 := hz.2
  show chevalleyEilenbergDifferential π q (f.1.compAlternatingMap z) = 0
  funext x
  rw [chevalleyEilenbergDifferential_compAlternatingMap, h0]
  simp

/-- Coefficient projections `p j` separate the relative cohomology with coefficients `V ⊗ W`
when they separate the points of `V`, `W` is finite-dimensional, and a cocycle of positive
degree is a coboundary as soon as all its projections `(ι j ∘ p j) ⊗ 1` are coboundaries. -/
theorem tensorCohomology_eq_zero_of_projections [Module.Finite ℂ W]
    (σK : Representation ℂ K W) (σ : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (inclusion : ∀ j, coefficientIntertwiners (ρj j) (πj j) ρ π)
    (projection : ∀ j, coefficientIntertwiners ρ π (ρj j) (πj j))
    (hseparate : ∀ v : V, (∀ j, (projection j).1 v = 0) → v = 0)
    (hlift : ∀ (q : ℕ), ∀ c ∈ P.cocycles (ρ.tprod σK) (lieTensorRepresentation π σ) (q + 1),
      (∀ j, ∃ b ∈ P.cochains (ρ.tprod σK) (lieTensorRepresentation π σ) q,
        chevalleyEilenbergDifferential (lieTensorRepresentation π σ) q b =
          ⇑((((inclusion j).1.comp (projection j).1).rTensor W).compAlternatingMap c)) →
      ∃ b ∈ P.cochains (ρ.tprod σK) (lieTensorRepresentation π σ) q,
        chevalleyEilenbergDifferential (lieTensorRepresentation π σ) q b = ⇑c)
    (q : ℕ) (x : P.tensorCohomology ρ π σK σ q)
    (hx : ∀ j, P.cohomologyMap (tensorCoefficientIntertwiners σK σ (projection j)) q x = 0) :
    x = 0 := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hmk : ∀ j, P.cohomologyMap (tensorCoefficientIntertwiners σK σ (projection j)) q
      (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨_, compAlternatingMap_mem_cocycles P
        (tensorCoefficientIntertwiners σK σ (projection j)) z.2⟩ :=
    fun j => rfl
  cases q with
  | zero =>
    have hz : (z : L [⋀^Fin 0]→ₗ[ℂ] V ⊗[ℂ] W) = 0 := by
      refine AlternatingMap.ext fun y => ?_
      rw [zero_apply]
      refine eq_zero_of_forall_rTensor_eq_zero (fun j => (projection j).1) hseparate fun j => ?_
      have h := hx j
      rw [hmk j, Submodule.Quotient.mk_eq_zero] at h
      have h0 : (⟨_, compAlternatingMap_mem_cocycles P
          (tensorCoefficientIntertwiners σK σ (projection j)) z.2⟩ :
          P.cocycles ((ρj j).tprod σK) (lieTensorRepresentation (πj j) σ) 0) = 0 :=
        (Submodule.mem_bot ℂ).mp h
      have h1 : (tensorCoefficientIntertwiners σK σ (projection j)).1.compAlternatingMap
          (z : L [⋀^Fin 0]→ₗ[ℂ] V ⊗[ℂ] W) = 0 := congrArg Subtype.val h0
      have h' := DFunLike.congr_fun h1 y
      simpa only [LinearMap.compAlternatingMap_apply, tensorCoefficientIntertwiners_coe,
        zero_apply] using h'
    have hz' : z = 0 := Subtype.ext hz
    rw [hz', Submodule.Quotient.mk_zero]
  | succ q =>
    refine (Submodule.Quotient.mk_eq_zero _).mpr (hlift q z.1 z.2 fun j => ?_)
    have h := hx j
    rw [hmk j, Submodule.Quotient.mk_eq_zero] at h
    obtain ⟨b, hb, hdb⟩ := h
    let ι := tensorCoefficientIntertwiners σK σ (inclusion j)
    refine ⟨ι.1.compAlternatingMap b, P.compAlternatingMap_mem_cochains ι q hb, ?_⟩
    funext y
    rw [chevalleyEilenbergDifferential_compAlternatingMap, hdb, LinearMap.rTensor_comp]
    rfl

/-- Relative cohomology with coefficients `V ⊗ W` is the direct sum of the relative
cohomologies with coefficients `V j ⊗ W`, given coefficient inclusions and orthogonal
retractions of `V` onto the `V j` that separate points and lift coboundaries, when the
cohomology is finite-dimensional. -/
def tensorCohomologyEquivDirectSumOfProjections [Module.Finite ℂ W]
    (σK : Representation ℂ K W) (σ : L →ₗ⁅ℂ⁆ Module.End ℂ W) (q : ℕ)
    [Module.Finite ℂ (P.tensorCohomology ρ π σK σ q)]
    (inclusion : ∀ j, coefficientIntertwiners (ρj j) (πj j) ρ π)
    (projection : ∀ j, coefficientIntertwiners ρ π (ρj j) (πj j))
    (hretract : ∀ j, (projection j).1.comp (inclusion j).1 = LinearMap.id)
    (horthogonal : ∀ j k, j ≠ k → (projection j).1.comp (inclusion k).1 = 0)
    (hseparate : ∀ v : V, (∀ j, (projection j).1 v = 0) → v = 0)
    (hlift : ∀ (q : ℕ), ∀ c ∈ P.cocycles (ρ.tprod σK) (lieTensorRepresentation π σ) (q + 1),
      (∀ j, ∃ b ∈ P.cochains (ρ.tprod σK) (lieTensorRepresentation π σ) q,
        chevalleyEilenbergDifferential (lieTensorRepresentation π σ) q b =
          ⇑((((inclusion j).1.comp (projection j).1).rTensor W).compAlternatingMap c)) →
      ∃ b ∈ P.cochains (ρ.tprod σK) (lieTensorRepresentation π σ) q,
        chevalleyEilenbergDifferential (lieTensorRepresentation π σ) q b = ⇑c) :
    P.tensorCohomology ρ π σK σ q ≃ₗ[ℂ] (⨁ j, P.tensorCohomology (ρj j) (πj j) σK σ q) :=
  P.cohomologyEquivDirectSumOfProjections q
    (fun j => tensorCoefficientIntertwiners σK σ (inclusion j))
    (fun j => tensorCoefficientIntertwiners σK σ (projection j))
    (fun j => by
      rw [tensorCoefficientIntertwiners_coe, tensorCoefficientIntertwiners_coe,
        ← LinearMap.rTensor_comp, hretract j, LinearMap.rTensor_id])
    (fun j k hjk => by
      rw [tensorCoefficientIntertwiners_coe, tensorCoefficientIntertwiners_coe,
        ← LinearMap.rTensor_comp, horthogonal j k hjk, LinearMap.rTensor_zero])
    (P.tensorCohomology_eq_zero_of_projections σK σ inclusion projection hseparate hlift q)

end Langlands.Archimedean.HarishChandraPair

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair Langlands.QuotientIntegration

attribute [local instance 100] LieRing.ofAssociativeRing

/- The measurable structure of the quotient used by `HarrisUnitaryQuotientL2`. Making it the
preferred instance lets the inner product spaces of families of subspaces of `L²` be found. -/
attribute [local instance 2000] quotientBorel

/-! ## Orthogonal decompositions -/

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The component in `K` of an orthogonal decomposition `x = u + (x - u)` is unique. -/
theorem eq_of_mem_of_sub_mem_orthogonal {K : Submodule ℂ E} {x u u' : E} (hu : u ∈ K)
    (hu' : u' ∈ K) (hx : x - u ∈ Kᗮ) (hx' : x - u' ∈ Kᗮ) : u = u' := by
  have h1 : u - u' ∈ K := K.sub_mem hu hu'
  have h2 : u - u' ∈ Kᗮ := by
    have h := (Kᗮ).sub_mem hx' hx
    rwa [sub_sub_sub_cancel_left] at h
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal h1 h2))

/-- A vector orthogonal to every summand of a Hilbert sum is zero. -/
theorem eq_zero_of_forall_mem_orthogonal [CompleteSpace E] {J : Type*}
    {H : J → Submodule ℂ E} (hsum : IsHilbertSum ℂ (fun j => ↥(H j)) (fun j => (H j).subtypeₗᵢ))
    {x : E} (hx : ∀ j, x ∈ (H j)ᗮ) : x = 0 := by
  obtain ⟨f, rfl⟩ := hsum.surjective_isometry x
  set y := hsum.OrthogonalFamily.linearIsometry f
  have hs := (hsum.OrthogonalFamily.hasSum_linearIsometry f).mapL (innerSL ℂ y)
  have h0 : (fun j => innerSL ℂ y ((H j).subtypeₗᵢ (f j))) = fun _ => (0 : ℂ) := by
    funext j
    exact Submodule.inner_left_of_mem_orthogonal (f j).2 (hx j)
  rw [h0] at hs
  have hyy : inner ℂ y y = 0 := (hasSum_zero.unique hs).symm
  exact inner_self_eq_zero.mp hyy

end Hilbert


variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "G¹" => HarrisUnitaryGroup n I d
local notation "Kc" => harrisUnitaryCompact n I d
local notation "𝔤¹" => HarrisUnitaryLieAlgebra n I
local notation "P" => harrisUnitaryStabilizerPair n I d

variable (Δ : Subgroup (HarrisUnitaryGroup n I d))

local notation "Q" => LeftQuotient Δ
local notation "S∞" => harrisUnitarySmoothQuotient n I d Δ
local notation "R" => harrisUnitarySmoothRightAction n I d Δ
local notation "R∞" => harrisUnitarySmoothCompactAction n I d Δ

local instance : AddCommGroup (harrisUnitarySmoothQuotient n I d Δ) :=
  Submodule.addCommGroup _

variable {Δ}

/-! ## Smooth projections -/

section Projection

variable (L : HarrisUnitaryQuotientL2 n I d Δ) {H : Submodule ℂ (Lp ℂ 2 L.measure)}

/-- The orthogonal complement of an invariant subspace is invariant under the unitary right
regular representation. -/
theorem HarrisUnitaryQuotientL2.rightAction_mem_orthogonal
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) (g : G¹) {x : Lp ℂ 2 L.measure}
    (hx : x ∈ Hᗮ) : L.rightAction g x ∈ Hᗮ := by
  intro w hw
  have hinv : L.rightAction g (L.rightAction g⁻¹ w) = w := by
    change (L.rightAction g * L.rightAction g⁻¹) w = w
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [← hinv, L.inner_preserving]
  exact Submodule.inner_right_of_mem_orthogonal (hHi _ _ hw) hx

/-- Every smooth function decomposes as a smooth function with class in `H` plus a smooth
function with class orthogonal to `H`. -/
def HarrisUnitaryQuotientL2.HasSmoothDecomposition (H : Submodule ℂ (Lp ℂ 2 L.measure)) :
    Prop :=
  ∀ f : S∞, ∃ h : S∞, L.smoothEmbedding h ∈ H ∧ L.smoothEmbedding f - L.smoothEmbedding h ∈ Hᗮ

/-- The smooth projection onto a closed invariant subspace, given the smooth orthogonal
decompositions. -/
def harrisUnitarySmoothProjection (hA : L.HasSmoothDecomposition H) : S∞ →ₗ[ℂ] S∞ where
  toFun f := (hA f).choose
  map_add' f g := by
    apply L.smoothEmbedding_injective
    show L.smoothEmbedding (hA (f + g)).choose =
      L.smoothEmbedding ((hA f).choose + (hA g).choose)
    refine eq_of_mem_of_sub_mem_orthogonal (x := L.smoothEmbedding (f + g))
      (hA (f + g)).choose_spec.1 ?_ (hA (f + g)).choose_spec.2 ?_
    · simp only [map_add]
      exact H.add_mem (hA f).choose_spec.1 (hA g).choose_spec.1
    · have h := (Hᗮ).add_mem (hA f).choose_spec.2 (hA g).choose_spec.2
      simp only [map_add]
      convert h using 1
      abel
  map_smul' c f := by
    apply L.smoothEmbedding_injective
    show L.smoothEmbedding (hA (c • f)).choose = L.smoothEmbedding (c • (hA f).choose)
    refine eq_of_mem_of_sub_mem_orthogonal (x := L.smoothEmbedding (c • f))
      (hA (c • f)).choose_spec.1 ?_ (hA (c • f)).choose_spec.2 ?_
    · simp only [map_smul]
      exact H.smul_mem c (hA f).choose_spec.1
    · have h := (Hᗮ).smul_mem c (hA f).choose_spec.2
      simp only [map_smul, ← smul_sub]
      exact h

theorem harrisUnitarySmoothProjection_mem (hA : L.HasSmoothDecomposition H) (f : S∞) :
    L.smoothEmbedding (harrisUnitarySmoothProjection L hA f) ∈ H :=
  (hA f).choose_spec.1

theorem harrisUnitarySmoothProjection_sub_mem (hA : L.HasSmoothDecomposition H) (f : S∞) :
    L.smoothEmbedding f - L.smoothEmbedding (harrisUnitarySmoothProjection L hA f) ∈ Hᗮ :=
  (hA f).choose_spec.2

/-- The smooth projection is characterized by its orthogonal decomposition. -/
theorem harrisUnitarySmoothProjection_eq (hA : L.HasSmoothDecomposition H) {f h : S∞} (hh : L.smoothEmbedding h ∈ H)
    (hfh : L.smoothEmbedding f - L.smoothEmbedding h ∈ Hᗮ) :
    harrisUnitarySmoothProjection L hA f = h :=
  L.smoothEmbedding_injective (eq_of_mem_of_sub_mem_orthogonal
    (harrisUnitarySmoothProjection_mem L hA f) hh
    (harrisUnitarySmoothProjection_sub_mem L hA f) hfh)

theorem harrisUnitarySmoothProjection_eq_self (hA : L.HasSmoothDecomposition H) {f : S∞} (hf : L.smoothEmbedding f ∈ H) :
    harrisUnitarySmoothProjection L hA f = f :=
  harrisUnitarySmoothProjection_eq L hA hf (by rw [sub_self]; exact (Hᗮ).zero_mem)

theorem harrisUnitarySmoothProjection_eq_zero (hA : L.HasSmoothDecomposition H) {f : S∞} (hf : L.smoothEmbedding f ∈ Hᗮ) :
    harrisUnitarySmoothProjection L hA f = 0 :=
  harrisUnitarySmoothProjection_eq L hA (by rw [map_zero]; exact H.zero_mem)
    (by rw [map_zero, sub_zero]; exact hf)

/-- The smooth projection onto an invariant subspace commutes with right translation. -/
theorem harrisUnitarySmoothProjection_rightAction (hA : L.HasSmoothDecomposition H)
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) (g : G¹) (f : S∞) :
    harrisUnitarySmoothProjection L hA (R g f) = R g (harrisUnitarySmoothProjection L hA f) := by
  apply harrisUnitarySmoothProjection_eq
  · rw [L.smoothEmbedding_equivariant]
    exact hHi _ _ (harrisUnitarySmoothProjection_mem L hA f)
  · rw [L.smoothEmbedding_equivariant, L.smoothEmbedding_equivariant, ← map_sub]
    exact L.rightAction_mem_orthogonal hHi g (harrisUnitarySmoothProjection_sub_mem L hA f)

/-- On square-integrable classes the smooth projection is the orthogonal projection. -/
theorem smoothEmbedding_harrisUnitarySmoothProjection (hA : L.HasSmoothDecomposition H)
    (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure))) (f : S∞) :
    letI : CompleteSpace H := hHc.completeSpace_coe
    L.smoothEmbedding (harrisUnitarySmoothProjection L hA f) =
      H.starProjection (L.smoothEmbedding f) := by
  let : CompleteSpace H := hHc.completeSpace_coe
  exact (Submodule.eq_starProjection_of_mem_orthogonal
    (harrisUnitarySmoothProjection_mem L hA f) (harrisUnitarySmoothProjection_sub_mem L hA f)).symm

/-- The orthogonal projection onto a closed invariant subspace commutes with right
translation. -/
theorem starProjection_rightAction (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) (g : G¹) (x : Lp ℂ 2 L.measure) :
    letI : CompleteSpace H := hHc.completeSpace_coe
    H.starProjection (L.rightAction g x) = L.rightAction g (H.starProjection x) := by
  let : CompleteSpace H := hHc.completeSpace_coe
  apply Submodule.eq_starProjection_of_mem_orthogonal (hHi _ _ (H.starProjection_apply_mem x))
  rw [← map_sub]
  exact L.rightAction_mem_orthogonal hHi g (Submodule.sub_starProjection_mem_orthogonal x)

/-- The smooth projection onto a closed invariant subspace commutes with the Lie action. -/
theorem harrisUnitarySmoothProjection_lie (hA : L.HasSmoothDecomposition H) [CompactSpace Q] (hn : 0 < n)
    {π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ S∞} (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) (X : 𝔤¹) (f : S∞) :
    π X (harrisUnitarySmoothProjection L hA f) = harrisUnitarySmoothProjection L hA (π X f) := by
  let : CompleteSpace H := hHc.completeSpace_coe
  exact lie_apply_comm_of_smoothEmbedding hn hπ L H.starProjection
    (starProjection_rightAction L hHc hHi) _
    (smoothEmbedding_harrisUnitarySmoothProjection L hA hHc) X f

end Projection

/-! ## Smooth parts of closed invariant subspaces as coefficient modules -/

section SmoothPart

variable (L : HarrisUnitaryQuotientL2 n I d Δ)

/-- The smooth functions whose square-integrable class lies in `H`. -/
def harrisUnitarySmoothPart (H : Submodule ℂ (Lp ℂ 2 L.measure)) : Submodule ℂ S∞ :=
  H.comap L.smoothEmbedding

theorem harrisUnitarySmoothPart_compact {H : Submodule ℂ (Lp ℂ 2 L.measure)}
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) :
    ∀ k : Kc, ∀ v ∈ harrisUnitarySmoothPart L H, R∞ k v ∈ harrisUnitarySmoothPart L H := by
  intro k v hv
  change L.smoothEmbedding (R (k : G¹) v) ∈ H
  rw [L.smoothEmbedding_equivariant]
  exact hHi _ _ hv

theorem harrisUnitarySmoothPart_lie [CompactSpace Q] (hn : 0 < n)
    {π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ S∞} (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    {H : Submodule ℂ (Lp ℂ 2 L.measure)} (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) :
    ∀ X : 𝔤¹, ∀ v ∈ harrisUnitarySmoothPart L H, π X v ∈ harrisUnitarySmoothPart L H :=
  fun X _ hv => smoothEmbedding_lie_mem hn hπ L hHc hHi X hv

/-- The inclusion of the smooth part as a coefficient intertwiner. -/
def harrisUnitarySmoothPartInclusion [CompactSpace Q] (hn : 0 < n)
    {π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ S∞} (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    {H : Submodule ℂ (Lp ℂ 2 L.measure)} (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) :
    coefficientIntertwiners (harrisUnitaryRestrictCompact _ (harrisUnitarySmoothPart_compact L hHi))
      (BGChase.restrictLie π _ (harrisUnitarySmoothPart_lie L hn hπ hHc hHi)) R∞ π :=
  ⟨(harrisUnitarySmoothPart L H).subtype,
    mem_coefficientIntertwiners.mpr ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- The smooth projection onto the smooth part as a coefficient intertwiner. -/
def harrisUnitarySmoothPartProjection [CompactSpace Q] (hn : 0 < n)
    {π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ S∞} (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    {H : Submodule ℂ (Lp ℂ 2 L.measure)} (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) (hA : L.HasSmoothDecomposition H) :
    coefficientIntertwiners R∞ π
      (harrisUnitaryRestrictCompact _ (harrisUnitarySmoothPart_compact L hHi))
      (BGChase.restrictLie π _ (harrisUnitarySmoothPart_lie L hn hπ hHc hHi)) :=
  ⟨(harrisUnitarySmoothProjection L hA).codRestrict _ (harrisUnitarySmoothProjection_mem L hA),
    mem_coefficientIntertwiners.mpr
      ⟨fun k v => Subtype.ext (harrisUnitarySmoothProjection_rightAction L hA hHi (k : G¹) v),
        fun X v => Subtype.ext (harrisUnitarySmoothProjection_lie L hA hn hπ hHc hHi X v).symm⟩⟩

theorem harrisUnitarySmoothPartInclusion_comp_projection [CompactSpace Q] (hn : 0 < n)
    {π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ S∞} (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    {H : Submodule ℂ (Lp ℂ 2 L.measure)} (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) (hA : L.HasSmoothDecomposition H) :
    (harrisUnitarySmoothPartInclusion L hn hπ hHc hHi).1.comp
      (harrisUnitarySmoothPartProjection L hn hπ hHc hHi hA).1 =
      harrisUnitarySmoothProjection L hA :=
  LinearMap.ext fun _ => rfl

theorem harrisUnitarySmoothPartProjection_comp_inclusion [CompactSpace Q] (hn : 0 < n)
    {π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ S∞} (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    {H : Submodule ℂ (Lp ℂ 2 L.measure)} (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) (hA : L.HasSmoothDecomposition H) :
    (harrisUnitarySmoothPartProjection L hn hπ hHc hHi hA).1.comp
      (harrisUnitarySmoothPartInclusion L hn hπ hHc hHi).1 = LinearMap.id :=
  LinearMap.ext fun v => Subtype.ext (harrisUnitarySmoothProjection_eq_self L hA v.2)

/-- Projecting the smooth part of `H'` onto the smooth part of an orthogonal `H` gives `0`. -/
theorem harrisUnitarySmoothPartProjection_comp_inclusion_eq_zero [CompactSpace Q] (hn : 0 < n)
    {π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ S∞} (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    {H H' : Submodule ℂ (Lp ℂ 2 L.measure)} (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) (hA : L.HasSmoothDecomposition H)
    (hH'c : IsClosed (H' : Set (Lp ℂ 2 L.measure)))
    (hH'i : ∀ g f, f ∈ H' → L.rightAction g f ∈ H') (horth : ∀ x ∈ H', x ∈ Hᗮ) :
    (harrisUnitarySmoothPartProjection L hn hπ hHc hHi hA).1.comp
      (harrisUnitarySmoothPartInclusion L hn hπ hH'c hH'i).1 = 0 :=
  LinearMap.ext fun v => Subtype.ext (harrisUnitarySmoothProjection_eq_zero L hA (horth _ v.2))

end SmoothPart

/-! ## Compact-finite constituents inside smooth parts -/

section Constituent

variable (L : HarrisUnitaryQuotientL2 n I d Δ)

theorem harrisUnitaryConstituent_le_smoothPart (H : Submodule ℂ (Lp ℂ 2 L.measure)) :
    harrisUnitaryConstituent L H ≤ harrisUnitarySmoothPart L H :=
  fun _ hv => hv.1

/-- The inclusion of the compact-finite constituent of `H` into the smooth part of `H`. -/
def harrisUnitaryConstituentInclusion [CompactSpace Q] (hn : 0 < n)
    {π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ S∞} (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    {H : Submodule ℂ (Lp ℂ 2 L.measure)} (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) :
    coefficientIntertwiners
      (harrisUnitaryRestrictCompact _ (harrisUnitaryConstituent_compact L hHi))
      (BGChase.restrictLie π _ (harrisUnitaryConstituent_lie hn hπ L hHc hHi))
      (harrisUnitaryRestrictCompact _ (harrisUnitarySmoothPart_compact L hHi))
      (BGChase.restrictLie π _ (harrisUnitarySmoothPart_lie L hn hπ hHc hHi)) :=
  ⟨Submodule.inclusion (harrisUnitaryConstituent_le_smoothPart L H),
    mem_coefficientIntertwiners.mpr ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- Every compact-finite vector of the smooth part lies in the constituent. -/
theorem harrisUnitaryConstituentInclusion_range [CompactSpace Q] (hn : 0 < n)
    {π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ S∞} (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    {H : Submodule ℂ (Lp ℂ 2 L.measure)} (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) (v : harrisUnitarySmoothPart L H)
    (hv : FiniteVectors.IsFiniteVector
      (harrisUnitaryRestrictCompact _ (harrisUnitarySmoothPart_compact L hHi)) v) :
    v ∈ LinearMap.range (harrisUnitaryConstituentInclusion L hn hπ hHc hHi).1 := by
  let T : (harrisUnitaryRestrictCompact _ (harrisUnitarySmoothPart_compact L hHi)).IntertwiningMap
      R∞ :=
    { toLinearMap := (harrisUnitarySmoothPart L H).subtype
      isIntertwining' := fun _ => by ext; rfl }
  have hfin : FiniteVectors.IsFiniteVector R∞ (v : S∞) :=
    (FiniteVectors.isFiniteVector_map_iff T Subtype.val_injective v).mpr hv
  exact ⟨⟨v, v.2, hfin⟩, rfl⟩

/-- The relative cohomology of the compact-finite constituent agrees with that of the smooth
part (Borel–Wallach I.2.2 and I.5.1). -/
def harrisUnitaryConstituentCohomologyEquiv [CompactSpace Q] (hn : 0 < n)
    {π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ S∞} (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    {H : Submodule ℂ (Lp ℂ 2 L.measure)} (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H)
    {W : Type} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (σK : Representation ℂ Kc W) (ξ : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ W) (q : ℕ) :
    (P).tensorCohomology
        (harrisUnitaryRestrictCompact _ (harrisUnitaryConstituent_compact L hHi))
        (BGChase.restrictLie π _ (harrisUnitaryConstituent_lie hn hπ L hHc hHi)) σK ξ q ≃ₗ[ℂ]
      (P).tensorCohomology
        (harrisUnitaryRestrictCompact _ (harrisUnitarySmoothPart_compact L hHi))
        (BGChase.restrictLie π _ (harrisUnitarySmoothPart_lie L hn hπ hHc hHi)) σK ξ q :=
  (P).cohomologyTensorEquivOfFiniteVectors σK ξ (harrisUnitaryConstituentInclusion L hn hπ hHc hHi)
    (Submodule.inclusion_injective (harrisUnitaryConstituent_le_smoothPart L H))
    (harrisUnitaryConstituentInclusion_range L hn hπ hHc hHi) q

end Constituent

/-! ## The spectral decomposition of the smooth relative cohomology -/

section Spectral

variable (L : HarrisUnitaryQuotientL2 n I d Δ)

/-- The smooth parts of a Hilbert decomposition into closed invariant subspaces decompose the
smooth relative cohomology, given the smooth projections, the finiteness of the cohomology and
the separation of coboundaries. -/
def harrisUnitarySmoothCohomologyEquivDirectSum [DiscreteTopology Δ] [CompactSpace Q]
    (hn : 1 < n) {π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ S∞}
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    {J : Type} (H : J → Submodule ℂ (Lp ℂ 2 L.measure))
    (hHc : ∀ j, IsClosed (H j : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ j g f, f ∈ H j → L.rightAction g f ∈ H j)
    (hsum : IsHilbertSum ℂ (fun j => ↥(H j)) (fun j => (H j).subtypeₗᵢ))
    (hdec : ∀ j, L.HasSmoothDecomposition (H j))
    (hC1 : HarrisUnitarySmoothCohomologyFiniteStatement n I d)
    (hC2 : HarrisUnitarySmoothSeparationStatement n I d)
    {W : Type} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (ρ : Representation ℂ G¹ W) (ξ : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hξ : IsHarrisUnitaryDifferential ρ ξ) (q : ℕ) :
    (P).tensorCohomology R∞ π (ρ.comp (Kc).subtype) ξ q ≃ₗ[ℂ]
      (⨁ j, (P).tensorCohomology
        (harrisUnitaryRestrictCompact _ (harrisUnitarySmoothPart_compact L (hHi j)))
        (BGChase.restrictLie π _
          (harrisUnitarySmoothPart_lie L (Nat.zero_lt_of_lt hn) hπ (hHc j) (hHi j)))
        (ρ.comp (Kc).subtype) ξ q) :=
  haveI := hC1 hn Δ inferInstance inferInstance π hπ W ρ ξ hξ q
  (P).tensorCohomologyEquivDirectSumOfProjections (ρ.comp (Kc).subtype) ξ q
    (fun j => harrisUnitarySmoothPartInclusion L (Nat.zero_lt_of_lt hn) hπ (hHc j) (hHi j))
    (fun j => harrisUnitarySmoothPartProjection L (Nat.zero_lt_of_lt hn) hπ (hHc j) (hHi j)
      (hdec j))
    (fun j => harrisUnitarySmoothPartProjection_comp_inclusion L _ hπ (hHc j) (hHi j) (hdec j))
    (fun j k hjk => harrisUnitarySmoothPartProjection_comp_inclusion_eq_zero L _ hπ (hHc j)
      (hHi j) (hdec j) (hHc k) (hHi k) fun x hx =>
        (Submodule.mem_orthogonal _ _).mpr fun u hu => hsum.OrthogonalFamily hjk ⟨u, hu⟩ ⟨x, hx⟩)
    (fun v hv => by
      apply L.smoothEmbedding_injective
      rw [map_zero]
      refine eq_zero_of_forall_mem_orthogonal hsum fun j => ?_
      have h := harrisUnitarySmoothProjection_sub_mem L (hdec j) v
      have hv0 : harrisUnitarySmoothProjection L (hdec j) v = 0 := congrArg Subtype.val (hv j)
      rwa [hv0, map_zero, sub_zero] at h)
    (fun q c hc hb => hC2 hn Δ inferInstance inferInstance π hπ L J H hHc hHi hsum
      (fun j => harrisUnitarySmoothProjection L (hdec j))
      (fun j f => ⟨harrisUnitarySmoothProjection_mem L (hdec j) f,
        harrisUnitarySmoothProjection_sub_mem L (hdec j) f⟩)
      W ρ ξ hξ q (hC1 hn Δ inferInstance inferInstance π hπ W ρ ξ hξ (q + 1)) c hc
      fun j => by
        obtain ⟨b, hb', hdb⟩ := hb j
        exact ⟨b, hb', by rw [hdb, harrisUnitarySmoothPartInclusion_comp_projection]⟩)

/-- The spectral summands of a Hilbert decomposition into irreducible closed invariant
subspaces, built from Harish-Chandra's theorems. -/
def harrisUnitarySpectralSummand [DiscreteTopology Δ] [CompactSpace Q] (hn : 1 < n)
    {π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ S∞} (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (hB : HarrisUnitaryHarishChandraStatement n I d) (H : Submodule ℂ (Lp ℂ 2 L.measure))
    (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) (hH0 : H ≠ ⊥)
    (hHirr : ∀ T : Submodule ℂ (Lp ℂ 2 L.measure), T ≤ H →
      IsClosed (T : Set (Lp ℂ 2 L.measure)) →
      (∀ g f, f ∈ T → L.rightAction g f ∈ T) → T = ⊥ ∨ T = H) :
    HarrisUnitaryMatsushimaSummand n I d Δ L π :=
  HarrisUnitaryMatsushimaSummand.ofHilbert (Nat.zero_lt_of_lt hn) hπ L H hHc hHi hH0 hHirr
    (hB hn Δ inferInstance inferInstance π hπ L H hHc hHi hH0 hHirr).1
    (hB hn Δ inferInstance inferInstance π hπ L H hHc hHi hH0 hHirr).2

/-- Matsushima's decomposition along a given Hilbert decomposition into irreducible closed
invariant subspaces. -/
theorem harrisUnitaryMatsushimaSpectrum_of_decomposition [DiscreteTopology Δ] [CompactSpace Q]
    (hn : 1 < n) {π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ S∞}
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (hA : HarrisUnitarySmoothProjectionStatement n I d)
    (hB : HarrisUnitaryHarishChandraStatement n I d)
    (hC1 : HarrisUnitarySmoothCohomologyFiniteStatement n I d)
    (hC2 : HarrisUnitarySmoothSeparationStatement n I d)
    {J : Type} (H : J → Submodule ℂ (Lp ℂ 2 L.measure))
    (hH : ∀ j, H j ≠ ⊥ ∧ IsClosed (H j : Set (Lp ℂ 2 L.measure)) ∧
      (∀ g f, f ∈ H j → L.rightAction g f ∈ H j) ∧
      ∀ T : Submodule ℂ (Lp ℂ 2 L.measure), T ≤ H j →
        IsClosed (T : Set (Lp ℂ 2 L.measure)) →
        (∀ g f, f ∈ T → L.rightAction g f ∈ T) → T = ⊥ ∨ T = H j)
    (hsum : IsHilbertSum ℂ (fun j => ↥(H j)) (fun j => (H j).subtypeₗᵢ)) :
    ∃ S : J → HarrisUnitaryMatsushimaSummand n I d Δ L π,
      IsHilbertSum ℂ (fun a => ↥(S a).hilbert) (fun a => (S a).hilbert.subtypeₗᵢ) ∧
      ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
        (ρ : Representation ℂ G¹ W) (ξ : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ W)
        (_ : IsHarrisUnitaryDifferential ρ ξ) (i : ℕ),
        Nonempty ((P).tensorCohomology R∞ π (ρ.comp (Kc).subtype) ξ i ≃ₗ[ℂ]
          (⨁ a : J, HarrisUnitaryMatsushimaSummand.tensorCohomology n I d Δ L π (S a) ρ ξ i)) := by
  have hdec : ∀ j, L.HasSmoothDecomposition (H j) := fun j =>
    hA hn Δ inferInstance inferInstance L (H j) (hH j).2.1 (hH j).2.2.1
  refine ⟨fun j => harrisUnitarySpectralSummand L hn hπ hB (H j) (hH j).2.1 (hH j).2.2.1
    (hH j).1 (hH j).2.2.2, hsum, fun W _ _ _ ρ ξ hξ i => ⟨?_⟩⟩
  exact (harrisUnitarySmoothCohomologyEquivDirectSum L hn hπ H (fun j => (hH j).2.1)
    (fun j => (hH j).2.2.1) hsum hdec hC1 hC2 ρ ξ hξ i).trans
    (DFinsupp.mapRange.linearEquiv fun j =>
      (harrisUnitaryConstituentCohomologyEquiv L (Nat.zero_lt_of_lt hn) hπ (hH j).2.1
        (hH j).2.2.1 (ρ.comp (Kc).subtype) ξ i).symm)

end Spectral

/-- Matsushima's decomposition for the norm-one group (`HarrisUnitaryMatsushimaSpectrumStatement`)
follows from the smooth regularity of spectral projections, Harish-Chandra's admissibility and
irreducibility theorems, the finiteness of the smooth relative cohomology and the separation of
coboundaries. -/
theorem harrisUnitaryMatsushimaSpectrum_of_inputs
    (hA : HarrisUnitarySmoothProjectionStatement n I d)
    (hB : HarrisUnitaryHarishChandraStatement n I d)
    (hC1 : HarrisUnitarySmoothCohomologyFiniteStatement n I d)
    (hC2 : HarrisUnitarySmoothSeparationStatement n I d) :
    HarrisUnitaryMatsushimaSpectrumStatement n I d := by
  intro hn Δ' hdisc hcomp π hπ
  have h := harrisUnitaryQuotientL2_discreteDecomposition n I d Δ' hdisc hcomp
  obtain ⟨A, hAprop, hsum⟩ := h
  exact ⟨harrisUnitaryQuotientL2 n I d Δ' hdisc hcomp, A,
    harrisUnitaryMatsushimaSpectrum_of_decomposition _ hn hπ hA hB hC1 hC2
      (fun a : A => a.val) (fun a => hAprop a.val a.2) hsum⟩

end Langlands.Shimura
