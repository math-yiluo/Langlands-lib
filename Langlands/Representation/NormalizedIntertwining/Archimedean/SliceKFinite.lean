import Langlands.Representation.NormalizedIntertwining.Archimedean.TitsSign
import Langlands.Representation.NormalizedIntertwining.Archimedean.ProductSpanPartial
import Langlands.Global.ArchimedeanBlockCompactLevi

/-!
# Slices of `K`-finite vectors of `I(π, s)` at points of `K`

For a `K`-finite `f ∈ I(π, s)` and `k ∈ K`, the slice of `f` at `k` lies in the algebraic tensor
product of the `(𝔤, K)`-modules of the blocks, `kFiniteLeviProduct π`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Global.ArchimedeanCompactBlocks
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator NNReal

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

private theorem normalizedDeterminantAbs_compact {n : ℕ} (k : unitaryCompact F n) :
    normalizedDeterminantAbs F n k.val = 1 := by
  have hu : k.val.val * k.val.valᴴ = 1 := Unitary.mul_star_self_of_mem k.2
  have hn := congrArg (fun M : Matrix (Fin n) (Fin n) F => ‖M.det‖) hu
  have hn' : ‖k.val.val.det‖ * ‖k.val.val.det‖ = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one, norm_mul, norm_star,
      norm_one] using hn
  have hnorm : ‖k.val.val.det‖ = 1 := by
    nlinarith [norm_nonneg k.val.val.det]
  apply Units.ext
  apply NNReal.eq
  simp [normalizedDeterminantAbs_apply, hnorm]

private theorem inducingCharacter_mul_compact (s : Fin B.length → ℂ) (m : B.Levi F)
    (q : ∀ i, unitaryCompact F (B.size i)) :
    inducingCharacter B s (m * fun i => (q i).val) = inducingCharacter B s m := by
  unfold inducingCharacter
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.mul_apply, map_mul, normalizedDeterminantAbs_compact, mul_one]

theorem leviProduct_eq_productSpan (π : Blocks F B) :
    leviProduct π = productSpan (fun i => (π i).space) := by
  unfold leviProduct productSpan
  congr 1
  ext φ
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨fun i => v i, fun i => (v i).2, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨fun i => ⟨v i, hv i⟩, rfl⟩

theorem kFiniteLeviProduct_eq_productSpan (π : Blocks F B) :
    kFiniteLeviProduct π = productSpan (fun i => (π i).KFinite) := by
  unfold kFiniteLeviProduct productSpan
  congr 1
  ext φ
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨fun i => v i, fun i => (v i).2, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨fun i => ⟨v i, hv i⟩, rfl⟩

/-- The partial evaluation `h ↦ (x ↦ (slice of h at k₀)(m with m_i = x))`, a linear map from
functions on `GL_N(F)` to functions on `GL_{N_i}(F)`. -/
def slicePartial (s : Fin B.length → ℂ) (k₀ : Langlands.GeneralLinear N F)
    (i : Fin B.length) (m : B.Levi F) :
    (Langlands.GeneralLinear N F → ℂ) →ₗ[ℂ] (Langlands.GeneralLinear (B.size i) F → ℂ) where
  toFun h x := slice B s h k₀ (Function.update m i x)
  map_add' h₁ h₂ := by
    funext x
    simp [slice, mul_add]
  map_smul' c h := by
    funext x
    simp only [slice, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem update_mul_compact (m : B.Levi F) (i : Fin B.length)
    (x : Langlands.GeneralLinear (B.size i) F) (u : unitaryCompact F (B.size i)) :
    Function.update m i (x * u.val) =
      Function.update m i x * fun j => ((Function.update (1 : ∀ j, unitaryCompact F (B.size j))
        i u) j).val := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [Function.update_of_ne hj]

/-- For `K`-finite `f ∈ I(π, s)` and `k₀ ∈ K`, every partial function of the slice of `f` at
`k₀` is a `K`-finite vector of the block. -/
theorem slice_partial_mem_KFinite {π : Blocks F B} {s : Fin B.length → ℂ}
    (f : inducedKFinite π s) (k₀ : unitaryCompact F N) (i : Fin B.length) (m : B.Levi F) :
    (fun x => slice B s (f : Langlands.GeneralLinear N F → ℂ) k₀ (Function.update m i x)) ∈
      (π i).KFinite := by
  have hslice : slice B s (f : Langlands.GeneralLinear N F → ℂ) k₀ ∈ leviProduct π :=
    (f.2.1.2 []).2 k₀
  refine ⟨?_, ?_⟩
  · rw [leviProduct_eq_productSpan] at hslice
    exact partial_mem_of_mem_productSpan _ _ hslice i m
  · refine (mem_kFiniteVectors_iff _ _ _).mpr ?_
    let pe := slicePartial (B := B) s (k₀ : Langlands.GeneralLinear N F) i m
    let S := Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : Langlands.GeneralLinear N F)
        (f : Langlands.GeneralLinear N F → ℂ))
    have hS : FiniteDimensional ℂ S := (mem_kFiniteVectors_iff _ _ _).mp f.2.2
    refine Submodule.finiteDimensional_of_le (S₂ := S.map pe) ?_
    rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    let q : ∀ j, unitaryCompact F (B.size j) := Function.update 1 i u
    let k' : unitaryCompact F N := k₀⁻¹ * compactLeviEmbedding F B q * k₀
    refine ⟨Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
      (k' : Langlands.GeneralLinear N F) (f : Langlands.GeneralLinear N F → ℂ),
      Submodule.subset_span ⟨k', rfl⟩, ?_⟩
    funext x
    change slice B s (fun y => (f : Langlands.GeneralLinear N F → ℂ) (y * (k' : Langlands.GeneralLinear N F))) k₀
        (Function.update m i x) =
      slice B s (f : Langlands.GeneralLinear N F → ℂ) k₀ (Function.update m i (x * u.val))
    rw [update_mul_compact]
    simp only [slice, inducingCharacter_mul_compact, map_mul]
    congr 2
    simp only [k', Subgroup.coe_mul, Subgroup.coe_inv, compactLeviEmbedding_val, mul_assoc,
      mul_inv_cancel_left]
    rfl

/-- For `K`-finite `f ∈ I(π, s)` and `k ∈ K`, the slice of `f` at `k` lies in the tensor product
of the `(𝔤, K)`-modules of the blocks. -/
theorem slice_mem_kFiniteLeviProduct {π : Blocks F B} {s : Fin B.length → ℂ}
    (f : inducedKFinite π s) (k : unitaryCompact F N) :
    slice B s (f : Langlands.GeneralLinear N F → ℂ) k ∈ kFiniteLeviProduct π := by
  rw [kFiniteLeviProduct_eq_productSpan]
  have hslice : slice B s (f : Langlands.GeneralLinear N F → ℂ) k ∈ leviProduct π :=
    (f.2.1.2 []).2 k
  rw [leviProduct_eq_productSpan] at hslice
  exact mem_productSpan_of_partial _ _ _ hslice fun i m => slice_partial_mem_KFinite f k i m

end Langlands.NormalizedIntertwining.Archimedean
