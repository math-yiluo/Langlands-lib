import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransformInduced
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviGridAverage

/-!
# Spans of slices and of their partial functions

For a `K`-finite function `f` of `I(π, s)` the slices `slice B s f κ` at the points `κ` of `K`
span a finite-dimensional space of functions on the block Levi, contained in
`π_1 ⊗ ⋯ ⊗ π_m` and stable under right translation by `K_M`. The partial functions in one block
of the functions of such a space span a finite-dimensional space of `K_i`-finite functions of
`π_i`. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-! ### Partial functions of a space of functions on the Levi -/

/-- The span of the partial functions `x ↦ φ(m with its block i replaced by x)` of the functions
`φ` of a space `E` of functions on the block Levi. -/
def partialSpan (E : Submodule ℂ (B.Levi F → ℂ)) (i : Fin B.length) :
    Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ) :=
  Submodule.span ℂ {w | ∃ m : B.Levi F, ∃ φ ∈ E, w = leviPartialEvaluation m i φ}

theorem leviPartialEvaluation_mem_partialSpan {E : Submodule ℂ (B.Levi F → ℂ)} {φ : B.Levi F → ℂ}
    (hφ : φ ∈ E) (m : B.Levi F) (i : Fin B.length) :
    leviPartialEvaluation m i φ ∈ partialSpan E i :=
  Submodule.subset_span ⟨m, φ, hφ, rfl⟩

variable {π : Blocks F B}

theorem partialSpan_le_space {E : Submodule ℂ (B.Levi F → ℂ)} (hE : E ≤ leviProduct π)
    (i : Fin B.length) : partialSpan E i ≤ (π i).space := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨m, φ, hφ, rfl⟩
  exact leviPartialEvaluation_mem_space (hE hφ) m i

/-- The partial function of a product is a multiple of its factor. -/
theorem leviPartialEvaluation_prod (v : ∀ j, Langlands.GeneralLinear (B.size j) F → ℂ)
    (m : B.Levi F) (i : Fin B.length) :
    leviPartialEvaluation m i (fun m' => ∏ j, v j (m' j)) =
      (∏ j ∈ Finset.univ.erase i, v j (m j)) • v i := by
  classical
  funext x
  change ∏ j, v j (Function.update m i x j) = (∏ j ∈ Finset.univ.erase i, v j (m j)) * v i x
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- A finite-dimensional space of functions in `π_1 ⊗ ⋯ ⊗ π_m` has finite-dimensional spans of
partial functions. -/
theorem finiteDimensional_partialSpan (E : Submodule ℂ (B.Levi F → ℂ)) [FiniteDimensional ℂ E]
    (hE : E ≤ leviProduct π) (i : Fin B.length) : FiniteDimensional ℂ (partialSpan E i) := by
  classical
  obtain ⟨S₀, hS₀⟩ := (Submodule.fg_iff_finiteDimensional E).mpr inferInstance
  have hrep : ∀ x : S₀, ∃ (n : ℕ) (a : Fin n → ℂ) (v : Fin n → ∀ j, (π j).space),
      (x : B.Levi F → ℂ) = ∑ k, a k • fun m' => ∏ j,
        ((v k j : (π j).space) : Langlands.GeneralLinear (B.size j) F → ℂ) (m' j) := by
    intro x
    have hx : (x : B.Levi F → ℂ) ∈ leviProduct π := hE (hS₀ ▸ Submodule.subset_span x.2)
    obtain ⟨n, a, g, hg⟩ := Submodule.mem_span_set'.mp hx
    choose v hv using fun k => (g k).2
    refine ⟨n, a, v, ?_⟩
    rw [← hg]
    exact Finset.sum_congr rfl fun k _ => by rw [← hv k]
  choose n a v hv using hrep
  let V := Submodule.span ℂ (Set.range fun xk : Σ x : S₀, Fin (n x) =>
    ((v xk.1 xk.2 i : (π i).space) : Langlands.GeneralLinear (B.size i) F → ℂ))
  have hV : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  refine Submodule.finiteDimensional_of_le (Submodule.span_le.mpr ?_ : _ ≤ V)
  rintro _ ⟨m, φ, hφ, rfl⟩
  have hle : E ≤ V.comap (leviPartialEvaluation m i) := by
    rw [← hS₀, Submodule.span_le]
    intro x hx
    change leviPartialEvaluation m i x ∈ V
    rw [show x = ((⟨x, hx⟩ : S₀) : B.Levi F → ℂ) from rfl, hv ⟨x, hx⟩, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [map_smul, leviPartialEvaluation_prod]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨⟨x, hx⟩, k⟩, rfl⟩))
  exact hle hφ

/-- If `E` is stable under right translation by `K_{N_i}` in the block `i`, its span of partial
functions in the block `i` is stable under right translation by `K_{N_i}`. -/
theorem rightTranslation_mem_partialSpan {E : Submodule ℂ (B.Levi F → ℂ)} {i : Fin B.length}
    (hstab : ∀ φ ∈ E, ∀ k ∈ unitaryCompact F (B.size i),
      (fun x => φ (x * Pi.mulSingle i k)) ∈ E)
    {w : Langlands.GeneralLinear (B.size i) F → ℂ} (hw : w ∈ partialSpan E i)
    {k : Langlands.GeneralLinear (B.size i) F} (hk : k ∈ unitaryCompact F (B.size i)) :
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (B.size i) F) k w ∈ partialSpan E i := by
  classical
  have hle : partialSpan E i ≤ (partialSpan E i).comap
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (B.size i) F) k) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, φ, hφ, rfl⟩
    have h : Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (B.size i) F) k
        (leviPartialEvaluation m i φ) =
        leviPartialEvaluation m i (fun x => φ (x * Pi.mulSingle i k)) := by
      funext y
      change φ (Function.update m i (y * k)) = φ (Function.update m i y * Pi.mulSingle i k)
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    change _ ∈ partialSpan E i
    rw [h]
    exact leviPartialEvaluation_mem_partialSpan (hstab φ hφ k hk) m i
  exact hle hw

/-- Under the hypotheses above the partial functions are `K_i`-finite functions of `π_i`. -/
theorem partialSpan_le_KFinite (E : Submodule ℂ (B.Levi F → ℂ)) [FiniteDimensional ℂ E]
    (hE : E ≤ leviProduct π) (i : Fin B.length)
    (hstab : ∀ φ ∈ E, ∀ k ∈ unitaryCompact F (B.size i),
      (fun x => φ (x * Pi.mulSingle i k)) ∈ E) :
    partialSpan E i ≤ (π i).KFinite := by
  have := finiteDimensional_partialSpan E hE i
  intro w hw
  refine ⟨partialSpan_le_space hE i hw, (mem_kFiniteVectors_iff _ _ _).mpr ?_⟩
  refine Submodule.finiteDimensional_of_le (Submodule.span_le.mpr ?_ : _ ≤ partialSpan E i)
  rintro _ ⟨k, rfl⟩
  exact rightTranslation_mem_partialSpan hstab hw k.2

/-! ### The span of the slices at the points of `K` -/

variable (B) in
/-- The span of the slices `slice B s f κ` of `f` at the points `κ` of `K`. -/
def sliceSpan (s : Fin B.length → ℂ) (f : Langlands.GeneralLinear N F → ℂ) :
    Submodule ℂ (B.Levi F → ℂ) :=
  Submodule.span ℂ (Set.range fun κ : unitaryCompact F N =>
    slice B s f (κ : Langlands.GeneralLinear N F))

theorem slice_mem_sliceSpan (s : Fin B.length → ℂ) (f : Langlands.GeneralLinear N F → ℂ)
    {κ : Langlands.GeneralLinear N F} (hκ : κ ∈ unitaryCompact F N) :
    slice B s f κ ∈ sliceSpan B s f :=
  Submodule.subset_span ⟨⟨κ, hκ⟩, rfl⟩

/-- For a `K`-finite `f` the span of its slices at the points of `K` is finite-dimensional. -/
theorem finiteDimensional_sliceSpan (s : Fin B.length → ℂ) {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F))
      (unitaryCompact F N)) :
    FiniteDimensional ℂ (sliceSpan B s f) := by
  let W := Submodule.span ℂ (Set.range fun k' : unitaryCompact F N =>
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k' : _) f)
  have hW : FiniteDimensional ℂ W := (mem_kFiniteVectors_iff _ _ _).mp hf
  have hfin : FiniteDimensional ℂ (W.map (PrincipalSeries.sliceOne (B := B) s)) := inferInstance
  refine Submodule.finiteDimensional_of_le (Submodule.span_le.mpr ?_ :
    _ ≤ W.map (PrincipalSeries.sliceOne (B := B) s))
  rintro _ ⟨κ, rfl⟩
  have heq : slice B s f (κ : Langlands.GeneralLinear N F) =
      PrincipalSeries.sliceOne s
        (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (κ : _) f) :=
    (PrincipalSeries.slice_rightTranslation_one s f _).symm
  change slice B s f (κ : Langlands.GeneralLinear N F) ∈ _
  rw [heq]
  exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨κ, rfl⟩)

/-- The slices of a function of the covariant functions lie in `π_1 ⊗ ⋯ ⊗ π_m`. -/
theorem sliceSpan_le_leviProduct {s : Fin B.length → ℂ} {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ covariantFunctions π s) : sliceSpan B s f ≤ leviProduct π :=
  Submodule.span_le.mpr fun _ ⟨_, hκ⟩ => hκ ▸ hf.2 _

/-- The span of the slices is stable under right translation by `K_M`. -/
theorem mul_compact_mem_sliceSpan (s : Fin B.length → ℂ) (f : Langlands.GeneralLinear N F → ℂ)
    {φ : B.Levi F → ℂ} (hφ : φ ∈ sliceSpan B s f) {q : B.Levi F}
    (hq : ∀ j, q j ∈ unitaryCompact F (B.size j)) :
    (fun x => φ (x * q)) ∈ sliceSpan B s f := by
  let L : (B.Levi F → ℂ) →ₗ[ℂ] (B.Levi F → ℂ) := LinearMap.funLeft ℂ ℂ fun x => x * q
  have hle : sliceSpan B s f ≤ (sliceSpan B s f).comap L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨κ, rfl⟩
    change (fun x => slice B s f (κ : Langlands.GeneralLinear N F) (x * q)) ∈ sliceSpan B s f
    have h : (fun x => slice B s f (κ : Langlands.GeneralLinear N F) (x * q)) =
        slice B s f (B.leviEmbedding F q * κ) := by
      funext x
      exact PrincipalSeries.slice_mul_unitary s f _ x q hq
    rw [h]
    exact slice_mem_sliceSpan s f
      (mul_mem (PrincipalSeries.leviEmbedding_mem_unitaryCompact q hq) κ.2)
  exact hle hφ

/-- The span of the slices is stable under right translation by `K_{N_i}` in one block. -/
theorem mulSingle_mem_sliceSpan (s : Fin B.length → ℂ) (f : Langlands.GeneralLinear N F → ℂ)
    (i : Fin B.length) {φ : B.Levi F → ℂ} (hφ : φ ∈ sliceSpan B s f)
    {k : Langlands.GeneralLinear (B.size i) F} (hk : k ∈ unitaryCompact F (B.size i)) :
    (fun x => φ (x * Pi.mulSingle i k)) ∈ sliceSpan B s f := by
  classical
  refine mul_compact_mem_sliceSpan s f hφ fun j => ?_
  by_cases hj : j = i
  · subst hj
    simpa using hk
  · simp only [Pi.mulSingle_eq_of_ne hj]
    exact one_mem _

/-! ### Continuity -/

/-- The functions of `π_1 ⊗ ⋯ ⊗ π_m` are continuous. -/
theorem continuous_of_mem_leviProduct {φ : B.Levi F → ℂ} (hφ : φ ∈ leviProduct π) :
    Continuous φ := by
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    exact continuous_finsetProd _ fun j _ =>
      ((π j).smooth _ (v j).2).continuous.comp (continuous_apply j)
  | zero => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact continuous_const.mul hx

end Langlands.NormalizedIntertwining.Archimedean
