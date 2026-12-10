import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Langlands.Representation.Unitary.Basic
import Langlands.Representation.FiniteVectors

/-!
# The Hilbert space completion of a positive definite Hermitian form

For a complex vector space `V` with a positive definite Hermitian form `c`
(an `InnerProductSpace.Core ℂ V`), `Completion c` is the completion of `V` for the norm of `c`,
a complex Hilbert space, and `embed c : V →ₗ[ℂ] Completion c` is the canonical map; it carries
`c` to the inner product (`inner_embed`) and has dense range (`denseRange_embed`). No norm or
topology on `V` itself is used outside the definitions.

A representation `ρ` of a group `K` on `V` that preserves `c` (an `InvariantPositiveForm ρ`)
extends to a representation `extendRep b` of `K` on the completion by unitary operators
(`extendRep_embed`, `inner_extendRep`). If every orbit map `k ↦ embed (ρ k x)` is continuous,
the extended action is jointly continuous (`continuous_extendRep`); for a `K`-finite vector
the orbit map is continuous as soon as every scalar coefficient `k ↦ ℓ (ρ k x)` is
(`continuous_orbit_of_isFiniteVector`).
-/

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace
open Filter Topology

universe w

namespace Langlands.Analysis

namespace FormCompletion

variable {V : Type w} [AddCommGroup V] [Module ℂ V]

/-- The norm of the positive definite Hermitian form `c` on `V` (not an instance). -/
abbrev coreNormed (c : InnerProductSpace.Core ℂ V) : NormedAddCommGroup V :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ V _ _ _ c

/-- The inner product space structure of `c` on `V` (not an instance). -/
abbrev coreInner (c : InnerProductSpace.Core ℂ V) :
    @InnerProductSpace ℂ V _ (@NormedAddCommGroup.toSeminormedAddCommGroup V (coreNormed c)) :=
  InnerProductSpace.ofCore c.toCore

/-- The uniform structure of the norm of `c` on `V` (not an instance). -/
abbrev coreUniform (c : InnerProductSpace.Core ℂ V) : UniformSpace V :=
  @PseudoMetricSpace.toUniformSpace V (@SeminormedAddCommGroup.toPseudoMetricSpace V
    (@NormedAddCommGroup.toSeminormedAddCommGroup V (coreNormed c)))

/-- The completion of `V` for the norm of the positive definite Hermitian form `c`. -/
def Completion (c : InnerProductSpace.Core ℂ V) : Type w :=
  @UniformSpace.Completion V (coreUniform c)

variable (c : InnerProductSpace.Core ℂ V)

instance : NormedAddCommGroup (Completion c) :=
  @UniformSpace.Completion.instNormedAddCommGroup V
    (@NormedAddCommGroup.toSeminormedAddCommGroup V (coreNormed c))

instance : InnerProductSpace ℂ (Completion c) :=
  @UniformSpace.Completion.innerProductSpace ℂ V _
    (@NormedAddCommGroup.toSeminormedAddCommGroup V (coreNormed c)) (coreInner c)

instance : CompleteSpace (Completion c) :=
  @UniformSpace.Completion.completeSpace V (coreUniform c)

/-- The canonical map of `V` into its completion. -/
def embed : V →ₗ[ℂ] Completion c :=
  letI := coreNormed c
  letI := coreInner c
  (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := V)).toLinearMap

theorem embed_apply (x : V) :
    embed c x = @UniformSpace.Completion.coe' V (coreUniform c) x := rfl

/-- The embedding carries the form `c` to the inner product. -/
theorem inner_embed (x y : V) : ⟪embed c x, embed c y⟫_ℂ = c.inner x y :=
  @UniformSpace.Completion.inner_coe ℂ V _
    (@NormedAddCommGroup.toSeminormedAddCommGroup V (coreNormed c)) (coreInner c) x y

theorem norm_embed_sq (x : V) : ‖embed c x‖ ^ 2 = (c.inner x x).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_embed]
  rfl

/-- The norm of `embed c x` is the norm of `x` for the form `c`. -/
theorem norm_embed (x : V) : ‖embed c x‖ = @Norm.norm V (coreNormed c).toNorm x :=
  letI := coreNormed c
  UniformSpace.Completion.norm_coe x

/-- The embedding has dense range. -/
theorem denseRange_embed : DenseRange (embed c) :=
  @UniformSpace.Completion.denseRange_coe V (coreUniform c)

/-- The embedding is injective, as `c` is definite. -/
theorem embed_injective : Function.Injective (embed c) :=
  letI := coreNormed c
  UniformSpace.Completion.coe_injective V

/-! ### Extension of an invariant representation -/

section Rep

variable {K : Type*} [Group K] {ρ : Representation ℂ K V} (b : Langlands.InvariantPositiveForm ρ)

theorem norm_embed_action (k : K) (x : V) :
    ‖embed b.toInnerProductCore (ρ k x)‖ = ‖embed b.toInnerProductCore x‖ := by
  have h1 := norm_embed_sq b.toInnerProductCore (ρ k x)
  have h2 := norm_embed_sq b.toInnerProductCore x
  have hinv : b.toInnerProductCore.inner (ρ k x) (ρ k x) = b.toInnerProductCore.inner x x :=
    b.invariant k x x
  rw [hinv, ← h2] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

/-- The operator of `k` on the completion: the continuous extension of `ρ k`. -/
def extendAction (k : K) :
    Completion b.toInnerProductCore →L[ℂ] Completion b.toInnerProductCore :=
  (embed b.toInnerProductCore ∘ₗ ρ k).extendOfNorm (embed b.toInnerProductCore)

theorem extendAction_embed (k : K) (x : V) :
    extendAction b k (embed b.toInnerProductCore x) = embed b.toInnerProductCore (ρ k x) :=
  LinearMap.extendOfNorm_eq (denseRange_embed _)
    ⟨1, fun y => by simp [norm_embed_action]⟩ x

theorem norm_extendAction (k : K) (u : Completion b.toInnerProductCore) :
    ‖extendAction b k u‖ = ‖u‖ := by
  refine (denseRange_embed _).induction_on u
    (isClosed_eq (by fun_prop) continuous_norm) fun x => ?_
  rw [extendAction_embed, norm_embed_action]

/-- The representation of `K` on the completion extending `ρ`. -/
def extendRep : K →* (Completion b.toInnerProductCore →L[ℂ] Completion b.toInnerProductCore) where
  toFun := extendAction b
  map_one' := by
    refine LinearMap.extendOfNorm_unique (denseRange_embed _) 1
      (fun y => by simp) _ ?_
    ext x
    simp
  map_mul' k₁ k₂ := by
    refine LinearMap.extendOfNorm_unique (denseRange_embed _) 1
      (fun y => by simp [norm_embed_action]) _ ?_
    ext x
    simp [extendAction_embed]

theorem extendRep_apply (k : K) : extendRep b k = extendAction b k := rfl

@[simp]
theorem extendRep_embed (k : K) (x : V) :
    extendRep b k (embed b.toInnerProductCore x) = embed b.toInnerProductCore (ρ k x) :=
  extendAction_embed b k x

theorem norm_extendRep (k : K) (u : Completion b.toInnerProductCore) :
    ‖extendRep b k u‖ = ‖u‖ :=
  norm_extendAction b k u

/-- The extended operators are unitary. -/
theorem inner_extendRep (k : K) (u u' : Completion b.toInnerProductCore) :
    ⟪extendRep b k u, extendRep b k u'⟫_ℂ = ⟪u, u'⟫_ℂ := by
  refine (denseRange_embed _).induction_on₂
    (p := fun u u' => ⟪extendRep b k u, extendRep b k u'⟫_ℂ = ⟪u, u'⟫_ℂ)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun x y => ?_) u u'
  rw [extendRep_embed, extendRep_embed, inner_embed, inner_embed]
  exact b.invariant k x y

/-- **Joint continuity of the extended action**, from the continuity of the orbit maps of the
vectors of `V`. -/
theorem continuous_extendRep [TopologicalSpace K]
    (h : ∀ x : V, Continuous fun k : K => embed b.toInnerProductCore (ρ k x)) :
    Continuous fun p : K × Completion b.toInnerProductCore => extendRep b p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨k₀, u₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨x, hx⟩ := (denseRange_embed b.toInnerProductCore).exists_dist_lt u₀
    (show 0 < ε / 4 by positivity)
  have h1 : ∀ᶠ p : K × Completion b.toInnerProductCore in 𝓝 (k₀, u₀), dist p.2 u₀ < ε / 4 :=
    (continuous_snd.tendsto (k₀, u₀)).eventually (Metric.ball_mem_nhds u₀ (by positivity))
  have h2 : ∀ᶠ p : K × Completion b.toInnerProductCore in 𝓝 (k₀, u₀),
      dist (embed b.toInnerProductCore (ρ p.1 x)) (embed b.toInnerProductCore (ρ k₀ x)) <
        ε / 4 :=
    (((h x).comp continuous_fst).tendsto (k₀, u₀)).eventually
      (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [h1, h2] with p hp1 hp2
  set e := embed b.toInnerProductCore
  have he : ∀ (k : K) (y : V), extendRep b k (e y) = e (ρ k y) := fun k y => extendRep_embed b k y
  have hsplit : extendRep b p.1 p.2 - extendRep b k₀ u₀ =
      extendRep b p.1 (p.2 - e x) + (e (ρ p.1 x) - e (ρ k₀ x)) +
        extendRep b k₀ (e x - u₀) := by
    simp only [map_sub, he]
    abel
  rw [dist_eq_norm, hsplit]
  have hxu : ‖p.2 - e x‖ ≤ ‖p.2 - u₀‖ + ‖u₀ - e x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hx' : ‖u₀ - e x‖ < ε / 4 := by rwa [dist_eq_norm] at hx
  have hp1' : ‖p.2 - u₀‖ < ε / 4 := by rwa [dist_eq_norm] at hp1
  calc ‖extendRep b p.1 (p.2 - e x) + (e (ρ p.1 x) - e (ρ k₀ x)) + extendRep b k₀ (e x - u₀)‖
      ≤ ‖extendRep b p.1 (p.2 - e x)‖ + ‖e (ρ p.1 x) - e (ρ k₀ x)‖ +
          ‖extendRep b k₀ (e x - u₀)‖ := norm_add₃_le
    _ = ‖p.2 - e x‖ + dist (e (ρ p.1 x)) (e (ρ k₀ x)) + dist u₀ (e x) := by
        rw [norm_extendRep, norm_extendRep, dist_eq_norm, dist_eq_norm, norm_sub_rev (e x)]
    _ < ε := by linarith

end Rep

/-! ### Continuity of orbit maps of finite vectors -/

/-- If `x` is a `K`-finite vector whose scalar coefficients `k ↦ ℓ (ρ k x)` are continuous,
then `k ↦ j (ρ k x)` is continuous for every linear map `j` into a topological vector space. -/
theorem continuous_orbit_of_isFiniteVector {K : Type*} [Group K] [TopologicalSpace K]
    {ρ : Representation ℂ K V} {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℂ F] (j : V →ₗ[ℂ] F) {x : V}
    (hx : Langlands.FiniteVectors.IsFiniteVector ρ x)
    (hcont : ∀ ℓ : V →ₗ[ℂ] ℂ, Continuous fun k : K => ℓ (ρ k x)) :
    Continuous fun k : K => j (ρ k x) := by
  classical
  set S := Langlands.FiniteVectors.orbitSpan ρ x
  have : Module.Finite ℂ S := hx
  let B := Module.finBasis ℂ S
  have hmem : ∀ k : K, ρ k x ∈ S := fun k => Langlands.FiniteVectors.action_mem_orbitSpan ρ k x
  choose g hg using fun i => LinearMap.exists_extend (B.coord i)
  have key : ∀ k : K, j (ρ k x) = ∑ i, g i (ρ k x) • j (B i) := by
    intro k
    have h1 : ∀ i, g i (ρ k x) = B.repr ⟨ρ k x, hmem k⟩ i := fun i => by
      have := congrArg (fun f => f ⟨ρ k x, hmem k⟩) (hg i)
      simpa using this
    simp_rw [h1]
    have h2 : ρ k x = ∑ i, B.repr ⟨ρ k x, hmem k⟩ i • (B i : V) := by
      have := congrArg Subtype.val (B.sum_repr ⟨ρ k x, hmem k⟩)
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul] at this
      exact this.symm
    conv_lhs => rw [h2]
    simp [map_sum, map_smul]
  simp_rw [key]
  exact continuous_finsetSum _ fun i _ => (hcont (g i)).smul continuous_const

/-- If `x` is a `K`-finite vector and, along a curve `γ` in `K`, every scalar coefficient
`s ↦ ℓ (ρ (γ s) x)` has derivative `ℓ w` at `t`, then `s ↦ j (ρ (γ s) x)` has derivative `j w`
at `t` for every linear map `j` into a normed space. -/
theorem hasDerivAt_orbit_of_isFiniteVector {K : Type*} [Group K]
    {ρ : Representation ℂ K V} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (j : V →ₗ[ℂ] F) {x w : V} (hx : Langlands.FiniteVectors.IsFiniteVector ρ x)
    (γ : ℝ → K) {t : ℝ}
    (hd : ∀ ℓ : V →ₗ[ℂ] ℂ, HasDerivAt (fun s => ℓ (ρ (γ s) x)) (ℓ w) t) :
    HasDerivAt (fun s => j (ρ (γ s) x)) (j w) t := by
  classical
  set S := Langlands.FiniteVectors.orbitSpan ρ x ⊔ Submodule.span ℂ {w}
  have : Module.Finite ℂ (Langlands.FiniteVectors.orbitSpan ρ x) := hx
  have : Module.Finite ℂ S := Submodule.finite_sup _ _
  let B := Module.finBasis ℂ S
  choose g hg using fun i => LinearMap.exists_extend (B.coord i)
  have key : ∀ y : V, y ∈ S → j y = ∑ i, g i y • j (B i) := by
    intro y hy
    have h1 : ∀ i, g i y = B.repr ⟨y, hy⟩ i := fun i => by
      have := congrArg (fun f => f ⟨y, hy⟩) (hg i)
      simpa using this
    simp_rw [h1]
    have h2 : y = ∑ i, B.repr ⟨y, hy⟩ i • (B i : V) := by
      have := congrArg Subtype.val (B.sum_repr ⟨y, hy⟩)
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul] at this
      exact this.symm
    conv_lhs => rw [h2]
    simp [map_sum, map_smul]
  have hmem : ∀ s, ρ (γ s) x ∈ S := fun s =>
    Submodule.mem_sup_left (Langlands.FiniteVectors.action_mem_orbitSpan ρ (γ s) x)
  have hw : w ∈ S := Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
  have hfun : (fun s => j (ρ (γ s) x)) = fun s => ∑ i, g i (ρ (γ s) x) • j (B i) :=
    funext fun s => key _ (hmem s)
  rw [hfun, key w hw]
  exact HasDerivAt.fun_sum fun i _ => (hd (g i)).smul_const (j (B i))

end FormCompletion

end Langlands.Analysis
