import Langlands.Analysis.RightTranslationLpDerivative
import Langlands.Representation.RealReductive.HarishChandraModule
import Langlands.Representation.RealReductive.SmoothVectorsLie
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth

/-! # Matrix coefficients as smooth vectors of a right regular representation -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory Filter Topology
open scoped InnerProductSpace

universe u v v' w

section RightRegular

variable {G : Type v} [Group G] [TopologicalSpace G]
  {Z : Type v'} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
  [MeasurableSpace Z] [BorelSpace Z] (μ : Measure Z) [μ.IsMulRightInvariant]
  [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]

/-- The right regular representation `f ↦ f(· φ(g))` of `G` on `L²(Z, μ)` through a continuous
homomorphism `φ : G →* Z`, for a right-invariant measure `μ` on `Z`. -/
def rightRegularAlong (φ : G →* Z) (hφ : Continuous φ) : HilbertRepresentation.{v, v'} G where
  Space := Lp ℂ 2 μ
  action :=
    { toFun := fun g => (Langlands.Analysis.compactRightTranslateL2 μ (φ g)).toContinuousLinearMap
      map_one' := by
        ext1 f
        change Langlands.Analysis.compactRightRegular μ (φ 1) f = f
        rw [map_one, map_one, Module.End.one_apply]
      map_mul' := fun g h => by
        ext1 f
        change Langlands.Analysis.compactRightRegular μ (φ (g * h)) f =
          Langlands.Analysis.compactRightRegular μ (φ g)
            (Langlands.Analysis.compactRightRegular μ (φ h) f)
        rw [map_mul, map_mul, Module.End.mul_apply] }
  continuous_action := by
    have hstrong (f : Lp ℂ 2 μ) :
        Continuous fun g : G => Langlands.Analysis.compactRightRegular μ (φ g) f :=
      (Langlands.Analysis.continuous_compactRightRegular_apply μ f).comp hφ
    refine continuous_iff_continuousAt.2 fun p => ?_
    change Tendsto (fun q : G × Lp ℂ 2 μ =>
      Langlands.Analysis.compactRightRegular μ (φ q.1) q.2) (𝓝 p)
      (𝓝 (Langlands.Analysis.compactRightRegular μ (φ p.1) p.2))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun q : G × Lp ℂ 2 μ => ‖q.2 - p.2‖) (𝓝 p) (𝓝 0) := by
      have := ((continuous_snd.sub continuous_const).norm.tendsto p :
        Tendsto (fun q : G × Lp ℂ 2 μ => ‖q.2 - p.2‖) (𝓝 p) (𝓝 ‖p.2 - p.2‖))
      simpa using this
    have h2 : Tendsto (fun q : G × Lp ℂ 2 μ =>
        ‖Langlands.Analysis.compactRightRegular μ (φ q.1) p.2 -
          Langlands.Analysis.compactRightRegular μ (φ p.1) p.2‖) (𝓝 p) (𝓝 0) := by
      have := (((hstrong p.2).comp continuous_fst).sub
        (continuous_const (y := Langlands.Analysis.compactRightRegular μ (φ p.1) p.2))).norm.tendsto p
      simpa using this
    refine squeeze_zero (fun q => norm_nonneg _) (fun q => ?_) (by simpa using h1.add h2)
    calc ‖Langlands.Analysis.compactRightRegular μ (φ q.1) q.2 -
          Langlands.Analysis.compactRightRegular μ (φ p.1) p.2‖
        = ‖Langlands.Analysis.compactRightRegular μ (φ q.1) (q.2 - p.2) +
            (Langlands.Analysis.compactRightRegular μ (φ q.1) p.2 -
              Langlands.Analysis.compactRightRegular μ (φ p.1) p.2)‖ := by
          rw [map_sub]; congr 1; abel
      _ ≤ ‖Langlands.Analysis.compactRightRegular μ (φ q.1) (q.2 - p.2)‖ +
            ‖Langlands.Analysis.compactRightRegular μ (φ q.1) p.2 -
              Langlands.Analysis.compactRightRegular μ (φ p.1) p.2‖ := norm_add_le _ _
      _ = ‖q.2 - p.2‖ + ‖Langlands.Analysis.compactRightRegular μ (φ q.1) p.2 -
              Langlands.Analysis.compactRightRegular μ (φ p.1) p.2‖ := by
          rw [Langlands.Analysis.norm_compactRightRegular_apply]

variable {μ}

theorem rightRegularAlong_action_apply {φ : G →* Z} {hφ : Continuous φ} (g : G)
    (f : Lp ℂ 2 μ) :
    (rightRegularAlong μ φ hφ).action g f = Langlands.Analysis.compactRightRegular μ (φ g) f :=
  rfl

theorem isUnitary_rightRegularAlong (φ : G →* Z) (hφ : Continuous φ) :
    (rightRegularAlong μ φ hφ).IsUnitary := fun g f f' =>
  Langlands.Analysis.inner_compactRightRegular μ (φ g) f f'

end RightRegular

section Coefficient

variable {G : Type v} [Group G] [TopologicalSpace G]
  {Z : Type v'} [Group Z] [TopologicalSpace Z]

/-- The matrix coefficient `z ↦ ⟪x₀, π(ι z) u⟫` of a Hilbert representation `π` of `G`, pulled
back to `Z` along `ι : Z →* G`. -/
def coefficientAlong (π : HilbertRepresentation.{v, w} G) (ι : Z →* G) (x₀ u : π.Space) :
    Z → ℂ :=
  fun z => ⟪x₀, π.action (ι z) u⟫_ℂ

theorem continuous_coefficientAlong (π : HilbertRepresentation.{v, w} G) {ι : Z →* G}
    (hι : Continuous ι) (x₀ u : π.Space) : Continuous (coefficientAlong π ι x₀ u) := by
  have h : Continuous fun z : Z => π.action (ι z) u :=
    π.continuous_action.comp ((hι.prodMk continuous_const : Continuous fun z : Z => (ι z, u)))
  exact continuous_const.inner h

omit [TopologicalSpace Z] in
theorem coefficientAlong_add (π : HilbertRepresentation.{v, w} G) (ι : Z →* G)
    (x₀ u u' : π.Space) :
    coefficientAlong π ι x₀ (u + u') = coefficientAlong π ι x₀ u + coefficientAlong π ι x₀ u' := by
  funext z
  simp only [coefficientAlong, map_add, inner_add_right, Pi.add_apply]

omit [TopologicalSpace Z] in
theorem coefficientAlong_smul (π : HilbertRepresentation.{v, w} G) (ι : Z →* G)
    (x₀ : π.Space) (c : ℂ) (u : π.Space) :
    coefficientAlong π ι x₀ (c • u) = c • coefficientAlong π ι x₀ u := by
  funext z
  simp only [coefficientAlong, map_smul, inner_smul_right, Pi.smul_apply, smul_eq_mul]

omit [TopologicalSpace Z] in
theorem coefficientAlong_mul (π : HilbertRepresentation.{v, w} G) {ι : Z →* G} {φ : G →* Z}
    (hιφ : ∀ g, ι (φ g) = g) (x₀ u : π.Space) (z : Z) (g : G) :
    coefficientAlong π ι x₀ u (z * φ g) = coefficientAlong π ι x₀ (π.action g u) z := by
  simp only [coefficientAlong, map_mul, hιφ, mul_apply_eq_comp]

variable [MeasurableSpace Z]

open Classical in
/-- The class in `L²(Z, μ)` of the coefficient `z ↦ ⟪x₀, π(ι z) u⟫` when it is square
integrable, and `0` otherwise. -/
def coefficientLp (μ : Measure Z) (π : HilbertRepresentation.{v, w} G) (ι : Z →* G)
    (x₀ u : π.Space) : Lp ℂ 2 μ :=
  if h : MemLp (coefficientAlong π ι x₀ u) 2 μ then h.toLp _ else 0

omit [TopologicalSpace Z] in
theorem coefficientLp_of_memLp {μ : Measure Z} {π : HilbertRepresentation.{v, w} G}
    {ι : Z →* G} {x₀ u : π.Space} (h : MemLp (coefficientAlong π ι x₀ u) 2 μ) :
    coefficientLp μ π ι x₀ u = h.toLp _ := by
  simp [coefficientLp, h]

/-- On a submodule all of whose coefficients are square integrable, the coefficient map is
complex linear. -/
def coefficientLpOn (μ : Measure Z) (π : HilbertRepresentation.{v, w} G) (ι : Z →* G)
    (x₀ : π.Space) (S : Submodule ℂ π.Space)
    (hS : ∀ u ∈ S, MemLp (coefficientAlong π ι x₀ u) 2 μ) : S →ₗ[ℂ] Lp ℂ 2 μ where
  toFun u := coefficientLp μ π ι x₀ u
  map_add' u u' := by
    rw [coefficientLp_of_memLp (hS _ (u + u').2), coefficientLp_of_memLp (hS _ u.2),
      coefficientLp_of_memLp (hS _ u'.2), ← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z => by
      rw [Submodule.coe_add, coefficientAlong_add])
  map_smul' c u := by
    rw [coefficientLp_of_memLp (hS _ (c • u).2), coefficientLp_of_memLp (hS _ u.2),
      RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z => by
      rw [Submodule.coe_smul, coefficientAlong_smul])

omit [TopologicalSpace Z] in
theorem coefficientLpOn_apply {μ : Measure Z} {π : HilbertRepresentation.{v, w} G}
    {ι : Z →* G} {x₀ : π.Space} {S : Submodule ℂ π.Space}
    {hS : ∀ u ∈ S, MemLp (coefficientAlong π ι x₀ u) 2 μ} (u : S) :
    coefficientLpOn μ π ι x₀ S hS u = coefficientLp μ π ι x₀ u :=
  rfl

end Coefficient

section LieDerivative

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {Z : Type v'} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [SecondCountableTopology Z]
  [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} [SFinite μ] [μ.IsMulRightInvariant]
  [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]

/-- If `dπ(X) u = u'` and the coefficients of `u` and `u'` along `ι` are square integrable, then
the derivative along `X` of the class of the coefficient of `u` in the right regular
representation through `φ` is the class of the coefficient of `u'`. -/
theorem hasLieDerivativeFrechet_rightRegularAlong {π : HilbertRepresentation.{v, w} G}
    {ι : Z →* G} (hι : Continuous ι) {φ : G →* Z} (hφ : Continuous φ)
    (hιφ : ∀ g, ι (φ g) = g) (x₀ : π.Space) {X : R.lieAlgebra} {u u' : π.Space}
    (h : HasLieDerivativeFrechet R π.toFrechet X u u')
    (hu : MemLp (coefficientAlong π ι x₀ u) 2 μ) (hu' : MemLp (coefficientAlong π ι x₀ u') 2 μ) :
    HasLieDerivativeFrechet R (rightRegularAlong μ φ hφ).toFrechet X (hu.toLp _) (hu'.toLp _) := by
  let γ : ℝ → Z := fun t => φ (R.exp (t • X))
  have hγ : Continuous γ := hφ.comp (R.continuous_exp.comp (continuous_id.smul continuous_const))
  have hγ0 : γ 0 = 1 := by simp [γ, RealReductiveGroup.exp_zero]
  have hd : ∀ y : G, HasDerivAt (fun s : ℝ => ⟪x₀, π.action (y * R.exp (s • X)) u⟫_ℂ)
      ⟪x₀, π.action y u'⟫_ℂ 0 := fun y => by
    exact h.hasDerivAt (innerSL ℂ x₀) y
  have hder : ∀ (z : Z) (s : ℝ), HasDerivAt (fun t : ℝ => coefficientAlong π ι x₀ u (z * γ t))
      (coefficientAlong π ι x₀ u' (z * γ s)) s := by
    intro z s
    have h2 := RealReductiveGroup.hasDerivAt_mul_exp_smul R
      (f := fun y : G => ⟪x₀, π.action y u⟫_ℂ) (f' := fun y : G => ⟪x₀, π.action y u'⟫_ℂ) hd
      (ι z) s
    simpa only [coefficientAlong, γ, map_mul, hιφ] using h2
  have hD := Langlands.Analysis.hasDerivAt_compactRightRegular_oneParameter μ γ hγ hγ0
    (continuous_coefficientAlong π hι x₀ u') hu hu' hder
  rw [hasDerivAt_iff_tendsto_slope] at hD
  refine hD.congr fun t => ?_
  simp only [slope_def_module, sub_zero, hγ0, map_one, Module.End.one_apply]
  rfl

/-- `hasLieDerivativeFrechet_rightRegularAlong` stated for `coefficientLp`. -/
theorem hasLieDerivativeFrechet_coefficientLp {π : HilbertRepresentation.{v, w} G}
    {ι : Z →* G} (hι : Continuous ι) {φ : G →* Z} (hφ : Continuous φ)
    (hιφ : ∀ g, ι (φ g) = g) (x₀ : π.Space) {X : R.lieAlgebra} {u u' : π.Space}
    (h : HasLieDerivativeFrechet R π.toFrechet X u u')
    (hu : MemLp (coefficientAlong π ι x₀ u) 2 μ) (hu' : MemLp (coefficientAlong π ι x₀ u') 2 μ) :
    HasLieDerivativeFrechet R (rightRegularAlong μ φ hφ).toFrechet X
      (coefficientLp μ π ι x₀ u) (coefficientLp μ π ι x₀ u') := by
  rw [coefficientLp_of_memLp hu, coefficientLp_of_memLp hu']
  exact hasLieDerivativeFrechet_rightRegularAlong R hι hφ hιφ x₀ h hu hu'

/-- Iterated derivatives of the coefficient class: if a predicate `P` is preserved by the
derivatives `dπ(X)`, which exist on it, and the coefficients of vectors satisfying `P` are
square integrable, then the iterated derivatives of the class of the coefficient of `v` are the
classes of the coefficients of the iterated derivatives of `v`. -/
theorem iteratedLieDerivativeFrechet_coefficientLp {π : HilbertRepresentation.{v, w} G}
    {ι : Z →* G} (hι : Continuous ι) {φ : G →* Z} (hφ : Continuous φ)
    (hιφ : ∀ g, ι (φ g) = g) (x₀ : π.Space) (P : π.Space → Prop)
    (hPder : ∀ v, P v → ∀ X : R.lieAlgebra,
      HasLieDerivativeFrechet R π.toFrechet X v (lieDerivativeFrechet R π.toFrechet X v) ∧
        P (lieDerivativeFrechet R π.toFrechet X v))
    (hPL : ∀ v, P v → MemLp (coefficientAlong π ι x₀ v) 2 μ) {v : π.Space} (hv : P v)
    (Xs : List R.lieAlgebra) :
    P (iteratedLieDerivativeFrechet R π.toFrechet Xs v) ∧
      iteratedLieDerivativeFrechet R (rightRegularAlong μ φ hφ).toFrechet Xs
          (coefficientLp μ π ι x₀ v) =
        coefficientLp μ π ι x₀ (iteratedLieDerivativeFrechet R π.toFrechet Xs v) := by
  induction Xs with
  | nil => exact ⟨hv, rfl⟩
  | cons X Xs ih =>
    obtain ⟨hP, heq⟩ := ih
    obtain ⟨hd, hP'⟩ := hPder _ hP X
    refine ⟨hP', ?_⟩
    change lieDerivativeFrechet R (rightRegularAlong μ φ hφ).toFrechet X
        (iteratedLieDerivativeFrechet R (rightRegularAlong μ φ hφ).toFrechet Xs
          (coefficientLp μ π ι x₀ v)) =
      coefficientLp μ π ι x₀ (lieDerivativeFrechet R π.toFrechet X
        (iteratedLieDerivativeFrechet R π.toFrechet Xs v))
    rw [heq]
    exact (hasLieDerivativeFrechet_coefficientLp R hι hφ hιφ x₀ hd (hPL _ hP)
      (hPL _ hP')).lieDerivativeFrechet_eq

/-- Under the hypotheses of `iteratedLieDerivativeFrechet_coefficientLp`, the class of the
coefficient of `v` is a smooth vector of the right regular representation. -/
theorem coefficientLp_mem_smoothVectorsFrechet {π : HilbertRepresentation.{v, w} G}
    {ι : Z →* G} (hι : Continuous ι) {φ : G →* Z} (hφ : Continuous φ)
    (hιφ : ∀ g, ι (φ g) = g) (x₀ : π.Space) (P : π.Space → Prop)
    (hPder : ∀ v, P v → ∀ X : R.lieAlgebra,
      HasLieDerivativeFrechet R π.toFrechet X v (lieDerivativeFrechet R π.toFrechet X v) ∧
        P (lieDerivativeFrechet R π.toFrechet X v))
    (hPL : ∀ v, P v → MemLp (coefficientAlong π ι x₀ v) 2 μ) {v : π.Space} (hv : P v) :
    coefficientLp μ π ι x₀ v ∈ smoothVectorsFrechet R (rightRegularAlong μ φ hφ).toFrechet := by
  refine fun Xs => ⟨fun X => ?_, ?_⟩
  · obtain ⟨hP, heq⟩ := iteratedLieDerivativeFrechet_coefficientLp R hι hφ hιφ x₀ P hPder hPL hv Xs
    obtain ⟨hP2, heq2⟩ :=
      iteratedLieDerivativeFrechet_coefficientLp R hι hφ hιφ x₀ P hPder hPL hv (X :: Xs)
    rw [heq, heq2]
    exact hasLieDerivativeFrechet_coefficientLp R hι hφ hιφ x₀ (hPder _ hP X).1 (hPL _ hP)
      (hPL _ hP2)
  · exact (Langlands.Analysis.continuous_compactRightRegular_apply μ _).comp hφ

omit [IsTopologicalGroup G] [SecondCountableTopology Z] [SFinite μ]
  [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ] in
/-- The coefficient class intertwines `π` with the right regular representation. -/
theorem coefficientLp_action {π : HilbertRepresentation.{v, w} G} {ι : Z →* G} {φ : G →* Z}
    (hιφ : ∀ g, ι (φ g) = g) (x₀ : π.Space) {u : π.Space}
    (hu : MemLp (coefficientAlong π ι x₀ u) 2 μ) (g : G) :
    coefficientLp μ π ι x₀ (π.action g u) =
      Langlands.Analysis.compactRightRegular μ (φ g) (coefficientLp μ π ι x₀ u) := by
  have hfun : coefficientAlong π ι x₀ (π.action g u) =
      coefficientAlong π ι x₀ u ∘ (· * φ g) :=
    funext fun z => (coefficientAlong_mul π hιφ x₀ u z g).symm
  have h' : MemLp (coefficientAlong π ι x₀ (π.action g u)) 2 μ := by
    rw [hfun]
    exact hu.comp_measurePreserving (measurePreserving_mul_right μ (φ g))
  rw [coefficientLp_of_memLp h', coefficientLp_of_memLp hu,
    Langlands.Analysis.compactRightRegular_apply, Lp.toLp_compMeasurePreserving]
  exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z => by rw [hfun])

omit [SecondCountableTopology Z] [SFinite μ] in
/-- If the `K`-orbit of `v` spans a finite-dimensional space all of whose coefficients are
square integrable, then the class of the coefficient of `v` is `K`-finite for the right regular
representation. -/
theorem coefficientLp_mem_kFiniteVectors {π : HilbertRepresentation.{v, w} G} {ι : Z →* G}
    {φ : G →* Z} (hφ : Continuous φ) (hιφ : ∀ g, ι (φ g) = g) (x₀ : π.Space) {v : π.Space}
    (hv : v ∈ Langlands.Archimedean.kFiniteVectors π.toFrechet.linearRepresentation
      R.maximalCompact)
    (hL : ∀ u ∈ Submodule.span ℂ (Set.range fun k : R.maximalCompact => π.action (k : G) v),
      MemLp (coefficientAlong π ι x₀ u) 2 μ) :
    coefficientLp μ π ι x₀ v ∈ Langlands.Archimedean.kFiniteVectors
      (rightRegularAlong μ φ hφ).toFrechet.linearRepresentation R.maximalCompact := by
  let W := Submodule.span ℂ (Set.range fun k : R.maximalCompact => π.action (k : G) v)
  have : FiniteDimensional ℂ W := hv
  let A := coefficientLpOn μ π ι x₀ W hL
  have : FiniteDimensional ℂ (LinearMap.range A) := LinearMap.finiteDimensional_range A
  change FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
    (Langlands.Analysis.compactRightRegular μ (φ k) (coefficientLp μ π ι x₀ v) : Lp ℂ 2 μ)))
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range A) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, rfl⟩
  refine ⟨⟨π.action (k : G) v, Submodule.subset_span ⟨k, rfl⟩⟩, ?_⟩
  have hv1 : v ∈ W := Submodule.subset_span ⟨1, by simp⟩
  exact coefficientLp_action hιφ x₀ (hL v hv1) (k : G)

/-- Let `S` be a subspace of `π.Space` contained in the `K`-finite vectors, stable under
`π(k)` for `k ∈ K` and under the derivatives `dπ(X)`, which exist on it, and all of whose
coefficients along `ι` against `x₀` are square integrable. Then the class of the coefficient of
every `v ∈ S` lies in the Harish-Chandra space of the right regular representation. -/
theorem coefficientLp_mem_harishChandraSpace {π : HilbertRepresentation.{v, w} G}
    {ι : Z →* G} (hι : Continuous ι) {φ : G →* Z} (hφ : Continuous φ)
    (hιφ : ∀ g, ι (φ g) = g) (x₀ : π.Space) (S : Submodule ℂ π.Space)
    (hSfin : S ≤ Langlands.Archimedean.kFiniteVectors π.toFrechet.linearRepresentation
      R.maximalCompact)
    (hSK : ∀ v ∈ S, ∀ k : R.maximalCompact, π.action (k : G) v ∈ S)
    (hSder : ∀ v ∈ S, ∀ X : R.lieAlgebra,
      HasLieDerivativeFrechet R π.toFrechet X v (lieDerivativeFrechet R π.toFrechet X v) ∧
        lieDerivativeFrechet R π.toFrechet X v ∈ S)
    (hSL : ∀ v ∈ S, MemLp (coefficientAlong π ι x₀ v) 2 μ) {v : π.Space} (hv : v ∈ S) :
    coefficientLp μ π ι x₀ v ∈ harishChandraSpace R (rightRegularAlong μ φ hφ).toFrechet := by
  have hspan : Submodule.span ℂ (Set.range fun k : R.maximalCompact => π.action (k : G) v) ≤ S :=
    Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hSK v hv k)
  exact ⟨coefficientLp_mem_kFiniteVectors R hφ hιφ x₀ (hSfin hv) fun u hu => hSL u (hspan hu),
    coefficientLp_mem_smoothVectorsFrechet R hι hφ hιφ x₀ (· ∈ S) hSder hSL hv⟩

end LieDerivative

end Langlands.RealReductive
