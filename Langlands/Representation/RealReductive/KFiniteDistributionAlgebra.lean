import Langlands.Representation.Archimedean.CompactManifoldTestAverage
import Langlands.Representation.Archimedean.HarishChandraRadialConjugationTrace
import Langlands.Representation.RealReductive.ExponentialChartDifferential
import Langlands.Representation.RealReductive.HarishChandraModule
import Langlands.Representation.RealReductive.Induction
import Langlands.Representation.RealReductive.IntegratedOperator
import Langlands.RingTheory.TwistedCocentre

/-!
# The convolution algebra `R(𝔤, K)` of `K`-finite distributions supported on `K`
-/

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Analysis Langlands.LinearLieGroup MeasureTheory
open scoped Manifold ContDiff TensorProduct _root_.Topology

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- **The test functions `C_c^∞(G)`**: the complex functions on `G` that are smooth for the
exponential charts `R.expChartedSpace` and have compact support. -/
def smoothTestFunctions : Submodule ℂ (G → ℂ) :=
  letI := moduleNormedRing 𝔸
  letI := moduleNormedAlgebra 𝔸
  letI := R.expChartedSpace
  manifoldTestFunctions 𝓘(ℝ, R.lieAlgebra) G

theorem mem_smoothTestFunctions {f : G → ℂ} :
    f ∈ R.smoothTestFunctions ↔
      (letI := moduleNormedRing 𝔸
       letI := moduleNormedAlgebra 𝔸
       letI := R.expChartedSpace
       ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f) ∧ HasCompactSupport f :=
  Iff.rfl

section Smooth

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)

private local instance : FiniteDimensional ℝ (GroupLieAlgebra I G) :=
  inferInstanceAs (FiniteDimensional ℝ R.lieAlgebra)

/-- The test functions of `R` are the manifold test functions of the exponential charts. -/
private def testEquiv : R.smoothTestFunctions ≃ₗ[ℂ] ManifoldTestFunction I G :=
  LinearEquiv.refl ℂ _

/-- Composition with a homeomorphism of `G` that is smooth preserves `C_c^∞(G)`. -/
theorem comp_mem_smoothTestFunctions {f : G → ℂ} (hf : f ∈ R.smoothTestFunctions)
    (Φ : G ≃ₜ G) (hΦ : ContMDiff I I ∞ Φ) : f ∘ Φ ∈ R.smoothTestFunctions :=
  ⟨hf.1.comp hΦ, hf.2.comp_homeomorph Φ⟩

/-- The complexification `𝔤_ℂ → ℂ ⊗ Lie(G)` of the identification `R.expChartLieEquiv` of `𝔤`
with the tangent Lie algebra at the identity. -/
def complexChartLieHom :
    R.complexLieAlgebra →ₗ⁅ℂ⁆ Langlands.Archimedean.ComplexGroupLieAlgebra I G where
  toLinearMap := (R.expChartLieEquiv.toLinearEquiv.baseChange ℝ ℂ _ _).toLinearMap
  map_lie' {X Y} := by
    let φ := LieAlgebra.ExtendScalars.map (AlgHom.id ℝ ℂ) R.expChartLieEquiv.toLieHom
    have hφ (Z : R.complexLieAlgebra) :
        (R.expChartLieEquiv.toLinearEquiv.baseChange ℝ ℂ _ _) Z = φ Z := by
      induction Z using TensorProduct.inductionOn with
      | tmul a Z => rfl
      | add Z Z' hZ hZ' => rw [map_add, map_add, hZ, hZ']
    change (R.expChartLieEquiv.toLinearEquiv.baseChange ℝ ℂ _ _) ⁅X, Y⁆ =
      ⁅(R.expChartLieEquiv.toLinearEquiv.baseChange ℝ ℂ _ _) X,
        (R.expChartLieEquiv.toLinearEquiv.baseChange ℝ ℂ _ _) Y⁆
    rw [hφ, hφ, hφ, LieHom.map_lie]

/-- **The action of `U(𝔤_ℂ)` on `C_c^∞(G)` by right-invariant differentiation**: `X ∈ 𝔤`
acts by `(X f)(g) = d/dt f(g exp(tX))|_{t=0}`. This is right convolution by the distributions
supported at `1` (`f ↦ f * ǔ`), so `u ↦ (f ↦ u(y ↦ f(x y)))` is an algebra map. -/
def envelopingTestAction :
    UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra →ₐ[ℂ] Module.End ℂ R.smoothTestFunctions :=
  (Langlands.Archimedean.rightRegularTestEnvelopingAction (E := R.lieAlgebra) (G := G)).comp
    (UniversalEnvelopingAlgebra.lift ℂ
      ((UniversalEnvelopingAlgebra.ι ℂ).comp R.complexChartLieHom))

section Average

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩

/-- The Haar measure of mass one of `K`, for the σ-algebra on `K` induced by the Borel
σ-algebra of `G`. -/
private def inducedKHaar : Measure R.maximalCompact :=
  @Measure.map _ _ R.maximalCompactMeasurableSpace _ id R.maximalCompactHaar

private instance : IsFiniteMeasure R.inducedKHaar := by
  unfold inducedKHaar
  infer_instance

private theorem integral_inducedKHaar (F : R.maximalCompact → ℂ) (hF : Continuous F) :
    ∫ k, F k ∂R.inducedKHaar = ∫ k, F k ∂R.maximalCompactHaar := by
  unfold inducedKHaar
  rw [integral_map]
  · rfl
  · refine (measurable_iff_comap_le.2 ?_).aemeasurable
    rw [MeasurableSpace.comap_id]
    exact (borel_comap (f := ((↑) : R.maximalCompact → G))).ge
  · exact hF.aestronglyMeasurable

private theorem integrable_inducedKHaar (F : R.maximalCompact → ℂ) (hF : Continuous F) :
    Integrable F R.inducedKHaar :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

/-- **Right convolution by the measure `a dk` on `K`**: for `a` continuous on `K`, the operator
`f ↦ (x ↦ ∫_K a(k) f(x k) dk)` on `C_c^∞(G)`, `dk` the Haar measure of mass one. -/
def kAverage (a : C(R.maximalCompact, ℂ)) : Module.End ℂ R.smoothTestFunctions where
  toFun f := ⟨fun x => ∫ k, a k * (f : G → ℂ) (x * k) ∂R.inducedKHaar, by
    have : T2Space G := R.isEmbedding.t2Space
    have : SecondCountableTopology G := R.secondCountableTopology
    let f' : ManifoldTestFunction I G :=
      ⟨(f : G → ℂ) ∘ Inv.inv, R.comp_mem_smoothTestFunctions f.2 (Homeomorph.inv G)
        (contMDiff_inv I ∞)⟩
    have h := R.comp_mem_smoothTestFunctions
      (Langlands.Archimedean.leftAverageManifoldTest I R.inducedKHaar f' a).2
      (Homeomorph.inv G) (contMDiff_inv I ∞)
    convert h using 1
    funext x
    simp [f', mul_inv_rev]⟩
  map_add' f g := by
    have hc (f : R.smoothTestFunctions) (x : G) :
        Continuous fun k : R.maximalCompact => a k * (f : G → ℂ) (x * k) :=
      a.continuous.mul (f.2.1.continuous.comp (continuous_const.mul continuous_subtype_val))
    apply Subtype.ext
    funext x
    simp only [Submodule.coe_add, Pi.add_apply, mul_add]
    exact integral_add (R.integrable_inducedKHaar _ (hc f x))
      (R.integrable_inducedKHaar _ (hc g x))
  map_smul' c f := by
    apply Subtype.ext
    funext x
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c]
    exact integral_const_mul c _

theorem kAverage_apply (a : C(R.maximalCompact, ℂ)) (f : R.smoothTestFunctions) (x : G) :
    (R.kAverage a f : G → ℂ) x =
      ∫ k, a k * (f : G → ℂ) (x * k) ∂R.maximalCompactHaar :=
  R.integral_inducedKHaar _
    (a.continuous.mul (f.2.1.continuous.comp (continuous_const.mul continuous_subtype_val)))

end Average

open Classical in
/-- **The pairing `⟨a, f⟩` of a distribution with a test function**: for an operator `a` of right
convolution on `C_c^∞(G)` (`a f = (x ↦ a(y ↦ f(x y)))`), the value `(a f)(1)` when `f` is a test
function, and `0` otherwise. -/
def distributionPairing (a : Module.End ℂ R.smoothTestFunctions) (f : G → ℂ) : ℂ :=
  if hf : f ∈ R.smoothTestFunctions then (a ⟨f, hf⟩ : G → ℂ) 1 else 0

/-- **The left convolution `a * ψ` of a distribution with a function**:
`(a * ψ)(z) = ⟨a, y ↦ ψ(y⁻¹ z)⟩`. -/
def leftConvolution (a : Module.End ℂ R.smoothTestFunctions) (ψ : G → ℂ) : G → ℂ :=
  fun z => R.distributionPairing a (fun y => ψ (y⁻¹ * z))

/-- **The right convolution `ψ * a` of a function with a distribution**:
`(ψ * a)(z) = ⟨a, y ↦ ψ(z y⁻¹)⟩`. -/
def rightConvolution (ψ : G → ℂ) (a : Module.End ℂ R.smoothTestFunctions) : G → ℂ :=
  fun z => R.distributionPairing a (fun y => ψ (z * y⁻¹))

/-- **The value `π(a) v` of a distribution supported on `K` at a vector**: `w = π(a) v` when, for
every continuous linear functional `ℓ` and every test function `f` equal to the matrix coefficient
`g ↦ ℓ(π(g) v)` on a neighbourhood of `K`, `ℓ(w) = ⟨a, f⟩`. For a smooth vector `v` and a
distribution `a` supported on `K` this determines `w` when `V` is locally convex
(`ℓ(π(a) v) = a(g ↦ ℓ(π(g) v))`). -/
def IsDistributionActionValue {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (π : G →* (V →L[ℂ] V)) (a : Module.End ℂ R.smoothTestFunctions) (v w : V) : Prop :=
  ∀ (ℓ : V →L[ℂ] ℂ) (f : G → ℂ), f ∈ R.smoothTestFunctions →
    f =ᶠ[𝓝ˢ (R.maximalCompact : Set G)] (fun g => ℓ (π g v)) → ℓ w = R.distributionPairing a f

/-- **The bi-`K`-finite test functions**: the `f ∈ C_c^∞(G)` whose translates
`g ↦ f(k₁ g k₂)`, `k₁, k₂ ∈ K`, lie in a finite-dimensional space. -/
def biKFiniteTestFunctions : Submodule ℂ (G → ℂ) where
  carrier := {f | f ∈ R.smoothTestFunctions ∧ ∃ W : Submodule ℂ (G → ℂ), W.FG ∧
    ∀ p : R.maximalCompact × R.maximalCompact, (fun g => f ((p.1 : G) * g * (p.2 : G))) ∈ W}
  add_mem' {f f'} hf hf' := by
    obtain ⟨hf, W, hW, hfW⟩ := hf
    obtain ⟨hf', W', hW', hfW'⟩ := hf'
    exact ⟨add_mem hf hf', W ⊔ W', hW.sup hW', fun p => Submodule.add_mem_sup (hfW p) (hfW' p)⟩
  zero_mem' := ⟨zero_mem _, ⊥, Submodule.fg_bot, fun _ => zero_mem _⟩
  smul_mem' c {f} hf := by
    obtain ⟨hf, W, hW, hfW⟩ := hf
    exact ⟨Submodule.smul_mem _ c hf, W, hW, fun p => Submodule.smul_mem W c (hfW p)⟩

/-- A function `h : G → ℂ` is a **`K`-finite density on `K`** if its restriction to
`K = R.maximalCompact` is continuous and its left translates by `K`, restricted to `K`, span a
finite-dimensional space. The measures `h dk` (`dk` the Haar measure of `K` of mass one) are
the `K`-finite measures on `K`. -/
def IsKFiniteDensity (h : G → ℂ) : Prop :=
  Continuous (fun k : R.maximalCompact => h k) ∧
    (Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
      fun x : R.maximalCompact => h ((k : G) * x))).FG

open Classical in
/-- **The operator of the measure `h dk` on `K`**: `f ↦ (x ↦ ∫_K h(k) f(x k) dk)` when `h` is
continuous on `K`, and `0` otherwise. -/
def densityOperator (h : G → ℂ) : Module.End ℂ R.smoothTestFunctions :=
  if hh : Continuous (fun k : R.maximalCompact => h k) then R.kAverage ⟨_, hh⟩ else 0

theorem densityOperator_apply {h : G → ℂ} (hh : Continuous (fun k : R.maximalCompact => h k))
    (f : R.smoothTestFunctions) (x : G) :
    (R.densityOperator h f : G → ℂ) x =
      ∫ k, h k * (f : G → ℂ) (x * k) ∂R.maximalCompactHaar := by
  rw [densityOperator, dite_eq_left_of_eq_true (eq_true hh)]
  exact R.kAverage_apply _ f x

section IntegratedOperator

attribute [local instance] maximalCompactMeasurableSpace maximalCompactBorelSpace

/-- **`IsDistributionActionValue` agrees with the integrated operator for `h dk`.** If `h` is
continuous on `K` and `T v = ∫_K h(k) π(k) v dk` (`HasIntegratedOperator` on `K` for the Haar
measure of mass one), then `T v` is the value `π(h dk) v` of `IsDistributionActionValue` for the
operator `densityOperator h`, for every vector `v` of a Hilbert space. -/
theorem isDistributionActionValue_densityOperator {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (π : G →* (V →L[ℂ] V)) {h : G → ℂ}
    (hh : Continuous (fun k : R.maximalCompact => h k)) {T : V →L[ℂ] V}
    (hT : HasIntegratedOperator π R.maximalCompact R.maximalCompactHaar h T) (v : V) :
    R.IsDistributionActionValue π (R.densityOperator h) v (T v) := by
  intro ℓ f hf hfeq
  obtain ⟨hint, hTv⟩ := hT v
  rw [distributionPairing, dite_eq_left_of_eq_true (eq_true hf), R.densityOperator_apply hh, hTv,
    ← ℓ.integral_comp_comm hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  simp only [one_mul, map_smul, smul_eq_mul]
  rw [hfeq.self_of_nhdsSet k.2]

end IntegratedOperator

/-- A **smooth automorphism of `G` preserving `K`**: a group automorphism `σ` of `G` such that
`σ` and `σ⁻¹` are smooth for the exponential charts and `σ(K) = K`. -/
structure SmoothKAutomorphism where
  /-- The underlying group automorphism. -/
  toMulEquiv : G ≃* G
  /-- `σ` is smooth. -/
  contMDiff_toFun :
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) ∞ toMulEquiv
  /-- `σ⁻¹` is smooth. -/
  contMDiff_invFun :
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) ∞ toMulEquiv.symm
  /-- `σ(K) = K`. -/
  map_maximalCompact : R.maximalCompact.map toMulEquiv.toMonoidHom = R.maximalCompact

namespace SmoothKAutomorphism

variable {R}

/-- The identity of `G`. -/
def refl : SmoothKAutomorphism R where
  toMulEquiv := MulEquiv.refl G
  contMDiff_toFun := contMDiff_id
  contMDiff_invFun := contMDiff_id
  map_maximalCompact := Subgroup.map_id _

/-- The composite `x ↦ σ(τ(x))`. -/
def trans (τ σ : SmoothKAutomorphism R) : SmoothKAutomorphism R where
  toMulEquiv := τ.toMulEquiv.trans σ.toMulEquiv
  contMDiff_toFun := σ.contMDiff_toFun.comp τ.contMDiff_toFun
  contMDiff_invFun := τ.contMDiff_invFun.comp σ.contMDiff_invFun
  map_maximalCompact := by
    rw [show (τ.toMulEquiv.trans σ.toMulEquiv).toMonoidHom =
      σ.toMulEquiv.toMonoidHom.comp τ.toMulEquiv.toMonoidHom from rfl, ← Subgroup.map_map,
      τ.map_maximalCompact,
      σ.map_maximalCompact]

/-- `σ` as a homeomorphism of `G`. -/
def toHomeomorph (σ : SmoothKAutomorphism R) : G ≃ₜ G where
  toEquiv := σ.toMulEquiv.toEquiv
  continuous_toFun := σ.contMDiff_toFun.continuous
  continuous_invFun := σ.contMDiff_invFun.continuous

/-- **Pull-back by `σ`** on `C_c^∞(G)`: `f ↦ f ∘ σ`. -/
def pullback (σ : SmoothKAutomorphism R) : R.smoothTestFunctions ≃ₗ[ℂ] R.smoothTestFunctions where
  toFun f := ⟨(f : G → ℂ) ∘ σ.toMulEquiv,
    R.comp_mem_smoothTestFunctions f.2 σ.toHomeomorph σ.contMDiff_toFun⟩
  invFun f := ⟨(f : G → ℂ) ∘ σ.toMulEquiv.symm,
    R.comp_mem_smoothTestFunctions f.2 σ.toHomeomorph.symm σ.contMDiff_invFun⟩
  left_inv f := Subtype.ext (funext fun x => congrArg (f : G → ℂ) (σ.toMulEquiv.apply_symm_apply x))
  right_inv f := Subtype.ext (funext fun x => congrArg (f : G → ℂ) (σ.toMulEquiv.symm_apply_apply x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The transport `σ_*` of operators on `C_c^∞(G)`**: `σ_* T = c_{σ⁻¹} ∘ T ∘ c_σ` with
`c_σ f = f ∘ σ`. For the right convolution `f ↦ f * ǎ` by a compactly supported distribution
`a`, `σ_*` gives the right convolution by the push-forward `σ_* a`; on functions,
`σ_* f = f ∘ σ⁻¹`. -/
def transport (σ : SmoothKAutomorphism R) :
    Module.End ℂ R.smoothTestFunctions ≃ₐ[ℂ] Module.End ℂ R.smoothTestFunctions :=
  σ.pullback.symm.conjAlgEquiv ℂ

theorem transport_apply_apply (σ : SmoothKAutomorphism R) (T : Module.End ℂ R.smoothTestFunctions)
    (f : R.smoothTestFunctions) (x : G) :
    (σ.transport T f : G → ℂ) x = (T (σ.pullback f) : G → ℂ) (σ.toMulEquiv.symm x) :=
  rfl

theorem transport_trans (τ σ : SmoothKAutomorphism R) (T : Module.End ℂ R.smoothTestFunctions) :
    (τ.trans σ).transport T = σ.transport (τ.transport T) :=
  rfl

end SmoothKAutomorphism

end Smooth

/-- **The algebra `R(𝔤, K)` of `K`-finite distributions on `G` supported on `K`**, realized by
right convolution on `C_c^∞(G)` (`a` acts by `f ↦ (x ↦ a(y ↦ f(x y)))`, which is
multiplicative in `a` for the convolution of distributions). It is the non-unital subalgebra
generated by the operators of the distributions `σ_*(u * h dk)`, for `u ∈ U(𝔤_ℂ)`, `h` a
`K`-finite density on `K` and `σ` a smooth automorphism of `G` preserving `K`. Since
`σ_*(u * h dk) = dσ(u) * (h ∘ σ⁻¹) dk`, these are the convolutions `u * h dk`, which span the
convolution algebra of the distributions supported on `K` that are `K`-finite under left and
right translation (Knapp–Vogan 1995, §I.4: the definition, p. 67, Corollary 1.71, p. 71, and
Proposition 1.83, p. 74). -/
def kFiniteDistributionAlgebra : NonUnitalSubalgebra ℂ (Module.End ℂ R.smoothTestFunctions) :=
  NonUnitalAlgebra.adjoin ℂ {T | ∃ (σ : R.SmoothKAutomorphism)
    (u : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) (h : G → ℂ), R.IsKFiniteDensity h ∧
      T = σ.transport (R.envelopingTestAction u * R.densityOperator h)}

theorem transport_mem_kFiniteDistributionAlgebra (σ : R.SmoothKAutomorphism)
    {T : Module.End ℂ R.smoothTestFunctions} (hT : T ∈ R.kFiniteDistributionAlgebra) :
    σ.transport T ∈ R.kFiniteDistributionAlgebra := by
  have hle : R.kFiniteDistributionAlgebra ≤
      R.kFiniteDistributionAlgebra.comap σ.transport.toAlgHom.toNonUnitalAlgHom := by
    refine NonUnitalAlgebra.adjoin_le ?_
    rintro _ ⟨τ, u, h, hh, rfl⟩
    exact NonUnitalAlgebra.subset_adjoin ℂ ⟨τ.trans σ, u, h, hh, (τ.transport_trans σ _).symm⟩
  exact hle hT

/-- `R(𝔤, K)` is a non-unital ring (the instance is given explicitly: unification through the
module structure of `C_c^∞(G)` makes the general instance search time out). -/
instance : NonUnitalRing R.kFiniteDistributionAlgebra :=
  @NonUnitalSubalgebra.toNonUnitalRing ℂ (Module.End ℂ R.smoothTestFunctions) _ _ _
    R.kFiniteDistributionAlgebra

variable {R} in
/-- **The transport `θ_*` on `R(𝔤, K)`** by a smooth automorphism `θ` of `G` preserving `K`. -/
def SmoothKAutomorphism.distributionTransport (σ : R.SmoothKAutomorphism) :
    R.kFiniteDistributionAlgebra →ₙₐ[ℂ] R.kFiniteDistributionAlgebra :=
  NonUnitalAlgHom.codRestrict
    (σ.transport.toAlgHom.toNonUnitalAlgHom.comp
      (NonUnitalSubalgebraClass.subtype R.kFiniteDistributionAlgebra))
    R.kFiniteDistributionAlgebra
    (fun a => R.transport_mem_kFiniteDistributionAlgebra σ a.2)

/-- **The twisted cocentre of `R(𝔤, K)`**: the quotient of `R(𝔤, K)` by the additive subgroup
spanned by the twisted commutators `θ_*(a) * b - b * a`. -/
abbrev KFiniteDistributionTwistedCocentre (σ : R.SmoothKAutomorphism) : Type _ :=
  Langlands.TwistedCocentre R.kFiniteDistributionAlgebra σ.distributionTransport

end Langlands.RealReductive.RealReductiveGroup
