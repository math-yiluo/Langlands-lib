import Langlands.Automorphic.GroupSchemeUniformGrowthFrechet
import Langlands.Automorphic.GroupSchemeInvariantForms
import Mathlib.Topology.Covering.Basic

/-! # Automorphic functions on finite central coverings of adelic groups

Mœglin–Waldspurger I.1.1–I.1.3 and I.2: a topological group `E` with a continuous
surjective homomorphism `π : E → G(𝔸)` that is a covering map with finite central kernel,
a lift `σ` of the rational points `G(F)`, and continuous lifts of unipotent subgroups of
`G(𝔸)` compatible with `σ`. Smoothness, `K∞`-finiteness, `𝔷`-finiteness and moderate
growth of functions on `E` are formulated through `π` with the same plot-smooth functions,
enveloping algebra, center and adelic norm as the forms on `G(𝔸)`; the Fréchet spaces of
smooth functions of uniform moderate growth (Bernstein–Lapid §7.1) are defined on `E`. -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry NumberField Filter Topology
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
  (AdelicEnvelopingAlgebra AdelicDifferentialCommutator AdelicEnvelopingCenter
    InfinitePlotSmoothFunctions)

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E]

/-- A finite central covering of `G(𝔸)` (Mœglin–Waldspurger I.1.1): `π` is surjective,
a covering map, and its kernel is a finite subgroup of the center of `E`. -/
structure IsFiniteCentralCovering (π : E →* AdelicGroupPoints F G) : Prop where
  surjective : Function.Surjective π
  isCoveringMap : IsCoveringMap π
  finite_ker : (π.ker : Set E).Finite
  ker_le_center : π.ker ≤ Subgroup.center E

/-- A homomorphic lift of the rational points `G(F)` to the covering
(Mœglin–Waldspurger I.1.3 (1)). -/
def IsRationalLift (π : E →* AdelicGroupPoints F G)
    (σ : AdelicGroupPoints.rationalSubgroup F G →* E) : Prop :=
  ∀ q : AdelicGroupPoints.rationalSubgroup F G, π (σ q) = q

/-- A continuous homomorphic lift `jN` of a subgroup `N` of `G(𝔸)` to the covering that
agrees with the rational lift `σ` on `N ∩ G(F)` (Mœglin–Waldspurger I.1.3 (3), for the
adelic points of a unipotent radical). -/
structure IsUnipotentLift (π : E →* AdelicGroupPoints F G)
    (σ : AdelicGroupPoints.rationalSubgroup F G →* E)
    (N : Subgroup (AdelicGroupPoints F G)) (jN : N →* E) : Prop where
  continuous : Continuous jN
  lift : ∀ u : N, π (jN u) = u
  rational : ∀ (u : N) (hu : (u : AdelicGroupPoints F G) ∈ AdelicGroupPoints.rationalSubgroup F G),
    jN u = σ ⟨u, hu⟩

/-- `h` is an archimedean slice of `φ` at `e`: near the identity of `E`, the value
`φ (e y)` at a point `y` over `G(F∞)` is `h x`, where `π y` is the archimedean point `x`. -/
def IsArchimedeanSlice (π : E →* AdelicGroupPoints F G) (φ : E → ℂ) (e : E)
    (h : InfiniteAdelicGroupPoints F G → ℂ) : Prop :=
  ∀ᶠ y in 𝓝 (1 : E), ∀ x : InfiniteAdelicGroupPoints F G,
    π y = AdelicGroupPoints.ofInfinite F G x → φ (e * y) = h x

/-- A finite-level subgroup of the covering: a subgroup of the preimage of `G(𝔸_f)`
that contains a neighbourhood of the identity in that preimage. -/
def IsFiniteLevelSubgroup (π : E →* AdelicGroupPoints F G) (L : Subgroup E) : Prop :=
  (∀ y ∈ L, AdelicGroupPoints.infinite F G (π y) = 1) ∧
    ∃ V ∈ 𝓝 (1 : E), ∀ y ∈ V, AdelicGroupPoints.infinite F G (π y) = 1 → y ∈ L

/-- Left invariance under a subgroup of the covering. -/
def IsLeftInvariantUnder (Γ : Subgroup E) (φ : E → ℂ) : Prop :=
  ∀ x ∈ Γ, ∀ e : E, φ (x * e) = φ e

/-- Right invariance under a subgroup of the covering. -/
def IsRightInvariantUnder (L : Subgroup E) (φ : E → ℂ) : Prop :=
  ∀ l ∈ L, ∀ e : E, φ (e * l) = φ e

/-- Smoothness on the covering (Mœglin–Waldspurger I.2.5): `φ` is continuous, has a
plot-smooth archimedean slice at every point, and is right invariant under a finite-level
subgroup. -/
def IsSmoothFunction (π : E →* AdelicGroupPoints F G) (φ : E → ℂ) : Prop :=
  Continuous φ ∧
    (∀ e : E, ∃ h : InfinitePlotSmoothFunctions F G, IsArchimedeanSlice π φ e h.val) ∧
    ∃ L : Subgroup E, IsFiniteLevelSubgroup π L ∧ IsRightInvariantUnder L φ

/-- The full preimage in the covering of a subgroup of `G(F∞)`. -/
def infiniteSubgroupPreimage (π : E →* AdelicGroupPoints F G)
    (Kinf : Subgroup (InfiniteAdelicGroupPoints F G)) : Subgroup E :=
  (Kinf.map (AdelicGroupPoints.ofInfinite F G).toMonoidHom).comap π

/-- Finiteness under the preimage of a subgroup `Kinf` of `G(F∞)`: the right translates
of `φ` by that preimage span a finite-dimensional space. -/
def IsInfiniteSubgroupFinite (π : E →* AdelicGroupPoints F G)
    (Kinf : Subgroup (InfiniteAdelicGroupPoints F G)) (φ : E → ℂ) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : infiniteSubgroupPreimage π Kinf =>
    fun e : E => φ (e * k)))

/-- Moderate growth through `π` for the adelic norm of a matrix representation:
`|φ(e)| ≤ C ‖π e‖^r` for some `C > 0` and real `r`. -/
def HasModerateGrowth {N : ℕ} (rho : Langlands.GroupScheme.MatrixRepresentation G (Fin N))
    (π : E →* AdelicGroupPoints F G) (φ : E → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, ∀ e : E,
    ‖φ e‖ ≤ C * RepresentationGrowth.adelicSourceNorm F G rho (π e) ^ r

/-- A genuine function for a character `ε` of the kernel of the covering:
`φ (ζ e) = ε(ζ) φ(e)`. -/
def IsGenuine (π : E →* AdelicGroupPoints F G) (ε : π.ker →* ℂˣ) (φ : E → ℂ) : Prop :=
  ∀ (ζ : π.ker) (e : E), φ (ζ * e) = (ε ζ : ℂ) * φ e

section Differential

variable {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

/-- `𝔷`-finiteness on the covering: one ideal of finite codimension in the center of the
complex enveloping algebra of `G(F∞)` kills `φ` at every point, computed on every
plot-smooth archimedean slice at that point. -/
def IsCenterFinite (π : E →* AdelicGroupPoints F G) (φ : E → ℂ) : Prop :=
  ∃ J : Ideal (AdelicEnvelopingCenter F G hsmooth),
    Module.Finite ℂ (AdelicEnvelopingCenter F G hsmooth ⧸ J.restrictScalars ℂ) ∧
    ∀ z ∈ J, ∀ (e : E) (h : InfinitePlotSmoothFunctions F G), IsArchimedeanSlice π φ e h.val →
      (plotSmoothCenterAction F G hsmooth hcalc z h).val 1 = 0

/-- Automorphic functions on `Γ \ E` (Mœglin–Waldspurger I.2.17 on the covering): left
invariance under `Γ`, smoothness, finiteness under the preimage of `Kinf`,
`𝔷`-finiteness and moderate growth. -/
def IsCoverAutomorphicFunctionOn (π : E →* AdelicGroupPoints F G) (Γ : Subgroup E)
    (Kinf : Subgroup (InfiniteAdelicGroupPoints F G)) {N : ℕ}
    (rho : Langlands.GroupScheme.MatrixRepresentation G (Fin N)) (φ : E → ℂ) : Prop :=
  IsLeftInvariantUnder Γ φ ∧ IsSmoothFunction π φ ∧ IsInfiniteSubgroupFinite π Kinf φ ∧
    IsCenterFinite hsmooth hcalc π φ ∧ HasModerateGrowth rho π φ

variable {N : ℕ} (rho : Langlands.GroupScheme.MatrixRepresentation G (Fin N))

local notation "UEA" => AdelicEnvelopingAlgebra F G hsmooth

/-- Uniform moderate growth with exponent `R` on the covering: `φ` has a family of
plot-smooth archimedean slices, one at every point, such that every derivative of the
family at the identity is bounded by a multiple of `‖π e‖^R`. -/
def HasUniformGrowthExponent (π : E →* AdelicGroupPoints F G) (R : ℝ) (φ : E → ℂ) : Prop :=
  ∃ h : E → InfinitePlotSmoothFunctions F G, (∀ e : E, IsArchimedeanSlice π φ e (h e).val) ∧
    ∀ a : UEA, ∃ C : ℝ, ∀ e : E,
      ‖(plotSmoothEnvelopingAction F G hsmooth hcalc a (h e)).val 1‖ ≤
        C * RepresentationGrowth.adelicSourceNorm F G rho (π e) ^ R

/-- Left `σ(G(F))`-invariant, continuous, right `L`-invariant functions on the covering
whose derivatives all have growth exponent `R`. -/
def uniformGrowthLevelSubmodule (π : E →* AdelicGroupPoints F G)
    (σ : AdelicGroupPoints.rationalSubgroup F G →* E) (R : ℝ) (L : Subgroup E) :
    Submodule ℂ (E → ℂ) where
  carrier := {φ | IsLeftInvariantUnder σ.range φ ∧ Continuous φ ∧ IsRightInvariantUnder L φ ∧
    HasUniformGrowthExponent hsmooth hcalc rho π R φ}
  zero_mem' := by
    refine ⟨fun _ _ _ => rfl, continuous_const, fun _ _ _ => rfl, fun _ => 0,
      fun e => Eventually.of_forall fun y x _ => rfl, fun a => ⟨0, fun e => ?_⟩⟩
    simp
  add_mem' := by
    rintro φ ψ ⟨hφΓ, hφc, hφL, h, hh, hφ⟩ ⟨hψΓ, hψc, hψL, k, hk, hψ⟩
    refine ⟨fun x hx e => ?_, hφc.add hψc, fun l hl e => ?_, fun e => h e + k e,
      fun e => ?_, fun a => ?_⟩
    · simp only [Pi.add_apply, hφΓ x hx e, hψΓ x hx e]
    · simp only [Pi.add_apply, hφL l hl e, hψL l hl e]
    · filter_upwards [hh e, hk e] with y hy₁ hy₂ x hx
      simp only [Pi.add_apply, hy₁ x hx, hy₂ x hx, Submodule.coe_add]
    · obtain ⟨C, hC⟩ := hφ a
      obtain ⟨D, hD⟩ := hψ a
      refine ⟨C + D, fun e => ?_⟩
      rw [map_add]
      calc
        _ ≤ ‖(plotSmoothEnvelopingAction F G hsmooth hcalc a (h e)).val 1‖ +
            ‖(plotSmoothEnvelopingAction F G hsmooth hcalc a (k e)).val 1‖ := by
          rw [Submodule.coe_add]
          exact norm_add_le _ _
        _ ≤ C * RepresentationGrowth.adelicSourceNorm F G rho (π e) ^ R +
            D * RepresentationGrowth.adelicSourceNorm F G rho (π e) ^ R :=
          add_le_add (hC e) (hD e)
        _ = (C + D) * RepresentationGrowth.adelicSourceNorm F G rho (π e) ^ R :=
          (add_mul _ _ _).symm
  smul_mem' := by
    rintro z φ ⟨hφΓ, hφc, hφL, h, hh, hφ⟩
    refine ⟨fun x hx e => ?_, continuous_const.mul hφc, fun l hl e => ?_, fun e => z • h e,
      fun e => ?_, fun a => ?_⟩
    · simp only [Pi.smul_apply, hφΓ x hx e]
    · simp only [Pi.smul_apply, hφL l hl e]
    · filter_upwards [hh e] with y hy x hx
      simp only [Pi.smul_apply, hy x hx, Submodule.coe_smul]
    · obtain ⟨C, hC⟩ := hφ a
      refine ⟨‖z‖ * C, fun e => ?_⟩
      rw [map_smul]
      calc
        _ = ‖z‖ * ‖(plotSmoothEnvelopingAction F G hsmooth hcalc a (h e)).val 1‖ := by
          rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
          exact norm_mul _ _
        _ ≤ ‖z‖ * (C * RepresentationGrowth.adelicSourceNorm F G rho (π e) ^ R) :=
          mul_le_mul_of_nonneg_left (hC e) (norm_nonneg _)
        _ = (‖z‖ * C) * RepresentationGrowth.adelicSourceNorm F G rho (π e) ^ R :=
          (mul_assoc _ _ _).symm

/-- The space of left `σ(G(F))`-invariant, right `L`-invariant functions on the covering
of uniform moderate growth with exponent `R` for the height of a closed matrix embedding,
as a type carrying the seminorm topology below. -/
def UniformGrowthFrechetSpace (π : E →* AdelicGroupPoints F G)
    (σ : AdelicGroupPoints.rationalSubgroup F G →* E) (_hN : 0 < N)
    (_hrho : GroupScheme.IsClosedSubgroup rho) (R : ℝ) (L : Subgroup E) : Type v :=
  uniformGrowthLevelSubmodule hsmooth hcalc rho π σ R L

variable (π : E →* AdelicGroupPoints F G) (σ : AdelicGroupPoints.rationalSubgroup F G →* E)
  (hN : 0 < N) (hrho : GroupScheme.IsClosedSubgroup rho) (R : ℝ) (L : Subgroup E)

instance : AddCommGroup (UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L) :=
  inferInstanceAs (AddCommGroup (uniformGrowthLevelSubmodule hsmooth hcalc rho π σ R L))

instance : Module ℂ (UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L) :=
  inferInstanceAs (Module ℂ (uniformGrowthLevelSubmodule hsmooth hcalc rho π σ R L))

/-- The underlying function on the covering. -/
def UniformGrowthFrechetSpace.toFun
    (f : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L) : E → ℂ :=
  (f : uniformGrowthLevelSubmodule hsmooth hcalc rho π σ R L).val

/-- The family of archimedean slices chosen from the growth condition of an element. -/
def sliceFamily (f : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L) :
    E → InfinitePlotSmoothFunctions F G :=
  Classical.choose (f : uniformGrowthLevelSubmodule hsmooth hcalc rho π σ R L).property.2.2.2

/-- The weighted derivative `e ↦ (a f)(e) ‖π e‖^{-R}`, a bounded function on the covering,
with the derivative computed on the chosen archimedean slices. -/
def weightedDerivative (a : UEA)
    (f : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L) :
    lp (fun _ : E => ℂ) ∞ :=
  ⟨fun e => (plotSmoothEnvelopingAction F G hsmooth hcalc a
      (sliceFamily hsmooth hcalc rho π σ hN hrho R L f e)).val 1 *
      ((RepresentationGrowth.adelicSourceNorm F G rho (π e) ^ R : ℝ) : ℂ)⁻¹,
    by
      obtain ⟨C, hC⟩ := (Classical.choose_spec
        (f : uniformGrowthLevelSubmodule hsmooth hcalc rho π σ R L).property.2.2.2).2 a
      refine memℓp_infty ⟨C, ?_⟩
      rintro _ ⟨e, rfl⟩
      have hpos : 0 < RepresentationGrowth.adelicSourceNorm F G rho (π e) ^ R :=
        Real.rpow_pos_of_pos (RepresentationGrowth.adelicSourceNorm_pos F G rho hN (π e)) R
      simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      rw [← div_eq_mul_inv, div_le_iff₀ hpos]
      exact hC e⟩

/-- The Fréchet topology: the coarsest topology making every weighted derivative
continuous into the bounded functions with the supremum norm. -/
instance : TopologicalSpace (UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L) :=
  ⨅ a : UEA, TopologicalSpace.induced (weightedDerivative hsmooth hcalc rho π σ hN hrho R L a)
    inferInstance

end Differential

end Langlands.Covering.CentralCover
