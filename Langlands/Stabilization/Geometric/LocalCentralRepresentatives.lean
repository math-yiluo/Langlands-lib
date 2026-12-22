import Langlands.Stabilization.Geometric.LocalHeightRepresentatives
import Langlands.TraceFormula.Ordinary.CentralTest

/-! # Almost compact tests with a central character and their representatives -/

noncomputable section
open Set
open scoped Pointwise
open Langlands.HarmonicAnalysis Langlands.HarishChandraSchwartz
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.TraceFormula.Ordinary

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {M : Type u} [Group M] [TopologicalSpace M] {B : Type v} [AddCommGroup B]

/-- The height of a left translate. -/
theorem height_mul_left (D : HeightChart M B) (z g : M) :
    D.height (z * g) = D.height g + D.linear (Additive.ofMul z) := by
  simp only [height, ofMul_mul, map_add]
  abel

/-- A function of the height invariant under the heights of `Z`. -/
def IsCentralInvariant (D : HeightChart M B) (Z : Subgroup M) (b : B → ℂ) : Prop :=
  ∀ (z : Z) (y : B), b (y + D.linear (Additive.ofMul z.val)) = b y

theorem isCentralInvariant_indicator (D : HeightChart M B) (Z : Subgroup M) {T : Set B}
    (hT : ∀ (z : Z) (y : B), y + D.linear (Additive.ofMul z.val) ∈ T ↔ y ∈ T) :
    IsCentralInvariant D Z (T.indicator 1) := fun z y => by
  by_cases h : y ∈ T
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hT z y).2 h), Pi.one_apply, Pi.one_apply]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hT z y).1 h)]

/-- The heights that some `Z`-translate moves into `proj ⁻¹' S`. -/
def centralSaturation (D : HeightChart M B) (Z : Subgroup M) {A : Type r} (proj : B → A)
    (S : Set A) : Set B :=
  {y | ∃ z : Z, proj (y + D.linear (Additive.ofMul z.val)) ∈ S}

theorem add_mem_centralSaturation_iff (D : HeightChart M B) (Z : Subgroup M) {A : Type r}
    (proj : B → A) (S : Set A) (z : Z) (y : B) :
    y + D.linear (Additive.ofMul z.val) ∈ centralSaturation D Z proj S ↔
      y ∈ centralSaturation D Z proj S := by
  constructor
  · rintro ⟨z', hz'⟩
    refine ⟨z * z', ?_⟩
    rwa [Subgroup.coe_mul, ofMul_mul, map_add, ← add_assoc]
  · rintro ⟨z', hz'⟩
    refine ⟨z⁻¹ * z', ?_⟩
    rwa [Subgroup.coe_mul, ofMul_mul, map_add, ← add_assoc, add_assoc y, ← map_add,
      ← ofMul_mul, Subgroup.coe_inv, mul_inv_cancel, ofMul_one, map_zero, add_zero]

variable [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]

/-- Arthur's space \(\mathcal H_{ac}(M_v,\zeta_v)\) in a height chart: the almost compact
tests that are `ζ⁻¹`-equivariant under `Z`. -/
def centralAc (D : HeightChart M B) (Z : Subgroup M) (ζ : Z →* Circle) : Submodule ℂ D.ac :=
  (equivariantSubmodule Z ζ).comap D.ac.subtype

theorem mem_centralAc {D : HeightChart M B} {Z : Subgroup M} {ζ : Z →* Circle} {φ : D.ac} :
    φ ∈ centralAc D Z ζ ↔ IsEquivariant Z ζ φ.val :=
  Iff.rfl

/-- Multiplication by a `Z`-invariant function of the height preserves equivariance. -/
theorem acCut_mem_centralAc (D : HeightChart M B) (Z : Subgroup M) (ζ : Z →* Circle)
    (b : B → ℂ) (hb : IsCentralInvariant D Z b) {φ : D.ac} (hφ : φ ∈ centralAc D Z ζ) :
    acCut D b φ ∈ centralAc D Z ζ := by
  rw [mem_centralAc] at hφ ⊢
  intro z g
  change b (D.height (z.val * g)) * φ.val (z.val * g) =
    (ζ z : ℂ)⁻¹ * (b (D.height g) * φ.val g)
  rw [height_mul_left, hb z, hφ z g]
  ring

variable {D : HeightChart M B} {ι : Type w}

/-- The orbital test space of the equivariant almost compact tests, with the orbital values of
the chart. Its quotient stands for \(I_{ac}(M_v,\zeta_v)\). -/
abbrev centralTests (O : OrbitalChart D ι) (Z : Subgroup M) (ζ : Z →* Circle) :
    Tests.{u,w} where
  Test := centralAc D Z ζ
  haar := O.haar
  Index := ι
  orbital i := (O.almost.orbital i).comp (centralAc D Z ζ).subtype

variable {Z : Subgroup M} {ζ : Z →* Circle}

theorem eval_classOf_centralTests (O : OrbitalChart D ι) (φ : centralAc D Z ζ) (i : ι) :
    (centralTests O Z ζ).eval i ((centralTests O Z ζ).classOf φ) =
      O.almost.eval i (O.almost.classOf φ.val) :=
  rfl

/-- The map from equivariant to all almost compact orbital classes. -/
def centralToAlmost (O : OrbitalChart D ι) (Z : Subgroup M) (ζ : Z →* Circle) :
    (centralTests O Z ζ).Q →ₗ[ℂ] O.almost.Q :=
  (centralTests O Z ζ).kernel.mapQ O.almost.kernel (centralAc D Z ζ).subtype (by
    intro φ hφ
    rw [Tests.kernel, Submodule.mem_iInf] at hφ
    rw [Submodule.mem_comap, Tests.kernel, Submodule.mem_iInf]
    exact hφ)

theorem eval_centralToAlmost (O : OrbitalChart D ι) (x : (centralTests O Z ζ).Q) (i : ι) :
    O.almost.eval i (centralToAlmost O Z ζ x) = (centralTests O Z ζ).eval i x := by
  obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ x
  rfl

theorem centralToAlmost_injective (O : OrbitalChart D ι) :
    Function.Injective (centralToAlmost O Z ζ) := fun x y h =>
  (orbitalQuotient (centralTests O Z ζ)).2 _ _ fun i => by
    rw [← eval_centralToAlmost O x i, ← eval_centralToAlmost O y i, h]

/-- A class whose orbital values vanish off a `Z`-stable set of heights `T` has an
equivariant almost compact representative supported in heights in `T`. -/
theorem exists_centralRepresentative_heightSupport (O : OrbitalChart D ι)
    (x : (centralTests O Z ζ).Q) (T : Set B)
    (hT : ∀ (z : Z) (y : B), y + D.linear (Additive.ofMul z.val) ∈ T ↔ y ∈ T)
    (hx : ∀ i, O.ht i ∉ T → (centralTests O Z ζ).eval i x = 0) :
    ∃ φ : centralAc D Z ζ, (centralTests O Z ζ).classOf φ = x ∧
      ∀ g, φ.val.val g ≠ 0 → D.height g ∈ T := by
  obtain ⟨ψ, rfl⟩ := Submodule.mkQ_surjective _ x
  have hb := isCentralInvariant_indicator D Z hT
  let φ : centralAc D Z ζ := ⟨acCut D (T.indicator 1) ψ.val,
    acCut_mem_centralAc D Z ζ _ hb ψ.property⟩
  refine ⟨φ, (orbitalQuotient (centralTests O Z ζ)).2 _ _ fun i => ?_, fun g hg => ?_⟩
  · change O.almost.eval i (O.almost.classOf (acCut D (T.indicator 1) ψ.val)) =
      O.almost.eval i (O.almost.classOf ψ.val)
    rw [eval_classOf_acCut]
    by_cases h : O.ht i ∈ T
    · rw [Set.indicator_of_mem h, Pi.one_apply, one_mul]
    · rw [Set.indicator_of_notMem h, zero_mul]
      exact (hx i h).symm
  · by_contra h
    apply hg
    change T.indicator 1 (D.height g) * ψ.val.val g = 0
    rw [Set.indicator_of_notMem h, zero_mul]

omit [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M] in
/-- The closed support of an equivariant function is stable under left translation by `Z`. -/
theorem mul_mem_tsupport {f : M → ℂ} (hf : IsEquivariant Z ζ f) (z : Z) {g : M}
    (hg : g ∈ tsupport f) : z.val * g ∈ tsupport f :=
  map_mem_closure (continuous_const.mul continuous_id) hg fun h hh => by
    change f (z.val * h) ≠ 0
    rw [hf z h]
    exact mul_ne_zero (inv_ne_zero (Circle.coe_ne_zero _)) hh

/-- On each height fibre the closed support of an almost compact test is compact. -/
theorem isCompact_tsupport_inter_heightFibre (D : HeightChart M B) (φ : D.ac) (y : B) :
    IsCompact (tsupport φ.val ∩ D.height ⁻¹' {y}) := by
  have hloc : IsLocallyConstant D.height := D.loc.comp fun a => D.origin + a
  refine (φ.property.2 y).2.of_isClosed_subset
    ((isClosed_tsupport _).inter (hloc.isClosed_fiber y)) ?_
  rw [inter_comm]
  refine ((hloc.isOpen_fiber y).inter_closure).trans (closure_mono ?_)
  rintro g ⟨hgy, hg0⟩
  change point y (D.height g) * φ.val g ≠ 0
  have hgy' : D.height g = y := hgy
  simpa [point, hgy'] using hg0

/-- Representatives with the support bounds of the global products, modulo the centre. Let
`proj` send the height of the Levi group to the ambient height. If the orbital values of `x`
vanish at every orbit no `Z`-translate of which has ambient height in `S`, then `x` has a
`ζ⁻¹`-equivariant representative with one level of smoothness and compact support on every
height fibre (in particular inside `Z K` for a compact `K`), each point of whose support has
a `Z`-translate in the support with ambient height in `S`. -/
theorem exists_centralRepresentative_ambientHeight (O : OrbitalChart D ι) {A : Type r}
    (proj : B → A) (S : Set A) (x : (centralTests O Z ζ).Q)
    (hx : ∀ i, (∀ z : Z, proj (O.ht i + D.linear (Additive.ofMul z.val)) ∉ S) →
      (centralTests O Z ζ).eval i x = 0) :
    ∃ φ : centralAc D Z ζ, (centralTests O Z ζ).classOf φ = x ∧
      IsEquivariant Z ζ φ.val.val ∧
      (∃ K : CompactOpenSubgroup M, IsBiInvariant K.toSubgroup φ.val.val) ∧
      (∀ y, IsCompact (tsupport φ.val.val ∩ D.height ⁻¹' {y})) ∧
      (∀ y, ∃ K : Set M, IsCompact K ∧
        tsupport φ.val.val ∩ D.height ⁻¹' {y} ⊆ (Z : Set M) * K) ∧
      ∀ g ∈ tsupport φ.val.val, ∃ z : Z, z.val * g ∈ tsupport φ.val.val ∧
        proj (D.height (z.val * g)) ∈ S := by
  obtain ⟨φ, hφ, hsupp⟩ := exists_centralRepresentative_heightSupport O x
    (centralSaturation D Z proj S) (add_mem_centralSaturation_iff D Z proj S)
    (fun i hi => hx i fun z hz => hi ⟨z, hz⟩)
  have he : IsEquivariant Z ζ φ.val.val := φ.property
  have hloc : IsLocallyConstant D.height := D.loc.comp fun a => D.origin + a
  refine ⟨φ, hφ, he, φ.val.property.1, isCompact_tsupport_inter_heightFibre D φ.val,
    fun y => ⟨_, isCompact_tsupport_inter_heightFibre D φ.val y, fun g hg =>
      ⟨1, Z.one_mem, g, hg, one_mul g⟩⟩, fun g hg => ?_⟩
  have hT : D.height g ∈ centralSaturation D Z proj S := by
    have hcl : IsClosed (D.height ⁻¹' centralSaturation D Z proj S) :=
      ⟨hloc (centralSaturation D Z proj S)ᶜ⟩
    exact closure_minimal (fun g hg => hsupp g hg) hcl hg
  obtain ⟨z, hz⟩ := hT
  exact ⟨z, mul_mem_tsupport he z hg, by rwa [height_mul_left]⟩

end Langlands.Stabilization.Geometric
