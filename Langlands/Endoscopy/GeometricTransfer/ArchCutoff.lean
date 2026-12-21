import Langlands.Endoscopy.GeometricTransfer.ArchLocalization
import Langlands.Endoscopy.GeometricTransfer.ArchTest
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Smooth cutoffs from invariant parameters -/

noncomputable section
open Langlands.Endoscopy.SimultaneousTransfer Filter Set
open scoped Topology Manifold ContDiff
set_option autoImplicit false

namespace Langlands.Endoscopy.GeometricTransfer.ArchTest

universe u v
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {B : Type*} [TopologicalSpace B] {p : G → B}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {J : Type v}

namespace Space

variable (V : Space I G p)

/-- Dependence only on the fiber over a regular parameter. -/
def OnFibers (τ : B → P) (r : J → P) (D : J → V.tests →ₗ[ℂ] ℂ) : Prop :=
  ∀ j f, (∀ x, τ (p x) = r j → f.val x = 0) → D j f = 0

/-- Smooth functions pulled back from downstairs act on tests. -/
def Multipliers : Prop := ∀ m : B → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ (m ∘ p) →
  ∀ f : V.tests, (m ∘ p) * f.val ∈ V.tests

/-- Compactness of the projected closed support. -/
def CompactImage : Prop := ∀ f : V.tests, IsCompact (p '' tsupport f.val)

variable [LieGroup I ∞ G]

/-- Equip the raw tests of an orbital family with their smooth inductive limit topology. -/
def orbital (l : HaarFrame.{u}) (D : J → V.tests →ₗ[ℂ] ℂ) : ArchOrbital.{u,v,u} where
  tests := { Test := V.tests, haar := l, Index := J, orbital := D }
  topology := V.topology
  addGroup := V.addGroup
  smul := V.smul
  X := G
  value := V.tests.subtype

/-- The filter on regular indices is pulled back from neighborhoods of a closed set of
parameters. This includes finite unions of parameter fibers, also the empty union. -/
theorem cutoffs [FiniteDimensional ℝ P] (l : HaarFrame.{u}) (D : J → V.tests →ₗ[ℂ] ℂ)
    (τ : B → P) (r : J → P) (s : Set P) (hs : IsClosed s)
    (hτ : Continuous τ) (hτs : ContMDiff I 𝓘(ℝ, P) ∞ (τ ∘ p))
    (hc : V.CompactImage) (hm : V.Multipliers) (hd : V.OnFibers τ r D) :
    (V.orbital l D).Cutoffs ((τ ∘ p) ⁻¹' s) (comap r (𝓝ˢ s)) where
  avoids := by
    intro f hf
    change Disjoint (tsupport (f.val : G → ℂ)) ((τ ∘ p) ⁻¹' s) at hf
    let K := τ '' (p '' tsupport f.val)
    have hK : IsClosed K := ((hc f).image hτ).isClosed
    have hKs : Kᶜ ∈ 𝓝ˢ s := by
      apply hK.isOpen_compl.mem_nhdsSet.mpr
      rintro _ hy ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact disjoint_left.mp hf hx hy
    refine mem_comap.mpr ⟨Kᶜ, hKs, fun j hj => hd j f ?_⟩
    intro x hx
    by_contra hn
    exact hj ⟨p x, ⟨x, subset_tsupport _ hn, rfl⟩, hx⟩
  cut := by
    intro U hU
    obtain ⟨W, hW, hWU⟩ := mem_comap.mp hU
    obtain ⟨b, hb, hb0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
      𝓘(ℝ, P) (n := ⊤) hs (subset_interior_iff_mem_nhdsSet.mpr hW)
    let c := fun y : P => (b y : ℂ)
    have hcs : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, ℂ) ∞ c :=
      Complex.ofRealCLM.contDiff.contMDiff.comp b.contMDiff
    refine ⟨c ∘ τ ∘ p, c ∘ r, ?_, ?_, ?_⟩
    · intro x hx
      have ht : Tendsto (τ ∘ p) (𝓝 x) (𝓝ˢ s) :=
        (hτs.continuous.tendsto x).mono_right (nhds_le_nhdsSet (show τ (p x) ∈ s from hx))
      filter_upwards [ht.eventually hb] with y hy
      change (b (τ (p y)) : ℂ) = 1
      rw [show b (τ (p y)) = 1 from hy, Complex.ofReal_one]
    · intro j hj
      apply hWU
      by_contra hn
      exact hj (by change (b (r j) : ℂ) = 0; rw [hb0 _ hn, Complex.ofReal_zero])
    · intro f
      change V.tests at f
      let g : V.tests := ⟨_, hm (c ∘ τ) (hcs.comp hτs) f⟩
      refine ⟨g, fun _ => rfl, fun j => ?_⟩
      have hzero := hd j (g - c (r j) • f) (by
        intro x hx
        change c (τ (p x)) * f.val x - c (r j) * f.val x = 0
        rw [hx, sub_self])
      rw [map_sub, map_smul, sub_eq_zero] at hzero
      exact hzero

end Space

omit [Group G] in
private theorem smooth_mul {f g : G → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) : ContMDiff I 𝓘(ℝ, ℂ) ∞ (f * g) :=
  contDiff_mul.contMDiff.comp (hf.prodMk_space hg)

omit [Group G] in
theorem source_multipliers : (source I G).Multipliers :=
  fun _ hm f => ⟨smooth_mul hm f.property.1, f.property.2.mul_left⟩

omit [Group G] in
theorem source_compactImage : (source I G).CompactImage := by
  intro f
  rw [image_id]
  exact f.property.2

variable {C : Type*} [Group C] (i : C →* G) (χ : C →* ℂˣ)

theorem auxiliary_multipliers (hp : ∀ c x, p (i c * x) = p x) :
    (auxiliary I p i χ).Multipliers := by
  intro m hm f
  obtain ⟨K, hK⟩ := f.property.2.1
  refine ⟨smooth_mul hm f.property.1, ⟨K, tsupport_mul_subset_right.trans hK⟩, ?_⟩
  intro c x
  simp only [Pi.mul_apply, Function.comp_apply, hp, f.property.2.2, mul_left_comm (m (p x))]

/-- Equivariance implies saturation of support. Openness passes saturation to the closure. -/
theorem auxiliary_compactImage (hc : Continuous p) (ho : IsOpenMap p)
    (hs : Function.Surjective p) (hk : ∀ x y, p x = p y → ∃ c, i c * x = y)
    [T2Space B] : (auxiliary I p i χ).CompactImage := by
  intro f
  have hsat : p ⁻¹' (p '' Function.support f.val) = Function.support f.val := by
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro y ⟨x, hx, hxy⟩
    obtain ⟨c, rfl⟩ := hk x y hxy
    change f.val (i c * x) ≠ 0
    rw [f.property.2.2]
    exact mul_ne_zero (inv_ne_zero (χ c).ne_zero) hx
  have he : p '' tsupport f.val = closure (p '' Function.support f.val) := by
    rw [← image_preimage_eq (closure (p '' Function.support f.val)) hs,
      ho.preimage_closure_eq_closure_preimage hc, hsat]
    rfl
  obtain ⟨K, hK⟩ := f.property.2.1
  exact K.isCompact.of_isClosed_subset (he.symm ▸ isClosed_closure)
    (image_subset_iff.mpr hK)

end Langlands.Endoscopy.GeometricTransfer.ArchTest
