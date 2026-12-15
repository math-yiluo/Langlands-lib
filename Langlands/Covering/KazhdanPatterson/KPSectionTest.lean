import Langlands.Covering.KazhdanPatterson.KPPowerSection

/-! # Restriction of covering tests near a conjugacy class -/

noncomputable section
namespace Langlands.KazhdanPatterson.KPInvariantSection

open Set Filter _root_.Topology HarmonicAnalysis UnitConjugation
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {A R : Type*} [CommGroup A] [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
  {τ : CentralTwoCocycle Rˣ A} {D : LocalSplitData (projection τ)}
  (L : KPInvariantSection τ D)

/-- Move a section by a constant in the kernel. -/
def translate (k : τ.Extension) (hk : projection τ k = 1) : KPInvariantSection τ D := by
  let := D.topology
  have := D.isTopologicalGroup
  refine ⟨L.domain, L.clopen, L.stable, fun x => k * L.lift x,
    continuous_const.mul L.continuous, ?_, ?_⟩
  · intro x
    rw [map_mul, hk, one_mul, L.projects]
  · intro y x
    have hc : y * k = k * y := Subgroup.mem_center_iff.mp
      (τ.ker_projection_le_center (show k ∈ (projection τ).ker from hk)) y
    rw [L.conjugate, ← mul_assoc y k, hc, mul_assoc k y, mul_assoc k]

variable [T2Space R]

/-- Restrict to the image of the section and extend by zero in the algebra. -/
def test (f : @SchwartzBruhat τ.Extension D.topology) : SchwartzBruhat R := by
  let := D.topology
  refine SchwartzBruhat.extendZero L.clopen.2 ⟨f ∘ L.lift,
    f.locallyConstant.comp_continuous L.continuous, ?_⟩
  have hp := Units.continuous_val.comp D.continuous_projection
  refine HasCompactSupport.of_support_subset_isCompact
    (L.clopen.1.isClosedEmbedding_subtypeVal.isCompact_preimage
      (f.hasCompactSupport.isCompact.image hp)) ?_
  intro x hx
  exact ⟨L.lift x, subset_closure hx, L.projects x⟩

theorem test_apply (f : @SchwartzBruhat τ.Extension D.topology) (x : L.domain) :
    L.test f x.val = f (L.lift x) := by
  let := D.topology
  exact SchwartzBruhat.extendZero_apply_subtype L.clopen.2 _ x

include L in
/-- On a neighborhood of any lift over the domain, a single algebra test
reproduces the covering test simultaneously on every conjugate. -/
theorem exists_test (hv : IsOpenEmbedding (Units.val : Rˣ → R))
    (f : @SchwartzBruhat τ.Extension D.topology) (y : τ.Extension)
    (hy : (projection τ y : R) ∈ L.domain) :
    let := D.topology
    ∃ g : SchwartzBruhat R, ∀ᶠ z in 𝓝 y, ∀ u : τ.Extension,
      g (conjugationHomeomorph (projection τ u) (projection τ z : R)) = f (u * z * u⁻¹) := by
  let := D.topology
  let x : L.domain := ⟨_, hy⟩
  let k := y * (L.lift x)⁻¹
  have hk : projection τ k = 1 := by
    dsimp only [k]
    rw [map_mul, map_inv, show projection τ (L.lift x) = projection τ y
      from Units.ext (L.projects x), mul_inv_cancel]
  let S := L.translate k hk
  have hS : IsOpenEmbedding S.lift := by
    apply D.isLocalHomeomorph_projection.isOpenEmbedding_of_comp _ S.continuous
    apply hv.isLocalHomeomorph.isOpenEmbedding_of_comp _ (D.continuous_projection.comp S.continuous)
    rw [show (Units.val : Rˣ → R) ∘ (projection τ ∘ S.lift) = Subtype.val from funext S.projects]
    exact S.clopen.2.isOpenEmbedding_subtypeVal
  have hym : y ∈ range S.lift := ⟨x, inv_mul_cancel_right y (L.lift x)⟩
  refine ⟨S.test f, ?_⟩
  filter_upwards [hS.isOpen_range.mem_nhds hym] with z hz
  obtain ⟨a, rfl⟩ := hz
  intro u
  rw [S.projects, ← S.conjugate]
  exact S.test_apply f ⟨_, S.stable _ _ a.property⟩

end Langlands.KazhdanPatterson.KPInvariantSection
