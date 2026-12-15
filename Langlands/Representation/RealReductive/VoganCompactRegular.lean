import Langlands.Representation.RealReductive.VoganCompactTransferFrame
import Langlands.Representation.RealReductive.CartanAdaptedPositiveSystem

/-! # A regular perturbation of a compact grading -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open Filter _root_.Topology
open scoped TensorProduct
open private RealReductiveGroup.complexDagger_involutive from
  Langlands.Representation.RealReductive.CartanRootMultiplicity

universe u v

/-- Only finitely many simultaneous adjoint weights occur, even on restriction
of the adjoint action to an arbitrary subspace. -/
theorem finite_cartanWeightSpace {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] (H : Submodule ℂ L) :
    Set.Finite {α : Module.Dual ℂ H | cartanWeightSpace H α ≠ ⊥} := by
  classical
  let b := Module.finBasis ℂ H
  let D (j : Fin (Module.finrank ℂ H)) := LieAlgebra.ad ℂ L (b j : L)
  let S j := spectrum ℂ (D j)
  have hf (j : Fin (Module.finrank ℂ H)) : Finite (S j) := (Module.End.finite_spectrum (D j)).to_subtype
  let I := {α : Module.Dual ℂ H | cartanWeightSpace H α ≠ ⊥}
  have hm (α : I) (j) : α.val (b j) ∈ S j := by
    obtain ⟨Y, hY, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot α.property
    apply Module.End.hasEigenvalue_iff_mem_spectrum.mp
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := Y)
      ⟨Module.End.mem_eigenspace_iff.mpr (hY (b j)), hn⟩
  let f (α : I) (j) : S j := ⟨α.val (b j), hm α j⟩
  exact Set.finite_coe_iff.mp (Finite.of_injective f fun α β h =>
    Subtype.ext (b.ext fun j => congrArg Subtype.val (congrFun h j)))

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace VoganThetaParabolic

variable (U : LieSubalgebra ℂ R.kAlgebra)

/-- Inclusion of the compact Cartan into the full complex Lie algebra. -/
def compactCartanEmbedding : U →ₗ[ℂ] R.complexLieAlgebra :=
  R.kAlgebra.toSubmodule.subtype.comp U.toSubmodule.subtype

/-- Elements fixed by the conjugate-linear adjoint. -/
def selfAdjointCartanPart : Submodule ℝ U :=
  (LinearMap.ker (R.complexDagger - LinearMap.id)).comap
    ((compactCartanEmbedding U).restrictScalars ℝ)

theorem mem_selfAdjointCartanPart (X : U) : X ∈ selfAdjointCartanPart U ↔
    R.complexDagger (compactCartanEmbedding U X) = compactCartanEmbedding U X := by
  rw [selfAdjointCartanPart, Submodule.mem_comap, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]
  rfl

theorem grading_selfAdjoint (Q : VoganThetaParabolic R) :
    R.complexDagger Q.gradingElement = Q.gradingElement := by
  have hz : R.daggerLie (Q.compactGrading.choose : R.lieAlgebra) =
      -(Q.compactGrading.choose : R.lieAlgebra) :=
    Subtype.ext (R.mem_realKAlgebra.mp Q.compactGrading.choose.property)
  rw [gradingElement, R.complexDagger_tmul, hz, Complex.conj_I, TensorProduct.neg_tmul,
    TensorProduct.tmul_neg, neg_neg]

theorem compact_weight_real (α : Module.Dual ℂ U)
    (ha : cartanWeightSpace U.toSubmodule α ≠ ⊥) {H : U} (hH : H ∈ selfAdjointCartanPart U) :
    (α H).im = 0 := by
  obtain ⟨Y, hy, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha
  have hn' : (Y : R.complexLieAlgebra) ≠ 0 := fun h => hn (Subtype.ext h)
  have he : ⁅compactCartanEmbedding U H, (Y : R.complexLieAlgebra)⁆ = α H • (Y : R.complexLieAlgebra) :=
    congrArg Subtype.val (hy H)
  have h := R.complexTraceForm_lie_cyclic (Y : R.complexLieAlgebra) (R.complexDagger Y)
    (compactCartanEmbedding U H)
  rw [← (mem_selfAdjointCartanPart U H).mp hH] at h
  rw [← R.complexDagger_lie, he, R.complexDagger_smul, map_smul, smul_eq_mul,
    (mem_selfAdjointCartanPart U H).mp hH, R.complexTraceForm_comm,
    ← R.complexTraceForm_lie_cyclic, he, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  have him := congrArg Complex.im (mul_right_cancel₀ (R.complexTraceForm_complexDagger_ne_zero hn') h)
  rw [Complex.conj_im] at him
  linarith

variable (hd : ∀ X : U, ∃ Y : U,
  compactCartanEmbedding U Y = R.complexDagger (compactCartanEmbedding U X))

include hd in
theorem exists_nonzero_selfAdjoint (α : Module.Dual ℂ U) (ha : α ≠ 0) :
    ∃ H ∈ selfAdjointCartanPart U, α H ≠ 0 := by
  by_contra! h
  apply ha
  apply LinearMap.ext
  intro X
  obtain ⟨Y, hY⟩ := hd X
  have hp := h (X + Y) (by
    rw [mem_selfAdjointCartanPart, map_add, hY, map_add, RealReductiveGroup.complexDagger_involutive, add_comm])
  have hm := h (Complex.I • (X - Y)) (by
    rw [mem_selfAdjointCartanPart, map_smul, R.complexDagger_smul, Complex.conj_I,
      map_sub, hY, map_sub, RealReductiveGroup.complexDagger_involutive, neg_smul, ← smul_neg, neg_sub])
  rw [map_smul, smul_eq_mul, mul_eq_zero, map_sub] at hm
  rw [map_add, sub_eq_zero.mp (hm.resolve_left Complex.I_ne_zero)] at hp
  rw [sub_eq_zero.mp (hm.resolve_left Complex.I_ne_zero), LinearMap.zero_apply]
  exact (add_self_eq_zero.mp hp)

include hd in
theorem exists_regular_direction :
    ∃ X ∈ selfAdjointCartanPart U, ∀ α : Module.Dual ℂ U, α ≠ 0 →
      cartanWeightSpace U.toSubmodule α ≠ ⊥ → (α X).re ≠ 0 := by
  let I := {α : Module.Dual ℂ U | α ≠ 0 ∧ cartanWeightSpace U.toSubmodule α ≠ ⊥}
  have : Finite I := ((finite_cartanWeightSpace U.toSubmodule).subset
    (fun _ h => h.2) : I.Finite).to_subtype
  let f (α : I) := Complex.reLm.comp (α.val.restrictScalars ℝ)
  have hn (α : I) : ∃ X ∈ selfAdjointCartanPart U, f α X ≠ 0 := by
    obtain ⟨X, hx, h⟩ := exists_nonzero_selfAdjoint U hd α.val α.property.1
    exact ⟨X, hx, fun h' => h (Complex.ext h' (compact_weight_real U _ α.property.2 hx))⟩
  obtain ⟨X, hx, hr⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    (selfAdjointCartanPart U) f hn
  exact ⟨X, hx, fun α ha hb => hr ⟨α, ha, hb⟩⟩

private theorem eventually_perturb (a b : ℝ) (hb : b ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), a + t * b ≠ 0 ∧ (0 < a → 0 < a + t * b) := by
  rcases lt_trichotomy 0 a with h | h | h
  · have hp : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < a + t * b :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually
        (lt_mem_nhds (by simpa using h : 0 < a + (0 : ℝ) * b))
    exact (hp.filter_mono nhdsWithin_le_nhds).mono fun _ ht => ⟨ht.ne', fun _ => ht⟩
  · subst a
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [zero_add]
    exact ⟨mul_ne_zero (ne_of_gt ht) hb, fun h => (lt_irrefl _ h).elim⟩
  · have hn : ∀ᶠ t in 𝓝 (0 : ℝ), a + t * b < 0 :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually
        (gt_mem_nhds (by simpa using h : a + (0 : ℝ) * b < 0))
    exact (hn.filter_mono nhdsWithin_le_nhds).mono fun _ ht => ⟨ht.ne, fun h' => (h.asymm h').elim⟩

include hd in
/-- A common compact Cartan stable under dagger admits regular elements with
the prescribed positive nilradical, provided it contains the grading element. -/
theorem exists_regular_of_grading (Q : VoganThetaParabolic R)
    (Z : U) (hZ : compactCartanEmbedding U Z = Q.gradingElement) :
    ∃ H : U, (∀ α : Module.Dual ℂ U, α ≠ 0 → cartanWeightSpace U.toSubmodule α ≠ ⊥ →
      (α H).im = 0 ∧ (α H).re ≠ 0) ∧
      ∀ α : Module.Dual ℂ U, α ≠ 0 → ∀ Y ∈ cartanWeightSpace U.toSubmodule α,
        Y ≠ 0 → (Y : R.complexLieAlgebra) ∈ Q.ambientNilradical → 0 < (α H).re := by
  obtain ⟨X, hx, hr⟩ := exists_regular_direction U hd
  have hz : Z ∈ selfAdjointCartanPart U := by
    rw [mem_selfAdjointCartanPart, hZ, Q.grading_selfAdjoint]
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ α : Module.Dual ℂ U,
      cartanWeightSpace U.toSubmodule α ≠ ⊥ → α ≠ 0 →
      (α (Z + t • X)).re ≠ 0 ∧ (0 < (α Z).re → 0 < (α (Z + t • X)).re) := by
    apply (finite_cartanWeightSpace U.toSubmodule).eventually_all.mpr
    intro α ha
    by_cases h : α = 0
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    filter_upwards [eventually_perturb (α Z).re (α X).re (hr α h ha)] with t ht _
    have he : α (t • X) = (t : ℂ) • α X := by
      exact (α.restrictScalars ℝ).map_smul t X |>.trans (Complex.coe_smul t (α X)).symm
    simpa only [map_add, he, smul_eq_mul, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using ht
  obtain ⟨t, ht⟩ := hp.exists
  refine ⟨Z + t • X, fun α ha hb => ⟨compact_weight_real U α hb
    ((selfAdjointCartanPart U).add_mem hz ((selfAdjointCartanPart U).smul_mem t hx)),
    (ht α hb ha).1⟩, ?_⟩
  intro α ha Y hy hn hu
  have hb : cartanWeightSpace U.toSubmodule α ≠ ⊥ := by
    intro h
    rw [h, Submodule.mem_bot] at hy
    exact hn hy
  exact (ht α hb ha).2 (positive_on_nilradical_of_grading Z hZ α Y hy hn hu)

end VoganThetaParabolic
end Langlands.RealReductive
