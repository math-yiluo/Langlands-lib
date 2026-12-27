import Langlands.Stabilization.Ordinary.Spectral.MatrixCover
import Langlands.TraceFormula.Ordinary.LevelCharacter
import Langlands.Analysis.OperatorTraceFiniteCompression
import Langlands.Analysis.OperatorTraceAdjoint

/-! Finite dimensional restrictions of the ordinary level action. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported InnerProductSpace Classical
open Langlands.GroupScheme Langlands.TraceFormula.Ordinary
open Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.Ordinary.Spectral

open CentralDatum.Level
attribute [local instance] Measures.haar Measures.haarZ Measures.rightZ secondCountableDomain

section General

variable {X T : Type*} [AddCommGroup T] [Module ℂ T]
    {E : X → Type*} [∀ π, NormedAddCommGroup (E π)] [∀ π, InnerProductSpace ℂ (E π)]
    [∀ π, CompleteSpace (E π)] (ρ : ∀ π, T →ₗ[ℂ] (E π →L[ℂ] E π))

/-- Simultaneous finite dimensional ranges for a space of tests whose
actions are closed under products and adjoints, without adjoining a unit. -/
structure MatrixCompression where
  tests : Submodule ℂ T
  space : ∀ π : X, Submodule ℂ (E π)
  finite : ∀ π : X, FiniteDimensional ℂ (space π)
  range : ∀ (π : X) (f : tests) (x : (E π)), ρ π f.val x ∈ space π
  product : ∀ f g : tests, ∃ k : tests, ∀ π : X,
    ρ π k.val = (ρ π f.val).comp (ρ π g.val)
  adjoint : ∀ f : tests, ∃ g : tests, ∀ π : X,
    ρ π g.val = (ρ π f.val).adjoint

namespace MatrixCompression

attribute [local instance] MatrixCompression.finite
variable {ρ} (C : MatrixCompression ρ)

def restrict (π : X) : C.tests →ₗ[ℂ] Module.End ℂ (C.space π) where
  toFun f :=
    { toFun := fun x => ⟨ρ π f.val x.val, C.range π f x.val⟩
      map_add' := fun x y => Subtype.ext (map_add (ρ π f.val) x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul (ρ π f.val) c x.val) }
  map_add' := by
    intro f g
    apply LinearMap.ext
    intro x
    exact Subtype.ext (DFunLike.congr_fun (map_add (ρ π) f.val g.val) x.val)
  map_smul' := by
    intro c f
    apply LinearMap.ext
    intro x
    exact Subtype.ext (DFunLike.congr_fun (map_smul (ρ π) c f.val) x.val)

def basis (π : X) := stdOrthonormalBasis ℂ (C.space π)

def matrices : MatrixTests X C.tests where
  size π := Module.finrank ℂ (C.space π)
  op π := (LinearMap.toMatrix (C.basis π).toBasis (C.basis π).toBasis).toLinearMap.comp
    (C.restrict π)
  product := by
    intro f g
    obtain ⟨k,hk⟩ := C.product f g
    refine ⟨k, fun π => ?_⟩
    have he : C.restrict π k = C.restrict π f * C.restrict π g :=
      LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun (hk π) x.val)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, LinearMap.toMatrix_mul]

theorem matrix_trace (π : X) (f : C.tests) :
    C.matrices.tr π f = ∑ i, ⟪((C.basis π i).val), ρ π f.val (C.basis π i).val⟫_ℂ := by
  change Matrix.trace (LinearMap.toMatrix (C.basis π).toBasis (C.basis π).toBasis
    (C.restrict π f)) = _
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]
  rfl

theorem operator_trace (π : X) (f : C.tests) :
    IsTraceClass (ρ π f.val) ∧ C.matrices.tr π f = operatorTrace (ρ π f.val) := by
  have : CompleteSpace (C.space π) := FiniteDimensional.complete ℂ _
  let q := (ρ π f.val).codRestrict (C.space π) (C.range π f)
  obtain ⟨ht,he⟩ := operatorTrace_finite_compression (C.space π).subtypeL q
  rw [operatorTrace_eq_sum_diagonal (C.basis π)] at he
  exact ⟨ht, (C.matrix_trace π f).trans he.symm⟩

theorem adjoints : C.matrices.SelfAdjointTraces := by
  intro f
  obtain ⟨g,hg⟩ := C.adjoint f
  refine ⟨g, fun π => ?_⟩
  rw [(C.operator_trace π g).2, (C.operator_trace π f).2, hg,
    operatorTrace_adjoint _ (C.operator_trace π f).1]

theorem full (π : X) (h : Function.Surjective (C.restrict π)) :
    Function.Surjective (C.matrices.op π) :=
  (LinearMap.toMatrix (C.basis π).toBasis (C.basis π).toBasis).surjective.comp h

theorem kernel (π : X) :
    LinearMap.ker (C.matrices.op π) = LinearMap.ker (C.restrict π) := by
  ext f
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  exact (LinearMap.toMatrix (C.basis π).toBasis (C.basis π).toBasis).map_eq_zero_iff

theorem visible_of_full (π : X) (hn : 0 < Module.finrank ℂ (C.space π))
    (hf : Function.Surjective (C.restrict π)) : π ∈ C.matrices.visible := by
  obtain ⟨f,hf⟩ := C.full π hf 1
  refine ⟨f, ?_⟩
  change Matrix.trace (C.matrices.op π f) ≠ 0
  rw [hf, Matrix.trace_one, Fintype.card_fin]
  exact Nat.cast_ne_zero.mpr hn.ne'

theorem bound_of_unit (f : C.tests) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ π (x : E π), ‖x‖ = 1 → ‖ρ π f.val x‖ ≤ r) {N : ℕ}
    (π : X) (hπ : C.matrices.size π ≤ N) : ‖C.matrices.tr π f‖ ≤ (N : ℝ) * r := by
  rw [C.matrix_trace]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => r) ?_).trans ?_)
  · intro i _
    have hx : ‖(C.basis π i).val‖ = 1 := (C.basis π).norm_eq_one i
    refine (norm_inner_le_norm _ _).trans ?_
    · rw [hx, one_mul]
      exact h π _ hx
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hπ)
      hr

end MatrixCompression

end General

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {A : CentralDatum F G}
    {L : A.Level} (m : L.Measures)

/-- Restriction data for the integrated level action. -/
abbrev LevelCompression := MatrixCompression (E := fun π : L.Unitary.{0} => ↥π.val.model.P.space)
  (CentralDatum.Level.action m)

namespace MatrixCompression

variable {m} (C : LevelCompression m)

theorem ordinary (π : L.Unitary.{0}) (ht : Traceable m π) (f : C.tests) :
    C.matrices.tr π f = ordinaryTrace m π ht f.val :=
  (C.operator_trace π f).2.trans (ordinaryTrace_apply m π ht f.val).symm

private theorem norm_action (π : L.Unitary.{0}) (f : L.space) (g : C_c(L.Domain, ℂ))
    (hg : CentralLift.project m.dz L.character g = f.val)
    (x : π.val.model.P.space) (hx : ‖x‖ = 1) :
    ‖CentralDatum.Level.action m π f x‖ ≤ ∫ y, ‖g y‖ ∂m.dg := by
  rw [action_eq m π f hg, UnitaryModel.integrated_apply]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hu : ‖π.val.model.act y x‖ = ‖x‖ := π.val.model.isometry y x.val
  change ‖g y • π.val.model.act y x‖ = ‖g y‖
  rw [norm_smul, hu, hx, mul_one]

theorem bound {N : ℕ} (f : C.tests) :
    ∃ R : ℝ, ∀ π : L.Unitary.{0}, C.matrices.size π ≤ N → ‖C.matrices.tr π f‖ ≤ R := by
  have := m.lc
  obtain ⟨g,hg⟩ := CentralLift.exists_project L.closed_centre m.dz L.character f.val.property.1
  let r := ∫ y, ‖g y‖ ∂m.dg
  refine ⟨(N : ℝ) * r, fun π hπ => ?_⟩
  exact C.bound_of_unit f (integral_nonneg fun _ => norm_nonneg _)
    (fun π x => norm_action π f.val g hg x) π hπ

/-- The finite dimensional and analytic hypotheses used on one part of the carrier. -/
theorem localData [MeasurableSpace L.Unitary.{0}] {Y : Type*} [TopologicalSpace Y]
    {ν : Measure L.Unitary.{0}} {s : Set L.Unitary.{0}} {p : Y → L.Unitary.{0}}
    (ht : ∀ π, Traceable m π)
    (hfull : ∀ π ∈ s, 0 < Module.finrank ℂ (C.space π) → Function.Surjective (C.restrict π))
    (hinj : Set.InjOn (fun π => LinearMap.ker (C.restrict π))
      {π ∈ s | 0 < Module.finrank ℂ (C.space π)})
    (hb : ∀ f : C.tests, Measurable (fun π => ordinaryTrace m π (ht π) f.val))
    (hc : ∀ f : C.tests, Continuous (fun y => ordinaryTrace m (p y) (ht (p y)) f.val))
    (hn : ∃ N : ℕ, ∀ᵐ π ∂ν, Module.finrank ℂ (C.space π) ≤ N) :
    C.matrices.LocalData ν s p := by
  refine ⟨fun π h => C.full π (hfull π h.1 (C.matrices.positive_of_visible h.2)),
    ?_, C.adjoints, ?_, ?_, ?_, hn⟩
  · intro π hπ σ hσ he
    apply hinj ⟨hπ.1,C.matrices.positive_of_visible hπ.2⟩ ⟨hσ.1,C.matrices.positive_of_visible hσ.2⟩
    exact (C.kernel π).symm.trans (he.trans (C.kernel σ))
  · intro f
    simp_rw [fun π => C.ordinary π (ht π) f]
    exact hb f
  · intro f
    obtain ⟨N,hN⟩ := hn
    obtain ⟨R,hR⟩ := C.bound (N := N) f
    exact ⟨R,hN.mono hR⟩
  · intro f
    simp_rw [fun π => C.ordinary π (ht π) f]
    exact hc f

end MatrixCompression
end Langlands.Stabilization.Ordinary.Spectral
