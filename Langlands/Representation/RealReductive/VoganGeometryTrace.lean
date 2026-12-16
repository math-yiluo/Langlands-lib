import Langlands.Representation.RealReductive.VoganNilradicalBasis
import Langlands.Representation.RealReductive.VoganNilDifferential

/-! # The determinant differential for a parabolic with specified root geometry -/

noncomputable section
namespace Langlands.RealReductive.VoganThetaParabolic.HasRootGeometry
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {C : VoganCartan R} {Q : VoganThetaParabolic R}
  {μ : Module.Dual ℂ C.complexLie} (h : Q.HasRootGeometry C μ)

/-- The finite set of roots selected by the compact projection of the weight. -/
def nilRoots : Finset (Module.Dual ℂ C.complexLie) :=
  (show Set.Finite {α | C.IsParabolicRoot μ α} from h.1.subset fun _ ha => ha.1).toFinset

theorem mem_nilRoots {α : Module.Dual ℂ C.complexLie} : α ∈ h.nilRoots ↔ C.IsParabolicRoot μ α :=
  Set.Finite.mem_toFinset _

/-- A root basis of the given nilradical, indexed by the selected roots. -/
theorem exists_nilBasis : ∃ b : Module.Basis h.nilRoots ℂ Q.ambientNilradical,
    ∀ α : h.nilRoots, (b α : R.complexLieAlgebra) ∈ C.rootSpace α := by
  classical
  have hr (α : h.nilRoots) := (h.mem_nilRoots.mp α.property).1
  choose v hv hn using fun α : h.nilRoots => Submodule.exists_mem_ne_zero_of_ne_bot (hr α).2
  have hind : iSupIndep (fun α : h.nilRoots => C.rootSpace α) := by
    simp_rw [C.rootSpace_eq]
    exact (R.iSupIndep_cartanRootSpace C.thetaStable.1).comp
      (C.restrictWeight_bijective.1.comp Subtype.val_injective)
  have hlin : LinearIndependent ℂ v := hind.linearIndependent _ hv hn
  have he : Submodule.span ℂ (Set.range v) = Q.ambientNilradical := by
    rw [h.2.2.2]
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨α,rfl⟩
      exact (le_iSup_of_le α.val (le_iSup_of_le (h.mem_nilRoots.mp α.prop) le_rfl) :
        C.rootSpace α ≤ ⨆ β, ⨆ (_ : C.IsParabolicRoot μ β), C.rootSpace β) (hv α)
    refine iSup_le fun α => iSup_le fun hα x hx => ?_
    let i : h.nilRoots := ⟨α,h.mem_nilRoots.mpr hα⟩
    let y : C.rootSpace α := ⟨v i,hv i⟩
    have hy : y ≠ 0 := fun he => hn i (congrArg Subtype.val he)
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' y hy).mp hα.1.finrank_eq_one ⟨x,hx⟩
    have heq : c • v i = x := congrArg Subtype.val hc
    rw [← heq]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_range_self i))
  refine ⟨(Module.Basis.span hlin).map (LinearEquiv.ofEq _ _ he), fun α => ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.span_apply]
  exact hv α

theorem rho_apply (X : C.complexLie) : C.rhoParabolic μ X =
    (2 : ℂ)⁻¹ * ∑ α : h.nilRoots, α.val X := by
  classical
  have hs : Function.support (fun α => if C.IsParabolicRoot μ α then α else 0) ⊆ ↑h.nilRoots := by
    intro α hα
    exact h.mem_nilRoots.mpr (by by_contra hn; exact hα (ite_eq_right hn))
  unfold VoganCartan.rhoParabolic
  rw [LinearMap.smul_apply,smul_eq_mul,finsum_eq_sum_of_support_subset _ hs,
    ← Finset.sum_attach,LinearMap.sum_apply]
  congr 1
  exact Finset.sum_congr rfl fun α _ => by rw [ite_eq_left (h.mem_nilRoots.mp α.prop)]

include h in
/-- The trace in a Levi direction is twice the selected half-sum. -/
theorem trace_levi (Y : Q.levi.group.complexLieAlgebra) (X : C.complexLie)
    (hy : Q.levi.complexInclusion Y = (X : R.complexLieAlgebra)) :
    Q.nilModule.detDifferential (Q.leviToLie Y) = 2 * C.rhoParabolic μ X := by
  classical
  obtain ⟨b,hb⟩ := h.exists_nilBasis
  rw [Q.nilDifferential_levi,h.rho_apply, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),
    one_mul,LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine Finset.sum_congr rfl fun α _ => ?_
  have he : Q.nilradicalAd Y (b α) = α.val X • b α := by
    apply Subtype.ext
    change ⁅Q.levi.complexInclusion Y, (b α : R.complexLieAlgebra)⁆ =
      α.val X • (b α : R.complexLieAlgebra)
    rw [hy]
    exact hb α X
  simp [Matrix.diag_apply, LinearMap.toMatrix_apply, he]

include h in
/-- The differential of the determinant factors through the Levi projection. -/
theorem trace_projection (Y : Q.lie) (X : C.complexLie)
    (hy : Q.levi.complexInclusion (Q.projection Y) = (X : R.complexLieAlgebra)) :
    Q.nilModule.detDifferential Y = 2 * C.rhoParabolic μ X := by
  have hh : Y - Q.leviToLie (Q.projection Y) ∈ Q.nilradical := by
    change Q.projection (Y - Q.leviToLie (Q.projection Y)) = 0
    rw [map_sub, show Q.projection (Q.leviToLie (Q.projection Y)) = Q.projection Y from
      Q.projectionOnLevi _, sub_self]
  have hz : Q.nilModule.detDifferential (Y - Q.leviToLie (Q.projection Y)) = 0 :=
    Q.nilDifferential_nil ⟨_,hh⟩
  rw [map_sub, sub_eq_zero] at hz
  exact hz.trans (h.trace_levi _ _ hy)

end Langlands.RealReductive.VoganThetaParabolic.HasRootGeometry
