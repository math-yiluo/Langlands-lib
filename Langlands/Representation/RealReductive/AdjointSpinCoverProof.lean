import Langlands.Representation.RealReductive.AdjointSpinSubgroup
import Langlands.Representation.RealReductive.AdjointCliffordDaggerProof
import Langlands.Representation.RealReductive.AdjointSpinCoverReductionProof

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.QuadraticForm

universe u v

/-- The connected component of the adjoint spin pullback gives a linear cover. -/
theorem adjointSpinCover
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : AdjointSpinCoverStatement R := by
  let Q := R.lieAlgebraTraceForm.toQuadraticMap
  let C := CliffordAlgebra Q
  let := moduleTopology ℝ C
  intro hG
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  have : FiniteDimensional ℝ C := Module.Finite.of_basis
    (cliffordOrthogonalBasis Q (Module.finBasis ℝ R.lieAlgebra))
  have := IsModuleTopology.isTopologicalRing ℝ C
  obtain ⟨d, hpos, hd⟩ := adjointCliffordDagger R
  let P := R.adjointSpinSubgroup
  let S := R.adjointSpinReductive d hpos hd
  let p := (MonoidHom.fst G Cˣ).comp P.subtype
  let j := (Units.coeHom C).comp ((MonoidHom.snd G Cˣ).comp P.subtype)
  refine adjointSpinCoverReduction R (A × C) P S p j (continuous_fst.comp continuous_subtype_val)
    ?_ ?_ ?_ (R.adjointSpin_maximalCompact d hd hpos)
    (Units.continuous_val.comp (continuous_snd.comp continuous_subtype_val))
    (fun h => (R.mem_adjointSpinSubgroup _ _).mp h.property) hG
  · intro g
    obtain ⟨c, hc⟩ := R.exists_adjointSpinSubgroup g
    exact ⟨⟨(g, c), hc⟩, rfl⟩
  · apply Set.Finite.of_finite_image _ (Subtype.val_injective.injOn (s := (p.ker : Set P)))
    apply (Set.finite_singleton (1, (-1 : Cˣ)) |>.insert ((1 : G), 1)).subset
    rintro _ ⟨⟨⟨g, c⟩, hc⟩, hg, rfl⟩
    change g = 1 at hg
    subst g
    rcases R.eq_sign_of_mem_adjointSpinSubgroup c hc with rfl | rfl <;> simp
  · rintro ⟨⟨g, c⟩, hc⟩ hg
    change g = 1 at hg
    subst g
    rw [Subgroup.mem_center_iff]
    rintro ⟨⟨a, b⟩, _⟩
    apply Subtype.ext
    change (a, b) * ((1 : G), c) = (1, c) * (a, b)
    rcases R.eq_sign_of_mem_adjointSpinSubgroup c hc with rfl | rfl <;>
      apply Prod.ext <;> simp

end Langlands.RealReductive
