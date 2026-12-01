import Langlands.AlgebraicGeometry.AffineCechDeRhamClosedBasisSpan
import Langlands.AbelianScheme.ArtinianHodgeInjectivity

/-! # Base-ring coordinates of compatible closed forms -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 420000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham.ClosedFormBasis

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
  {U : Scheme.AffineOpenCover.{u} X} {κ : Type u} [Fintype κ] (e : ClosedFormBasis f U κ)

private def scalarCombination : (κ → R) →ₗ[R] closedForms f U :=
  (Pi.basisFun R κ).constr R e.forms

private lemma scalarCombination_injective [IsIso f.appTop] : Function.Injective e.scalarCombination := by
  classical
  apply LinearMap.ker_eq_bot.mp
  refine le_antisymm (fun r hr => ?_) bot_le
  have h : e.scalarCombination r = 0 := hr
  have hσ (σ : Fin 1 → U.I₀) : ∀ k, algebraMap R (tupleSections f U σ) (r k) = 0 := by
    let A := tupleSections f U σ
    let b := e.basis σ
    let ev : closedForms f U →ₗ[R] Ω[A⁄R] :=
      (LinearMap.proj σ).comp (closedForms f U).subtype
    have h' : b.equivFun.symm (fun k => algebraMap R A (r k)) = 0 := by
      have hsum : b.equivFun.symm (fun k => algebraMap R A (r k)) = ev (e.scalarCombination r) := by
        rw [Module.Basis.equivFun_symm_apply, scalarCombination, Module.Basis.constr_apply_fintype, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, ← IsScalarTower.algebraMap_smul A]
        exact congrArg (algebraMap R A (r i) • ·) (e.basis_chart σ i)
      rw [hsum, h, map_zero]
    have hv : (fun k => algebraMap R A (r k)) = 0 :=
      b.equivFun.symm.injective (h'.trans (map_zero b.equivFun.symm).symm)
    exact congrFun hv
  change r = 0
  funext k
  obtain ⟨t, _, ht⟩ := existsUnique_scalar_of_cechD_zero U f 0 (map_zero (cechD U (functions f) 0))
  exact (ht (r k) (fun σ => (hσ σ k).symm)).trans
    ((ht 0 (fun σ => (map_zero (algebraMap R (tupleSections f U σ))).symm)).symm)

private lemma scalarCombination_surjective [IsIso f.appTop] : Function.Surjective e.scalarCombination := by
  classical
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← e.span_closedForms (ConcreteCategory.bijective_of_isIso f.appTop).2]
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  exact ⟨Pi.basisFun R κ k, (Pi.basisFun R κ).constr_basis R e.forms k⟩

/-- A chartwise closed frame is a basis over the base ring when global functions
are identified with that ring. -/
def baseRingBasis [IsIso f.appTop] : Module.Basis κ R (closedForms f U) :=
  (Pi.basisFun R κ).map (LinearEquiv.ofBijective e.scalarCombination
    ⟨e.scalarCombination_injective, e.scalarCombination_surjective⟩)

@[simp]
lemma baseRingBasis_apply [IsIso f.appTop] (k : κ) : e.baseRingBasis k = e.forms k :=
  (Pi.basisFun R κ).constr_basis R e.forms k

end Langlands.AlgebraicGeometry.AffineCechDeRham.ClosedFormBasis
