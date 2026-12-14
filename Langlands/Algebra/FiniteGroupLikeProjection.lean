import Langlands.Algebra.FiniteFrobeniusProjection
import Langlands.Algebra.GroupLikeReconstruction
import Langlands.GroupScheme.Cartier.FiniteDualMorphism
import Langlands.GroupScheme.StabilizerImageDichotomy
import Langlands.RingTheory.Coalgebra.ConvolutionDualGroupLike

/-! # Projection to the group-like span in a finite bialgebra -/

noncomputable section

namespace Langlands.FiniteFrobenius

open GroupScheme.Cartier.FiniteDual WithConv

universe u

variable (p : ℕ) [Fact p.Prime] (k A : Type u) [Field k] [CharP k p] [PerfectRing k p]
  [CommRing A] [Bialgebra k A] [Coalgebra.IsCocomm k A] [Module.Finite k A]

local notation "D" => Dual k A

private local instance dualCharP : CharP (Dual k A) p := by
  have : Nontrivial D := (Bialgebra.counitAlgHom k D).toRingHom.domain_nontrivial
  exact charP_of_injective_algebraMap (algebraMap k D).injective p

/-- The transpose of the stable Frobenius projection on the convolution dual. -/
def groupLikeProjection : A →ₐc[k] A :=
  let e := bidualEquiv k A
  e.symm.toBialgHom.comp ((dualBialgHom (bialgebraProjection p k D)).comp e.toBialgHom)

local notation "P" => groupLikeProjection p k A

theorem groupLikeProjection_pair (x : A) (ξ : D) : ξ (P x) = projection p k D ξ x := by
  rw [← bidualEquiv_apply]
  change bidualEquiv k A ((bidualEquiv k A).symm _) ξ = _
  rw [BialgEquiv.apply_symm_apply]
  rfl

private def evaluate (u : GroupLike k A) : D →ₐ[k] k :=
  AlgHom.ofLinearMap ((Module.Dual.eval k A u.val).comp (WithConv.linearEquiv k _).toLinearMap)
    (show (1 : D) u.val = 1 by simp)
    (fun ξ η => show (ξ * η) u.val = ξ u.val * η u.val by
      rw [LinearMap.convMul_apply, u.isGroupLikeElem_val.comul_eq_tmul_self]
      simp)

theorem groupLikeProjection_apply (u : GroupLike k A) : P u.val = u.val := by
  apply (Module.evalEquiv k A).injective
  apply LinearMap.ext
  intro ξ
  change toConv ξ (P u.val) = toConv ξ u.val
  rw [groupLikeProjection_pair]
  exact projection_comp_reduced p k D (evaluate k A u) (toConv ξ)

variable [IsAlgClosed k]

omit [CharP k p] [PerfectRing k p] [Fact p.Prime] in
theorem nilpotent_of_groupLike (ξ : D) (h : ∀ u : GroupLike k A, ξ u.val = 0) :
    IsNilpotent ξ := by
  apply GroupScheme.StabilizerImageDichotomy.isNilpotent_of_forall_algHom (k := k)
  intro f
  obtain ⟨x,hx,he⟩ := CoalgebraDescent.exists_isGroupLikeElem_of_algHom f
  exact (he ξ.ofConv).trans (h ⟨x,hx⟩)

theorem groupLikeProjection_mem (x : A) :
    P x ∈ Submodule.span k (Set.range (GroupLike.val (R := k) (A := A))) := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro ξ hξ
  change toConv ξ (P x) = 0
  have hnil : IsNilpotent (toConv ξ) := nilpotent_of_groupLike k A _ fun u =>
    (Submodule.mem_dualAnnihilator _).mp hξ _ (Submodule.subset_span ⟨u,rfl⟩)
  rw [groupLikeProjection_pair, projection_eq_zero p k D hnil]
  rfl

theorem groupLikeProjection_ext {B : Type*} [CommRing B] [Algebra k B]
    (f g : A →ₐ[k] B) (h : ∀ u : GroupLike k A, f u.val = g u.val) (x : A) :
    f (P x) = g (P x) := by
  refine LinearMap.eqOn_span (f := f.toLinearMap) (g := g.toLinearMap) ?_ (groupLikeProjection_mem p k A x)
  rintro _ ⟨u,rfl⟩
  exact h u

local notation "G" => _root_.MonoidAlgebra k (GroupLike k A)
local notation "L" => (_root_.MonoidAlgebra.liftGroupLikeBialgHom : G →ₐc[k] A)

private theorem mem_lift_range (x : A) : P x ∈ (L).toAlgHom.range := by
  have h := groupLikeProjection_mem p k A x
  rw [← Finsupp.range_linearCombination] at h
  obtain ⟨c,hc⟩ := h
  refine ⟨_root_.MonoidAlgebra.ofCoeff c, ?_⟩
  change L (_root_.MonoidAlgebra.ofCoeff c) = _
  rw [MonoidAlgebra.liftGroupLikeBialgHom_eq_linearCombination]
  exact hc

include p in
/-- Every character extends to an algebra map through the group-like projection. -/
theorem exists_extension {B : Type*} [CommRing B] [Algebra k B]
    (χ : GroupLike k A →* B) : ∃ f : A →ₐ[k] B, ∀ u : GroupLike k A, f u.val = χ u := by
  let e := AlgEquiv.ofInjective (L).toAlgHom MonoidAlgebra.liftGroupLikeBialgHom_injective
  let a := (P).toAlgHom.codRestrict (L).toAlgHom.range (mem_lift_range p k A)
  let t := _root_.MonoidAlgebra.lift k B _ χ
  refine ⟨t.comp (e.symm.toAlgHom.comp a), fun u => ?_⟩
  have he : a u.val = e (_root_.MonoidAlgebra.single u 1) := by
    apply Subtype.ext
    change P u.val = L (_root_.MonoidAlgebra.single u 1)
    rw [groupLikeProjection_apply]
    simp [_root_.MonoidAlgebra.liftGroupLikeBialgHom]
  change t (e.symm (a u.val)) = _
  rw [he, AlgEquiv.symm_apply_apply]
  simp [t]

end Langlands.FiniteFrobenius
