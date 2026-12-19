import Langlands.Endoscopy.Weighted.KostantBigCell
import Langlands.Ngo.ToralCentralizerProof
import Langlands.Ngo.KostantSectionProof
import Langlands.GroupScheme.Dynamic.OppositeIntersection
import Langlands.GroupScheme.Rational.ClassFunctionsTorusDensity

/-! # Uniqueness of the normalized lift and identification on the Kostant slice -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Ngo
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

section

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}

/-- Regularity in root coordinates gives a unit value of the discriminant. -/
theorem RegularCartan.discriminant_unit (z : RegularCartan p) :
    IsUnit (z.x (rootDiscriminant k p.rootDatum).val) := by
  classical
  let := Fintype.ofFinite p.rootIndex
  rw [rootDiscriminant_val, map_prod, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => z.regular i

/-- Two normalized transporters to any common target coincide. -/
theorem IsNormalizedKostantLift.unique (hc : GoodCharacteristic k p.base)
    {z : RegularCartan p} {Y : Additive (lieKernel G k)} {g g' : Lie.AffinePoints G k}
    (h : IsNormalizedKostantLift p z.vector Y g)
    (h' : IsNormalizedKostantLift p z.vector Y g') : g = g' := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hfix : adjoint G k (g⁻¹ * g') z.vector = z.vector := by
    rw [map_mul, Module.End.mul_apply, h'.1, ← h.1, ← Module.End.mul_apply,
      ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have ht : g⁻¹ * g' ∈ (Dynamic.centralizer p.positiveGm).carrier _ := by
    rw [p.centralizer_positiveGm, SubgroupFunctor.mem_range]
    exact toralCentralizer k G p hc k z.ξ z.x z.tangent z.discriminant_unit _ hfix
  have ht' : g⁻¹ * g' ∈ (Dynamic.parabolic (Dynamic.oppositeCocharacter p.positiveGm)).carrier _ := by
    apply Dynamic.centralizer_le_parabolic
    rwa [Dynamic.centralizer_oppositeCocharacter]
  obtain ⟨u, hu, v, hv, rfl⟩ := h.2
  obtain ⟨u', hu', v', hv', rfl⟩ := h'.2
  have huu : u⁻¹ * u' = 1 := by
    apply Dynamic.eq_one_of_mem_opposite_unipotent_of_mem_parabolic
      (Dynamic.oppositeCocharacter p.positiveGm)
    · rw [Dynamic.oppositeCocharacter_oppositeCocharacter]
      exact (kostantUPlus p).mul_mem ((kostantUPlus p).inv_mem hu) hu'
    · have he : u⁻¹ * u' = v * ((u * v)⁻¹ * (u' * v')) * v'⁻¹ := by group
      rw [he]
      exact mul_mem (mul_mem (Dynamic.unipotent_le_parabolic _ _ hv) ht')
        (inv_mem (Dynamic.unipotent_le_parabolic _ _ hv'))
  have he := inv_mul_eq_one.mp huu
  subst u'
  apply inv_mul_eq_one.mp
  apply Dynamic.eq_one_of_mem_opposite_unipotent_of_mem_parabolic p.positiveGm
  · rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact (kostantUMinus p).mul_mem ((kostantUMinus p).inv_mem hv) hv'
  · exact Dynamic.centralizer_le_parabolic _ _ ht

/-- Once a conjugate lands on the slice, its characteristic determines the point. -/
theorem IsKostantValue.eq_of_adjoint_mem (hc : GoodCharacteristic k p.base)
    {H Y : Additive (lieKernel G k)} (hY : IsKostantValue p H Y)
    {g : Lie.AffinePoints G k} (hg : InKostantSlice p (adjoint G k g H)) :
    adjoint G k g H = Y := by
  obtain ⟨hY, χ, hχ, he⟩ := hY
  obtain ⟨ε, hε, -⟩ := kostantSection k G p hc χ hχ
  apply (Lie.vectorPoints G k).injective
  exact ((hε.2 k _).mp hg).symm.trans (by rw [hχ.adjoint_eq, he, (hε.2 k _).mp hY])

end

/-- The two unipotent conjugations suffice for the full normalized lift assertion. -/
theorem kostantBigCell_of_lifts (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G) (hc : GoodCharacteristic k p.base)
    (z : RegularCartan p)
    (hv : ∃ v ∈ kostantUMinus p, adjoint G k v z.vector = z.vector + principalMinus p)
    (hu : ∃ u ∈ kostantUPlus p, ∃ c ∈ principalCentralizer p,
      adjoint G k u (z.vector + principalMinus p) = principalMinus p + c) :
    let H := z.vector
    (∃ v ∈ kostantUMinus p, adjoint G k v H = H + principalMinus p) ∧
    ∀ Y : Additive (lieKernel G k), IsKostantValue p H Y →
      (∃ u ∈ kostantUPlus p, adjoint G k u (H + principalMinus p) = Y) ∧
      ∃! g, IsNormalizedKostantLift p H Y g := by
  refine ⟨hv, fun Y hY => ?_⟩
  obtain ⟨v, hv, ev⟩ := hv
  obtain ⟨u, hu, c, hc', eu⟩ := hu
  have e : adjoint G k (u * v) z.vector = adjoint G k u (z.vector + principalMinus p) := by
    rw [map_mul, Module.End.mul_apply, ev]
  have h : adjoint G k (u * v) z.vector = Y := by
    apply IsKostantValue.eq_of_adjoint_mem hc hY
    rw [e, eu, InKostantSlice, TorusConjugation.lieKernelMapLinear_ofId_self, add_sub_cancel_left]
    exact Submodule.subset_span ⟨c, hc', TorusConjugation.lieKernelMapLinear_ofId_self G c⟩
  have hg : IsNormalizedKostantLift p z.vector Y (u * v) := ⟨h, u, hu, v, hv, rfl⟩
  exact ⟨⟨u, hu, e.symm.trans h⟩, u * v, hg, fun _ hg' => IsNormalizedKostantLift.unique hc hg' hg⟩

end Langlands.Endoscopy.Weighted
