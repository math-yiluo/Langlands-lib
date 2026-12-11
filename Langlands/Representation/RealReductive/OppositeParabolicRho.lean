import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeIntertwiningStatement
import Langlands.Representation.RealReductive.ParabolicRootTrace

/-! # The shift and nilradical of the opposite parabolic -/

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

theorem opposite_nilradical : P.opposite.nilradical = P.oppositeNilradical := by
  change (⨆ α, ⨆ _ : P.IsRoot α ∧ 0 < α (-P.regularElement), P.rootSpace α) =
    ⨆ α, ⨆ _ : P.IsRoot α ∧ α P.regularElement < 0, P.rootSpace α
  simp only [map_neg, Left.neg_pos_iff]

private theorem finrank_rootSpace_neg (α : Module.Dual ℝ P.splitPart) :
    Module.finrank ℝ (P.rootSpace (-α)) = Module.finrank ℝ (P.rootSpace α) := by
  let e : P.rootSpace (-α) ≃ₗ[ℝ] P.rootSpace α :=
    { toFun := fun x => ⟨R.dagger x, by simpa only [neg_neg] using P.dagger_mem_rootSpace x.property⟩
      invFun := fun x => ⟨R.dagger x, P.dagger_mem_rootSpace x.property⟩
      left_inv := fun _ => Subtype.ext (Langlands.Shimura.AlgebraInvolution.apply_apply _ _)
      right_inv := fun _ => Subtype.ext (Langlands.Shimura.AlgebraInvolution.apply_apply _ _)
      map_add' := fun x y => Subtype.ext (map_add R.dagger.linear x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul R.dagger.linear c x.val) }
  exact e.finrank_eq

private def oppositePositiveRootEquiv : P.positiveRoots ≃ P.opposite.positiveRoots where
  toFun α := ⟨-α.val, by
    change P.IsRoot (-α.val) ∧ 0 < (-α.val) (-P.regularElement)
    exact ⟨P.isRoot_neg α.property.1, by simpa only [map_neg, LinearMap.neg_apply, neg_neg] using α.property.2⟩⟩
  invFun α := ⟨-α.val, by
    have hα : P.IsRoot α.val ∧ 0 < α.val (-P.regularElement) := α.property
    have hneg : α.val (-P.regularElement) = (-α.val) P.regularElement := α.val.map_neg _
    exact ⟨P.isRoot_neg hα.1, hneg ▸ hα.2⟩⟩
  left_inv α := Subtype.ext (neg_neg α.val)
  right_inv α := Subtype.ext (neg_neg α.val)

theorem opposite_rho : (P.opposite.rho : Module.Dual ℝ P.splitPart) = -P.rho := by
  classical
  let _ := P.positiveRoots_finite.fintype
  let _ := P.opposite.positiveRoots_finite.fintype
  have hsum : (∑ α : P.opposite.positiveRoots, (Module.finrank ℝ (P.rootSpace α.val) : ℝ) • α.val) =
      -∑ β : P.positiveRoots, (Module.finrank ℝ (P.rootSpace β.val) : ℝ) • β.val := by
    rw [← Finset.sum_neg_distrib]
    apply Fintype.sum_equiv (P.oppositePositiveRootEquiv.symm)
    intro α
    obtain ⟨β, rfl⟩ := P.oppositePositiveRootEquiv.surjective α
    rw [Equiv.symm_apply_apply]
    change (Module.finrank ℝ (P.rootSpace (-β.val)) : ℝ) • (-β.val) =
        -((Module.finrank ℝ (P.rootSpace β.val) : ℝ) • β.val)
    rw [P.finrank_rootSpace_neg, smul_neg]
  simp only [rho, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  exact (congrArg (fun z : Module.Dual ℝ P.splitPart => (1 / 2 : ℝ) • z) hsum).trans (smul_neg _ _)

theorem opposite_zeroLevi : (P.opposite.zeroLevi : RealReductiveGroup 𝔸 P.zeroLeviSubgroup) =
    P.zeroLevi := rfl

/-- Reversing the regular element exchanges the nilradicals and negates
the half-sum of roots, while giving the same zero Levi. -/
def OppositeParabolicRhoStatement : Prop :=
  P.opposite.nilradical = P.oppositeNilradical ∧
    (P.opposite.rho : Module.Dual ℝ P.splitPart) = -P.rho ∧
    (P.opposite.zeroLevi : RealReductiveGroup 𝔸 P.zeroLeviSubgroup) = P.zeroLevi

theorem oppositeParabolicRho : OppositeParabolicRhoStatement P :=
  ⟨P.opposite_nilradical, P.opposite_rho, P.opposite_zeroLevi⟩

end Langlands.RealReductive.ParabolicPair
