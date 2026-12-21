import Langlands.Endoscopy.Weighted.GradedAssociatedCocharacter
import Langlands.Endoscopy.Weighted.GradeBracketAveraging
import Langlands.GroupScheme.Lie.Functoriality
import Langlands.GroupScheme.Lie.CocharacterGrading
import Langlands.GroupScheme.Lie.WeightSpaceBracket
import Langlands.GroupScheme.Rational.RootKernelIdentityWeights

/-! # Homogeneous bracket lifts in the fixed group -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

variable {k : Type u} [Field k]

private theorem homogeneous_lift {M N : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (f : M →ₗ[k] N)
    (U : ℤ → Submodule k M) (V : ℤ → Submodule k N)
    (hu : ⨆ n, U n = ⊤) (hv : iSupIndep V)
    (hf : ∀ n, ∀ x ∈ U n, f x ∈ V n)
    (i : ℤ) (y : N) (hy : y ∈ V i) (hr : y ∈ LinearMap.range f) :
    ∃ z ∈ U i, f z = y := by
  let W := ⨆ j, ⨆ (_ : j ≠ i), V j
  have h : LinearMap.range f ≤ (U i).map f ⊔ W := by
    rw [← Submodule.map_top, ← hu, Submodule.map_iSup]
    refine iSup_le fun j => ?_
    by_cases hj : j = i
    · subst j
      exact le_sup_left
    refine le_sup_of_le_right ?_
    rintro _ ⟨x, hx, rfl⟩
    have hjw : V j ≤ W :=
      (le_iSup (fun _ : j ≠ i => V j) hj).trans (le_iSup (fun n => ⨆ (_ : n ≠ i), V n) j)
    exact hjw (hf j x hx)
  obtain ⟨_, ⟨z, hz, rfl⟩, v, hvw, e⟩ := Submodule.mem_sup.mp (h hr)
  have hvi : v ∈ V i := by
    rw [eq_sub_iff_add_eq'.mpr e]
    exact (V i).sub_mem hy (hf i z hz)
  have hv0 := (Submodule.disjoint_def.mp (hv i)) v hvi hvw
  exact ⟨z, hz, by simpa [hv0] using e⟩

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {G H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

private theorem weight_lift [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (j : H ⟶ G) (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H)
    {X y : Additive (lieKernel G k)} (i : ℤ)
    (hx : X ∈ weightSpace (χ ≫ j) (Gm.powerHom _ 2))
    (hy : y ∈ weightSpace (χ ≫ j) (Gm.powerHom _ (i + 2)))
    (z : Additive (lieKernel H k)) (hz : ⁅Lie.targetMapLinear j k z, X⁆ = y) :
    ∃ w ∈ weightSpace χ (Gm.powerHom _ i), ⁅Lie.targetMapLinear j k w, X⁆ = y := by
  classical
  let f : Additive (lieKernel H k) →ₗ[k] Additive (lieKernel G k) :=
    { toFun := fun w => ⁅Lie.targetMapLinear j k w, X⁆
      map_add' := fun u v => by rw [map_add, add_lie]
      map_smul' := fun c v => by rw [map_smul, smul_lie]; rfl }
  let b : ℤ → characterLattice (Gm (Spec (CommRingCat.of k))) :=
    fun n => Gm.powerHom _ (n + 2)
  have hb : Function.Injective b :=
    fun _ _ e => add_right_cancel (Gm.powerHom_injective k e)
  have hind := (isInternal_weightSpace_of_isSplitTorus k G (Gm _) isSplitTorus_gm
    (χ ≫ j)).submodule_iSupIndep.comp hb
  refine homogeneous_lift f (fun n => weightSpace χ (Gm.powerHom _ n))
    (fun n => weightSpace (χ ≫ j) (b n)) (Lie.iSup_weightSpace_powerHom_eq_top χ)
    hind ?_ i y hy ⟨z, hz⟩
  intro n w hw
  dsimp only [b]
  rw [map_add]
  exact Lie.lie_mem_weightSpace_add _ (lieKernelHomLinear_mem_weightSpace j χ _ hw) hx

/-- A bracket equation between vectors in a common grade, with weights two and
`i + 2`, admits a fixed-group lift in weight `i` as soon as it admits any lift. -/
theorem grade_bracket_lift {m : ℕ} [NeZero m]
    (a : AutomorphicAction (FiniteOrderAction.rootsGroup k m) G)
    {C : GroupScheme (Spec (CommRingCat.of k))} [Smooth C.X.hom] [IsAffineHom C.X.hom]
    (j : C ⟶ G) (hj : a.fixedSubgroup.IsRepresentedBy j) (r : ZMod m)
    (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ identityComponent C)
    {X y : Additive (lieKernel G k)} (i : ℤ)
    (hX : X ∈ grade a r)
    (hx : X ∈ weightSpace (χ ≫ identityComponentι C ≫ j) (Gm.powerHom _ 2))
    (hy : y ∈ grade a r ⊓ weightSpace (χ ≫ identityComponentι C ≫ j)
      (Gm.powerHom _ (i + 2))) (hz : ∃ z : Additive (lieKernel G k), ⁅z, X⁆ = y) :
    ∃ w ∈ weightSpace χ (Gm.powerHom _ i),
      ⁅Lie.targetMapLinear (identityComponentι C ≫ j) k w, X⁆ = y := by
  obtain ⟨z, hz⟩ := hz
  have hm := Diagonalizable.Averaging.invariantPart_mem_range a j hj z
  rw [← IdentityComponent.range_targetMapLinear_comp j k] at hm
  obtain ⟨v, hv⟩ := hm
  refine weight_lift (identityComponentι C ≫ j) χ i hx hy.2 v ?_
  rw [hv]
  exact Diagonalizable.Averaging.invariantPart_lie a hX hy.1 hz

end Langlands.Endoscopy.Weighted.GradedNilpotent
