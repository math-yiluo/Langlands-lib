import Langlands.Representation.RealReductive.JacquetModuleExactnessProof
import Langlands.Representation.RealReductive.JacquetModuleWeights
import Langlands.Representation.RealReductive.GKModuleMaximalQuotient

/-! # Lifting a Jacquet weight from a submodule -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.GKModule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- A transpose weight for a normalizer of the nilradical on the Jacquet module
of an embedded module also occurs on the ambient Jacquet module. -/
theorem exists_jacquetWeight_of_inclusion (P : ParabolicPair R)
    {W : GKModule.{u, v, w} R} {Y : GKModule.{u, v, w'} R}
    (hY : Y.IsNilradicalFinitelyGenerated P) (j : W.Space →ₗ[ℂ] Y.Space)
    (hj : W.IsIntertwiner Y j) (hinj : Function.Injective j)
    (a : R.complexLieAlgebra) (ha : ∀ y ∈ P.complexNilradical, ⁅a, y⁆ ∈ P.complexNilradical)
    (c : ℂ) (g : Module.Dual ℂ W.Space) (hg : g ∈ W.jacquetModule P) (hne : g ≠ 0)
    (he : ∀ w, g (W.lieAction a w) = c * g w) :
    ∃ l ∈ Y.jacquetModule P, l ≠ 0 ∧ ∀ y, l (Y.lieAction a y) = c * l y := by
  obtain ⟨m, hm, hmj⟩ := jacquetModuleExactness 𝔸 G R P W Y hY j hj hinj g hg
  obtain ⟨k, hk⟩ := (mem_jacquetModule_iff P Y m).mp hm
  let N := Y.nilradicalPower P k
  let T : Module.End ℂ (Module.Dual ℂ Y.Space) := (Y.lieAction a).dualMap - c • 1
  have hT (l : Module.Dual ℂ Y.Space) (y : Y.Space) : T l y = l (Y.lieAction a y) - c * l y := rfl
  let A := N.dualAnnihilator ⊓ (j.dualMap.comp T).ker
  have hA (l : Module.Dual ℂ Y.Space) : l ∈ A ↔
      (∀ y ∈ N, l y = 0) ∧ (T l).comp j = 0 := by
    rw [show A = N.dualAnnihilator ⊓ (j.dualMap.comp T).ker from rfl, Submodule.mem_inf, Submodule.mem_dualAnnihilator]
    rfl
  have hmA : m ∈ A := by
    refine (hA m).mpr ⟨hk, ?_⟩
    ext w
    change T m (j w) = 0
    rw [hT, ← hj.2, ← LinearMap.comp_apply, ← LinearMap.comp_apply m j, hmj, he, sub_self]
  have hTA : ∀ l ∈ A, T l ∈ A := by
    intro l hl
    obtain ⟨hl, hl'⟩ := (hA l).mp hl
    refine (hA _).mpr ⟨fun y hy => ?_, ?_⟩
    · rw [hT, hl _ (lieAction_mem_nilradicalPower_of_normalizes P Y ha k y hy), hl _ hy,
        mul_zero, sub_self]
    · ext w
      change T (T l) (j w) = 0
      rw [hT, ← hj.2, ← LinearMap.comp_apply, ← LinearMap.comp_apply (T l) j, hl']
      simp
  have := finiteDimensional_quotient_nilradicalPower_one P Y hY
  have : FiniteDimensional ℂ N.dualAnnihilator := finiteDimensional_dualAnnihilator_nilradicalPower P Y k
  have : FiniteDimensional ℂ A := Submodule.finiteDimensional_of_le inf_le_left
  let S := T.restrict (show Set.MapsTo T A A from fun _ hl => hTA _ hl)
  have hns : ¬ Function.Surjective S := by
    intro hs
    obtain ⟨l, hl⟩ := hs ⟨m, hmA⟩
    have heq : T l = m := congrArg Subtype.val hl
    apply hne
    rw [← hmj, ← heq]
    exact ((hA l).mp l.property).2
  have hker : S.ker ≠ ⊥ := fun h => hns (LinearMap.injective_iff_surjective.mp
    (LinearMap.ker_eq_bot.mp h))
  obtain ⟨l, hl, hlne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨l, (mem_jacquetModule_iff P Y _).mpr ⟨k, ((hA l).mp l.property).1⟩,
    fun hz => hlne (Subtype.ext hz), fun y => ?_⟩
  have hz : T l = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hl)
  exact sub_eq_zero.mp ((hT l y).symm.trans (DFunLike.congr_fun hz y))

end Langlands.RealReductive.GKModule
