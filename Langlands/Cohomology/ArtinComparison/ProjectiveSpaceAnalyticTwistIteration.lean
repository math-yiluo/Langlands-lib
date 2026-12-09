import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticTwisting
import Langlands.Cohomology.ArtinComparison.SheafSectionMultiplicationComm
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerBridge
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! # Iterated twists on complex projective space -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace Langlands.Cohomology.ArtinComparison

attribute [local implicit_reducible] TopCat.Sheaf

local notation "P" n => complexProjectiveSpace n complexBasePoint

private abbrev projectiveAnalyticModules (n : ℕ) :=
  SheafOfModules.{0} (complexHolomorphicRings (P n))

local notation "M" n => projectiveAnalyticModules n
local notation "Tw[" n ", " d "]" => complexProjectiveAnalyticTwist n d

set_option backward.isDefEq.respectTransparency false in
/-- The analytified lines of opposite degrees are tensor inverses. -/
theorem complexProjectiveAnalyticTwistLineInvertible (n : ℕ) (d : ℤ) :
    Stacks.SheafOfModules.IsInvertible (complexRingedSpace (P n)).presheaf
      (complexHolomorphicRings (P n)).property (complexProjectiveAnalyticTwistLine n d) :=
  (Stacks.SheafOfModules.isInvertible_iff_exists_tensor_iso_unit
    (complexProjectiveAnalyticTwistLine n d)).mpr
    ⟨complexProjectiveAnalyticTwistLine n (-d),
      ⟨complexProjectiveAnalyticTwistLineAddIso n d (-d) ≪≫
        eqToIso (congrArg (complexProjectiveAnalyticTwistLine n) (add_neg_cancel d)) ≪≫
        complexProjectiveAnalyticTwistLineZeroIso n⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Right tensoring with the line of degree `d` is an equivalence. -/
theorem complexProjectiveAnalyticTwistIsEquivalence (n : ℕ) (d : ℤ) :
    Tw[n, d].IsEquivalence := by
  let X := complexRingedSpace (P n)
  let := complexProjectiveAnalyticTwistLineInvertible n d
  exact Stacks.SheafOfModules.isEquivalence_tensorRightFunctor_of_stacksIsInvertible
    X.presheaf (complexHolomorphicRings (P n)).property (complexProjectiveAnalyticTwistLine n d)

/-- Iteration of right tensoring with the degree-one twisting line. -/
def complexProjectiveAnalyticTwistIteration (n : ℕ) : ℕ → ((M n) ⥤ (M n))
  | 0 => 𝟭 _
  | m + 1 => Tw[n, (1 : ℤ)] ⋙ complexProjectiveAnalyticTwistIteration n m

local notation "T[" n ", " m "]" => complexProjectiveAnalyticTwistIteration n m

instance (n m : ℕ) : T[n, m].IsEquivalence := by
  let := complexProjectiveAnalyticTwistIsEquivalence n 1
  induction m with
  | zero => exact (inferInstance : (𝟭 (M n)).IsEquivalence)
  | succ m hm =>
    let := hm
    exact (inferInstance : (Tw[n, (1 : ℤ)] ⋙ T[n, m]).IsEquivalence)

/-- The iterated degree-one twist of a module is isomorphic to its degree-`m` twist. -/
def complexProjectiveAnalyticTwistIterationIso (n : ℕ) :
    (m : ℕ) → (F : M n) → T[n, m].obj F ≅ Tw[n, (m : ℤ)].obj F
  | 0, F => (complexProjectiveAnalyticTwistZeroIso n F).symm
  | m + 1, F =>
    complexProjectiveAnalyticTwistIterationIso n m (Tw[n, (1 : ℤ)].obj F) ≪≫
      complexProjectiveAnalyticTwistAddIso n 1 (m : ℤ) F ≪≫
      eqToIso (congrArg (fun d : ℤ => Tw[n, d].obj F)
        (show (1 : ℤ) + (m : ℤ) = ((m + 1 : ℕ) : ℤ) by simp [add_comm]))

/-- Both the kernel and the cokernel of an iterated map are iterates of the original kernel and
cokernel, and thus identify with the corresponding twists. -/
def ProjectiveSpaceAnalyticTwistIterationStatement : Prop :=
  ∀ (n m : ℕ) {F G : M n} (f : F ⟶ G),
    Nonempty (kernel (T[n, m].map f) ≅ Tw[n, (m : ℤ)].obj (kernel f)) ∧
      Nonempty (cokernel (T[n, m].map f) ≅ Tw[n, (m : ℤ)].obj (cokernel f))

theorem projectiveSpaceAnalyticTwistIteration : ProjectiveSpaceAnalyticTwistIterationStatement := by
  intro n m F G f
  exact ⟨⟨(PreservesKernel.iso T[n, m] f).symm ≪≫
      complexProjectiveAnalyticTwistIterationIso n m (kernel f)⟩,
    ⟨(PreservesCokernel.iso T[n, m] f).symm ≪≫
      complexProjectiveAnalyticTwistIterationIso n m (cokernel f)⟩⟩

set_option maxHeartbeats 1500000 in
/-- The maps induced by two sections of the degree-one twisting line commute in consecutive
terms of the iteration. -/
theorem complexProjectiveAnalyticTwistIteration_section_comm (n m : ℕ) (F : M n)
    (s t : SheafOfModules.unit (complexHolomorphicRings (P n)) ⟶
      complexProjectiveAnalyticTwistLine n 1) :
    let X := complexRingedSpace (P n)
    let a := sheafSectionMultiplication X s F
    let b := sheafSectionMultiplication X t F
    T[n, m].map a ≫ T[n, m + 1].map b = T[n, m].map b ≫ T[n, m + 1].map a := by
  dsimp only
  let X := complexRingedSpace (P n)
  let a := sheafSectionMultiplication X s F
  let b := sheafSectionMultiplication X t F
  let U := Tw[n, (1 : ℤ)]
  have h : a ≫ U.map b = b ≫ U.map a :=
    sheafSectionMultiplicationComm X (complexProjectiveAnalyticTwistLine n 1) F
      (complexProjectiveAnalyticTwistLineInvertible n 1) s t
  change T[n, m].map a ≫ T[n, m].map (U.map b) =
    T[n, m].map b ≫ T[n, m].map (U.map a)
  exact (T[n, m].map_comp a (U.map b)).symm.trans
    ((congrArg T[n, m].map h).trans (T[n, m].map_comp b (U.map a)))

end Langlands.Cohomology.ArtinComparison
