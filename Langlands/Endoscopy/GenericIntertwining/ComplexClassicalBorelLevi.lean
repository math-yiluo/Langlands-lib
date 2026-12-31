import Langlands.Endoscopy.GenericIntertwining.ComplexDiagonalInduction
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSpecialConnected
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFormComplexStructure
import Langlands.Representation.RealReductive.AdjointExponential

/-! # Minimality and the zero Levi for the complex classical Borel pairs -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC ClassicalForm Langlands.RealReductive

section Commutative

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A G : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (P : ParabolicPair R)

/-- When the Levi is commutative, the zero Levi has trivial adjoint action and
hence abelian Lie algebra. -/
theorem zeroLevi_abelian_of_commute (hc : ∀ x y : P.leviSubgroup, Commute x y) :
    IsLieAbelian P.zeroLevi.lieAlgebra := by
  have hz (x : P.zeroLeviSubgroup) : x ∈ Subgroup.center P.zeroLeviSubgroup := by
    refine Subgroup.mem_center_iff.mpr fun y => Subtype.ext ?_
    exact congrArg (fun g : P.leviSubgroup => (g : G)) (hc ⟨y, y.2.1⟩ ⟨x, x.2.1⟩).eq
  constructor
  intro X Y
  have hfix (s : ℝ) : P.zeroLevi.adjoint (P.zeroLevi.exp (s • X)) Y = Y := by
    rw [P.zeroLevi.adjoint_eq_one_of_mem_center (hz _)]
    rfl
  have hd := P.zeroLevi.hasDerivAt_adjoint_exp_smul_apply X Y 0
  rw [hfix 0, funext hfix] at hd
  exact hd.unique (hasDerivAt_const (0 : ℝ) Y)

end Commutative

variable (b : Family) (n m : ℕ)

/-- The compatible complex structure on the ambient real Lie algebra for the
split even special orthogonal Borel, given by matrix multiplication by `i`. -/
def evenComplexStructure : (specialComplex m).CompatibleComplexStructure :=
  (specialLie m true ℂ (isPositive_ofStar_complexMatrix _)).complexStructure rfl

theorem bcBorel_levi_commute (x y : (bcBorel b n).pair.leviSubgroup) : Commute x y :=
  commute_of_diagonal _ (fun _ hg _ _ h => bcBorel_levi_offDiag b n hg h) x y

theorem bcBorel_minimal : (bcBorel b n).pair.IsMinimal :=
  isMinimal_of_commute _ (bcBorel_levi_commute b n)

theorem bcBorel_zeroLevi_abelian : IsLieAbelian (bcBorel b n).pair.zeroLevi.lieAlgebra :=
  zeroLevi_abelian_of_commute _ (bcBorel_levi_commute b n)

theorem evenBorel_levi_commute (x y : (evenBorel m).pair.leviSubgroup) : Commute x y :=
  commute_of_diagonal _ (fun _ hg _ _ h => evenBorel_levi_offDiag m hg h) x y

theorem evenBorel_minimal : (evenBorel m).pair.IsMinimal :=
  isMinimal_of_commute _ (evenBorel_levi_commute m)

theorem evenBorel_zeroLevi_abelian : IsLieAbelian (evenBorel m).pair.zeroLevi.lieAlgebra :=
  zeroLevi_abelian_of_commute _ (evenBorel_levi_commute m)

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
