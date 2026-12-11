import Langlands.Algebra.PositiveInvolutionComplexification
import Langlands.Representation.RealReductive.ComplexHullExponential
import Langlands.Representation.RealReductive.LeviWeylDiscriminant
import Langlands.Representation.RealReductive.ParabolicLeviCartan

/-! # Density in the Cartan centralizer of the complex Levi -/

set_option autoImplicit false
set_option maxHeartbeats 600000

noncomputable section

open scoped TensorProduct
open Langlands.LinearLieGroup Langlands.ComplexUnitZariskiClosure Set

open private centralizerIn mem_centralizerIn isClosed_centralizerIn dense_centralizer_finset
  from Langlands.Representation.RealReductive.HullTorusCentralizerProof

open private complexHullLie complexHullLie_smul connectedSpace_complexHull realComponentImage
  instNormedRingTensorProductRealComplex_langlands
  instNormedAlgebraComplexTensorProductReal_langlands
  instNormedAlgebraRealTensorProductComplex_langlands
  instCompleteSpaceTensorProductRealComplex_langlands
  from Langlands.Representation.RealReductive.InnerTypeConnectedProof

open private includeRight_mem_complexHullLie
  from Langlands.Representation.RealReductive.ComplexHullExponential

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P : ParabolicPair R)

local notation "B" => ℂ ⊗[ℝ] A
local notation "M₀" => P.zeroLevi.identityComponent
local notation "j" => (Algebra.TensorProduct.includeRight : A →ₐ[ℝ] B)

attribute [local instance] instNormedRingTensorProductRealComplex_langlands
  instNormedAlgebraComplexTensorProductReal_langlands
  instNormedAlgebraRealTensorProductComplex_langlands instCompleteSpaceTensorProductRealComplex_langlands

private local instance : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

/-- Include the real Cartan directions of the zero Levi in the complexified algebra. -/
def complexLeviCartanInclusion (T : LieSubalgebra ℝ (M₀).lieAlgebra) : T →ₗ[ℝ] B :=
  (j).toLinearMap.comp ((M₀).lieAlgebra.toSubmodule.subtype.comp T.incl.toLinearMap)

private theorem complexLeviCartanCentralizer_eq (T : LieSubalgebra ℝ (M₀).lieAlgebra) :
    P.complexLeviCartanCentralizer T =
      centralizerIn P.complexLeviHull (range (P.complexLeviCartanInclusion T)) := by
  ext z
  rw [mem_centralizerIn]
  change (_ ∧ ∀ X : T, Commute (z : B) (P.complexLeviCartanInclusion T X)) ↔ _
  simp only [forall_mem_range]

/-- The Cartan centralizer is closed in the units of the complexified algebra. -/
theorem isClosed_complexLeviCartanCentralizer (T : LieSubalgebra ℝ (M₀).lieAlgebra) :
    IsClosed (P.complexLeviCartanCentralizer T : Set Bˣ) := by
  rw [P.complexLeviCartanCentralizer_eq T]
  exact isClosed_centralizerIn
    (isClosed_subgroup (Module.Basis.baseChange ℂ (Module.finBasis ℝ A))
      (realComponentImage P.leviGroup)) _

private theorem i_smul_cartanInclusion_fixed {T : LieSubalgebra ℝ (M₀).lieAlgebra}
    (hT : (M₀).IsCompactCartan T) (X : T) :
    R.dagger.conjBaseChange (Complex.I • P.complexLeviCartanInclusion T X) =
      Complex.I • P.complexLeviCartanInclusion T X := by
  have hX : R.dagger ((X : (M₀).lieAlgebra) : A) = -((X : (M₀).lieAlgebra) : A) :=
    (M₀).mem_realKAlgebra.mp (hT.2 X.property)
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  change R.dagger.conjBaseChange (Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] ((X : (M₀).lieAlgebra) : A))) =
    Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] ((X : (M₀).lieAlgebra) : A))
  simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    Langlands.Shimura.AlgebraInvolution.conjBaseChange_tmul, hI, hX,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]

private theorem i_smul_cartanInclusion_exp_mem {T : LieSubalgebra ℝ (M₀).lieAlgebra}
    (X : T) (t : ℝ) :
    expUnit B (t • (Complex.I • P.complexLeviCartanInclusion T X)) ∈ P.complexLeviHull := by
  have hX : ((X : (M₀).lieAlgebra) : A) ∈ P.zeroLevi.lieAlgebra :=
    P.zeroLevi.identityComponent_lieAlgebra ▸ (X : (M₀).lieAlgebra).property
  let Y : P.leviGroup.lieAlgebra :=
    ⟨_, P.mem_leviGroup_lieAlgebra_of_mem_zeroLevi hX⟩
  have hY : P.complexLeviCartanInclusion T X ∈ complexHullLie P.leviGroup :=
    includeRight_mem_complexHullLie P.leviGroup Y
  exact (complexHullLie_smul P.leviGroup Complex.I hY) t

/-- The identity component of the Cartan centralizer is real Zariski dense
in the centralizer in the units of the complexified algebra. -/
theorem complexLeviCartanCentralizer_identityComponent_dense
    {T : LieSubalgebra ℝ (M₀).lieAlgebra} (hT : (M₀).IsCompactCartan T) :
    ∀ p ∈ polynomialFunctions B,
      (∀ z ∈ connectedComponent (1 : P.complexLeviCartanCentralizer T), p (z : Bˣ) = 0) →
        ∀ z ∈ P.complexLeviCartanCentralizer T, p (z : B) = 0 := by
  classical
  let b := Module.finBasis ℝ T
  let s := Finset.univ.image fun i => Complex.I • P.complexLeviCartanInclusion T (b i)
  have hs : P.complexLeviCartanCentralizer T = centralizerIn P.complexLeviHull (s : Set B) := by
    rw [P.complexLeviCartanCentralizer_eq T]
    ext z
    simp only [mem_centralizerIn, forall_mem_range, Finset.mem_coe, s, Finset.mem_image,
      Finset.mem_univ, true_and, forall_exists_index]
    refine and_congr_right fun _ => ⟨fun h x i hx => ?_, fun h X => ?_⟩
    · rw [← hx]
      exact (h (b i)).smul_right Complex.I
    · rw [← b.sum_repr X, map_sum]
      apply Commute.sum_right
      intro i _
      rw [map_smul]
      have hi := h _ i rfl
      exact ((Commute.smul_right_iff₀ Complex.I_ne_zero).mp hi).smul_right _
  rw [hs]
  have hclosed : IsClosed (P.complexLeviHull : Set Bˣ) :=
    isClosed_subgroup (Module.Basis.baseChange ℂ (Module.finBasis ℝ A))
      (realComponentImage P.leviGroup)
  let : ConnectedSpace P.complexLeviHull := connectedSpace_complexHull P.leviGroup
  have hdense (p : B → ℝ) (_hp : p ∈ polynomialFunctions B)
      (h0 : ∀ z ∈ connectedComponent (1 : P.complexLeviHull), p (z : Bˣ) = 0)
      (z : Bˣ) (hz : z ∈ P.complexLeviHull) : p (z : B) = 0 :=
    h0 ⟨z, hz⟩ (by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _)
  refine dense_centralizer_finset R.dagger.conjBaseChange R.dagger_isPositive.conjBaseChange
    hclosed hdense s ?_ ?_
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨P.i_smul_cartanInclusion_fixed hT _, P.i_smul_cartanInclusion_exp_mem _⟩
  · intro x hx y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    have h := (M₀).commute_of_mem_cartan hT.1 (b i).property (b k).property
    exact (((h.map j).smul_left Complex.I).smul_right Complex.I)

end Langlands.RealReductive.ParabolicPair
