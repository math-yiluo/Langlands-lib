import Langlands.Representation.RealReductive.CayleyEvenRoots
import Langlands.Representation.RealReductive.CayleySeriesCartan
import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsParameterTraceDual
import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive

/-! # A relative family from a real vanishing subsystem with even pairings -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.ParabolicPair
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
open private isCartanRoot_neg from Langlands.Representation.RealReductive.CartanPositiveSystemExists
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
set_option maxHeartbeats 2000000

variable (S : ParabolicPair R) (ν : S.ComplexDual)

/-- Split vector representing the imaginary part of the exponent. -/
def imaginaryTraceDual : S.splitPart :=
  (S.exists_isTraceDual_of_linearForm (Complex.imLm.comp (show S.splitPart →ₗ[ℝ] ℂ from ν))).choose

theorem imaginaryTraceDual_spec (X : S.splitPart) :
    traceForm (S.imaginaryTraceDual ν : A) (X : A) = (ν X).im :=
  (S.exists_isTraceDual_of_linearForm (Complex.imLm.comp (show S.splitPart →ₗ[ℝ] ℂ from ν))).choose_spec X

theorem corootInSplitPart_zero_iff (hν : ∀ X, (ν X).re = 0)
    {h : LieSubalgebra ℝ R.lieAlgebra}
    (hS : S.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    {α : h →ₗ[ℝ] ℂ} (ha : R.IsRealCartanRoot h α) (C : R.RealCartanRootTriple h α) :
    ν (C.corootInSplitPart S hS) = 0 ↔ α (S.splitInCartan hS (S.imaginaryTraceDual ν)) = 0 := by
  have hi := S.traceForm_coroot_eq_zero_iff hS C (S.imaginaryTraceDual ν)
  rw [traceForm_comm, S.imaginaryTraceDual_spec] at hi
  exact ⟨fun he => Complex.ext (hi.mp (by rw [he]; rfl)) (ha.2 _),
    fun he => Complex.ext (hν _) (hi.mpr (congrArg Complex.re he))⟩

namespace SeriesCartan
variable {S} {σ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup}
  (T : S.SeriesCartan σ) (U : Set S.splitPart)

/-- The compact series vector together with the specified split directions. -/
def testVectors : Set T.h := insert T.X (S.splitInCartan T.hS '' U)

/-- Select one sign using the parabolic chamber. -/
def positiveVanishingRoots : Set (T.h →ₗ[ℝ] ℂ) :=
  {α | R.IsCartanRoot T.h α ∧ (∀ Z ∈ T.testVectors U, α Z = 0) ∧
    0 < (α (S.splitInCartan T.hS S.regularElement)).re}

theorem finite_positiveVanishingRoots : (T.positiveVanishingRoots U).Finite :=
  (finite_cartanRoots T.hh.1).subset fun _ ha => ha.1

/-- A numbering of the positive vanishing roots, allowing the empty system. -/
def rootNumbering : Fin (T.positiveVanishingRoots U).ncard ≃ T.positiveVanishingRoots U := by
  letI := (T.finite_positiveVanishingRoots U).to_subtype
  exact (Finite.equivFin (T.positiveVanishingRoots U)).symm

variable (hu : R.HasEvenRealPairingsOn (T.testVectors U))

theorem vanishingRoot_or_neg {α : T.h →ₗ[ℝ] ℂ} (ha : R.IsCartanRoot T.h α)
    (hz : ∀ Z ∈ T.testVectors U, α Z = 0) (hu : R.HasEvenRealPairingsOn (T.testVectors U)) :
    α ∈ T.positiveVanishingRoots U ∨ -α ∈ T.positiveVanishingRoots U := by
  obtain ⟨C⟩ := R.nonempty_realCartanRootTriple T.hh (hu α ha hz).1
  have hne : (α (S.splitInCartan T.hS S.regularElement)).re ≠ 0 :=
    S.isRoot_apply_regularElement_ne_zero (S.isRoot_splitRestriction T.hS C)
  rcases hne.lt_or_gt with h|h
  · exact Or.inr ⟨isCartanRoot_neg T.hh ha,fun Z hZ => by simp [hz Z hZ],by simpa using h⟩
  · exact Or.inl ⟨ha,hz,h⟩

local notation "I" => Fin (Set.ncard (T.positiveVanishingRoots U))
local notation "a" => fun i : I => Subtype.val (T.rootNumbering U i)

include hu in
theorem vanishing_real (i : I) : R.IsRealCartanRoot T.h ((a) i) :=
  (hu _ (T.rootNumbering U i).property.1 (T.rootNumbering U i).property.2.1).1

include hu in
theorem vanishing_orthogonal : Pairwise fun i j =>
    R.AreStronglyOrthogonalCartanRoots T.h ((a) i) ((a) j) := by
  intro i j hij
  obtain ⟨hi,hz,hp⟩ := (T.rootNumbering U i).property
  obtain ⟨hj,hw,hq⟩ := (T.rootNumbering U j).property
  apply hu.stronglyOrthogonal T.hh hi hj hz hw
  · exact fun e => hij ((T.rootNumbering U).injective (Subtype.ext e))
  · intro e
    rw [e,LinearMap.neg_apply,Complex.neg_re] at hp
    exact (neg_nonpos.mpr hq.le).not_gt hp

/-- Real triples chosen for the numbered roots. -/
def vanishingTriple (i : I) : R.RealCartanRootTriple T.h ((a) i) :=
  (R.nonempty_realCartanRootTriple T.hh (T.vanishing_real U hu i)).some

theorem vanishing_negative (i : I) (γ : T.h →ₗ[ℝ] ℂ)
    (hg : γ ∈ (T.vanishingTriple U hu i).negativeCorootRoots)
    (hv : S.VanishesOnSplitKernel (a) γ) : γ T.X ≠ 0 := by
  intro he
  apply (hu _ (T.rootNumbering U i).property.1 (T.rootNumbering U i).property.2.1).2
    (T.vanishingTriple U hu i) γ hg
  rintro Z (rfl|⟨Y,hY,rfl⟩)
  · exact he
  · exact hv _ Y.property fun j => congrArg Complex.re
      ((T.rootNumbering U j).property.2.1 _ (Set.mem_insert_of_mem _ ⟨Y,hY,rfl⟩))

/-- Relative family of all positive roots vanishing on the test vectors. -/
def vanishingFamily : S.RelativeCorootFamily (T.positiveVanishingRoots U).ncard :=
  T.relativeFamily (a) (T.vanishingTriple U hu) (T.vanishing_real U hu)
    (T.vanishing_orthogonal U hu) (T.vanishing_negative U hu)

theorem vanishingFamily_parameter (ν : S.ComplexDual) (hν : ∀ X, (ν X).re = 0)
    (hm : S.imaginaryTraceDual ν ∈ U) (i : I) :
    ν (((T.vanishingFamily U hu).C i).corootInSplitPart S (T.vanishingFamily U hu).hS) = 0 :=
  (S.corootInSplitPart_zero_iff ν hν T.hS (T.vanishing_real U hu i)
    (T.vanishingTriple U hu i)).mpr ((T.rootNumbering U i).property.2.1 _
      (Set.mem_insert_of_mem _ ⟨_,hm,rfl⟩))

end SeriesCartan
end Langlands.RealReductive.ParabolicPair
