import Langlands.Endoscopy.Tempered.GenericCoefficientStatement
import Langlands.Endoscopy.GenericIntertwining.Models
import Langlands.Representation.Aubert.General.RationalParabolicDecomposition
import Langlands.Representation.Aubert.General.StandardFamilyStructure
import Langlands.Representation.Unitary.Basic
import Langlands.GroupScheme.Rational.StandardCocharacterProof

/-! # Standard induction on the connected rational group in the tempered comparison -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Tempered

open GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Aubert.General.RationalPointFamily GenericIntertwining

universe u v

/-- The actual parabolic of a standard Levi, in the model used by the self-map. -/
abbrev standardInducingParabolic
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (i : T.toGrp ⟶ G) (hi : IsMaximalSplitTorus i)
    (ν : cocharacterLattice T) (hν : IsGenericCocharacter i ν)
    (I : Finset (SimpleRoot i ν)) :
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    Parabolic (RationalPoint k G.X) := by
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
  exact ⟨parabolic i ν I, levi i ν I, unipotent i ν I,
    isSemidirectDecomposition_of_standardCocharacterStatement
      i ν standardCocharacter hG hi hν I,
    isClosed_unipotent_of_isNonarchimedeanLocalField i ν I⟩

/-- Geometric and representation-theoretic inputs for the invariant operator test
at a nonarchimedean place, with a separate summand for each occurrence. -/
def InductionSplittingStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G)
    (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (i : T.toGrp ⟶ G) (hi : IsMaximalSplitTorus i),
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    ∀ [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)]
      [T2Space (RationalPoint k G.X)]
      (ν : cocharacterLattice T) (hν : IsGenericCocharacter i ν)
      (I : Finset (SimpleRoot i ν)),
      let P := standardInducingParabolic hG i hi ν hν I
      IsClosed (P.P : Set (RationalPoint k G.X)) ∧
      (∃ C : Set (RationalPoint k G.X), IsCompact C ∧
        ∀ x, ∃ p : P.P, ∃ y ∈ C, (p : RationalPoint k G.X) * y = x) ∧
      ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ P.M V),
        IsAdmissible π → π.IsIrreducible → IsUnitarizable π →
        IsSmooth (π.comp P.split.projection) ∧ IsAdmissible (P.ind π) ∧
        Nonempty (Splitting.{u,max u v,max u v,0} (P.ind π))

end Langlands.Endoscopy.Tempered
