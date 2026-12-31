import Langlands.Representation.CuspidalInduction.CanonicalCompatibility

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal ValuativeRel
namespace CuspidalInduction
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Langlands.Cohomology
open Langlands.Covering.KaplanSzpruch Cover
attribute [local instance] RootMotion.affineSource RootMotion.pointTopology
universe k u v t w z
variable {κ : Type k} [Field κ] {F : Type u} [Field F] [TopologicalSpace F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {E : Type v} [Group E] [TopologicalSpace E] {q : E →* rationalPoints G}

variable {X : Type t} [MulAction (rationalPoints G) X]
    (J K : X → ℝ≥0 → Subgroup (rationalPoints G))

def PositiveType (J K : X → ℝ≥0 → Subgroup (rationalPoints G))
    (A : SmoothRep κ (rationalPoints G)) (O : Set (X × Submodule κ A)) : Prop :=
  let r := depth A.representation K
  0 < r → ∀ (x : X) (W : Submodule κ A), (x,W) ∈ O →
    ∀ (P : GroupScheme (Spec (CommRingCat.of F))) (i : P ⟶ G), IsParabolicSubgroup i →
      W ⊓ fixedVectors A.representation (J x r ⊓ (rationalPoints.map i).range) = ⊥

/-- One assignment for the fixed rational group and filtration, including
the full stabilizer type test on an arbitrary test universe. -/
def Theorem11 (κ : Type k) [Field κ] [IsTopologicalGroup (rationalPoints G)]
    (J K : X → ℝ≥0 → Subgroup (rationalPoints G)) : Prop :=
  (∀ A : SmoothRep.{k,u,w} κ (rationalPoints G), Nontrivial A →
    IsLeast (depths A.representation K) (depth A.representation K)) ∧
  ∃ O : ∀ A : SmoothRep.{k,u,w} κ (rationalPoints G), Cuspidal G A → Set (X × Submodule κ A),
    (∀ A h, IsAdmissible A.representation ∧ Realizes A.representation K (O A h) ∧
      OrbitTypes.{k,u,t,w,z} A.representation (O A h) ∧ PositiveType J K A (O A h)) ∧
    ∀ A B h l (a : A.representation.Equiv B.representation), transport a (O A h) = O B l

variable [IsTopologicalGroup E] {Cyc : Subgroup κˣ}

def GenuineAssignment (C : Canonical q) (e : q.ker ≃* Cyc)
    (K : X → ℝ≥0 → Subgroup (rationalPoints G)) : Prop :=
  letI := MulAction.compHom X q
  ∃ O : ∀ A : SmoothRep.{k,v,w} κ E, C.GenuineInput e A → Set (X × Submodule κ A),
    (∀ A h, IsAdmissible A.representation ∧
      OrbitTypes.{k,v,t,w,z} A.representation (O A h) ∧
      ∀ j : At K q (coverDepth K q A.representation), Present (K := K) j A.representation →
        GenuineOrbit e K A.representation j (O A h)) ∧
    ∀ A B h l (a : A.representation.Equiv B.representation), transport a (O A h) = O B l

/-- The splitting conclusions concern every smooth irreducible genuine
representation, whether or not it is cuspidal. The orbit conclusion uses
the actual Jacquet quotients for the canonical lifts. -/
def TheoremA4 (e : q.ker ≃* Cyc)
    (K : X → ℝ≥0 → Subgroup (rationalPoints G)) : Prop :=
  LocalCoverProperties q ∧ DiscreteTopology q.ker ∧ IsCyclic Cyc ∧
  IsUnit (Nat.card q.ker : κ) ∧
  (∀ A : SmoothRep.{k,v,w} κ E, A.IsIrreducible →
    (∀ ζ : Cyc, ∀ v : A, A.representation (e.symm ζ).val v = (ζ.val : κ) • v) →
    DepthLaw K q A.representation ∧
      levelsAt K q A.representation = Set.Ici (coverDepth K q A.representation) ∧
      ∃! j : At K q (coverDepth K q A.representation), Present (K := K) j A.representation) ∧
  ∃ C : Canonical q, C.Coherent K ∧ GenuineAssignment.{k,u,v,t,w,z} C e K

end CuspidalInduction
