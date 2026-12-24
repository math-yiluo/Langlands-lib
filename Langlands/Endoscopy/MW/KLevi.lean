import Langlands.Endoscopy.MW.KSpace
import Langlands.Endoscopy.MW.ParabolicDescent

/-! # Real parabolic classes and Levi spaces of a twisted K-space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW

namespace KSpace
variable (K : KSpace) (i j : K.family.Index)

abbrev Pair := ParabolicPair (K.family.component i).G
abbrev GeomPoints := barSpec ℝ ⟶ (K.family.component i).G.X

/-- The geometric identification from `j` to `i`, corrected by an inner automorphism. -/
def adjusted (g : K.GeomPoints i) {T : RealTest} (a : T ⟶ barSpec ℝ) :
    (T ⟶ (K.family.component j).G.X) ≃* (T ⟶ (K.family.component i).G.X) :=
  ((K.frame.ψ i j).toFun a).trans (MulAut.conj (a ≫ g))

/-- The simultaneous correction on the twisted space. -/
def adjustedSpace (g : K.GeomPoints i) {T : RealTest} (a : T ⟶ barSpec ℝ)
    (x : T ⟶ (K.family.component j).G.X) : T ⟶ (K.family.component i).G.X :=
  (a ≫ g) * K.maps.transport i j a x * ((a ≫ g) ≫ (K.θ i).hom.hom.hom)⁻¹

/-- Equality of the two subgroup functors of the pairs after geometric transport. -/
def Matches (A : K.Pair i) (B : K.Pair j) (g : K.GeomPoints i) : Prop :=
  ∀ (T : RealTest) (a : T ⟶ barSpec ℝ) (x : T ⟶ (K.family.component j).G.X),
    (K.adjusted i j g a x ∈ (SubgroupFunctor.range A.i).carrier T ↔
      x ∈ (SubgroupFunctor.range B.i).carrier T) ∧
    (K.adjusted i j g a x ∈ (SubgroupFunctor.range A.m).carrier T ↔
      x ∈ (SubgroupFunctor.range B.m).carrier T)

/-- Corresponding geometric conjugacy classes of *pairs*. -/
def SamePairClass (A : K.Pair i) (B : K.Pair j) : Prop := ∃ g, K.Matches i j A B g

/-- All indices admitting a real parabolic pair in the indicated class. -/
def pairSupport (A : K.Pair i) : Set K.family.Index :=
  {k | ∃ B : K.Pair k, K.SamePairClass i k A B}

end KSpace

/-- A real K-Levi space presented with its parabolic and a rational origin
on each component. Only the components admitting the parabolic class occur. -/
structure KLeviSpace (K : KSpace) where
  support : Set K.family.Index
  nonempty : support.Nonempty
  part : ∀ i : support, LeviSpace (K.θ i.val)
  coherent : ∀ i j : support,
    K.SamePairClass i.val j.val (part i).toParabolicPair (part j).toParabolicPair
  exhaustive : ∀ i : support, K.pairSupport i.val (part i).toParabolicPair ⊆ support

/-- The equivalence relation, its effect on twisted normalizers, equality of
ordinary and twisted supports, and extension from any single component. -/
def KLeviStatement : Prop :=
  ∀ K : KSpace,
    (∀ i (A : K.Pair i), K.SamePairClass i i A A) ∧
    (∀ i j (A : K.Pair i) (B : K.Pair j), K.SamePairClass i j A B →
      K.SamePairClass j i B A) ∧
    (∀ i j k (A : K.Pair i) (B : K.Pair j) (C : K.Pair k),
      K.SamePairClass i j A B → K.SamePairClass j k B C → K.SamePairClass i k A C) ∧
    (∀ i j (A : K.Pair i) (B : K.Pair j) (g : K.GeomPoints i), K.Matches i j A B g →
      ∀ (T : RealTest) (a : T ⟶ barSpec ℝ) (x : T ⟶ (K.family.component j).G.X),
        (K.adjustedSpace i j g a x ∈ A.parabolicPoints (K.θ i) T ↔
          x ∈ B.parabolicPoints (K.θ j) T) ∧
        (K.adjustedSpace i j g a x ∈ A.leviPoints (K.θ i) T ↔
          x ∈ B.leviPoints (K.θ j) T)) ∧
    (∀ i j (A : LeviSpace (K.θ i)) (B : K.Pair j),
      K.SamePairClass i j A.toParabolicPair B → Nonempty (B.Origin (K.θ j))) ∧
    (∀ i (A : LeviSpace (K.θ i)), ∃ (L : KLeviSpace K) (hi : i ∈ L.support),
      L.part ⟨i, hi⟩ = A) ∧
    ∀ (L : KLeviSpace K) (i : L.support),
      K.pairSupport i.val (L.part i).toParabolicPair = L.support

end Langlands.Endoscopy.MW
