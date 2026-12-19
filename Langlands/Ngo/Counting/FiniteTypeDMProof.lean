import Langlands.Ngo.Counting.FiniteTypeDM
import Langlands.Ngo.Counting.DMComparisonProof
import Langlands.Ngo.Counting.FiniteTypeTraceProof
import Langlands.Ngo.Counting.FiniteTypeLatticeProof

/-! # Twisted stack counts from the coarse comparison and localized traces -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.GroupTheory Langlands.GroupoidCardinality
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Stacks

universe u v

/-- In a positive degree with finite coarse twists, the stack mass with all inner
automorphisms equals the normalized coarse mass for every invariant character in
characteristic zero. -/
private theorem stackMass_eq (hC : DMComparisonStatement.{u,v})
    {k : Type u} [Field k] [Finite k] {D : StackDiagram k} (hD : IsDMWithQuasiCompactDiagonal k D)
    {G : CommGroupScheme (Spec (.of k))} [LocallyOfFiniteType G.X.hom]
    {X : Over (Spec (.of k))} {a : SchemeAction G.toGrp X}
    {π : isoClasses D ⟶ (AlgebraicSpace.schemeYoneda _).obj X}
    (hπ : IsCoarseSpace (A := (AlgebraicSpace.schemeToSpace _).obj X) π)
    (A : GeometricStackAction k D G a π) {n : ℕ} (hn : 0 < n)
    (hf : IsFinite (DegreeTwists k G a n)) (h : IsFinite (A.Twists n))
    (K : Type v) [Field K] [CharZero K] (χ : geometricPoints k G →* Kˣ)
    (hχ : ∀ p, χ (geometricFrobeniusOnPoints k G.toGrp p) = χ p) :
    A.degreeMass χ hχ n h = degreeMass k G a χ hχ n hf := by
  obtain ⟨_, hw⟩ := hC k D hD G X a π hπ A n hn hf
  unfold GeometricStackAction.degreeMass degreeMass
  rw [hw K χ hχ]

/-- Finiteness of the stack twist groupoids follows from finiteness on the coarse scheme. -/
private theorem stackFinite (hC : DMComparisonStatement.{u,v})
    {k : Type u} [Field k] [Finite k] {D : StackDiagram k} (hD : IsDMWithQuasiCompactDiagonal k D)
    {G : CommGroupScheme (Spec (.of k))}
    {X : Over (Spec (.of k))} {a : SchemeAction G.toGrp X}
    {π : isoClasses D ⟶ (AlgebraicSpace.schemeYoneda _).obj X}
    (hπ : IsCoarseSpace (A := (AlgebraicSpace.schemeToSpace _).obj X) π)
    (A : GeometricStackAction k D G a π)
    (hf : ∀ n : ℕ, 0 < n → IsFinite (DegreeTwists k G a n)) :
    ∀ n : ℕ, 0 < n → IsFinite (A.Twists n) :=
  fun n hn => (hC k D hD G X a π hπ A n hn (hf n hn)).fst

/-- `FiniteTypeDMStatement` from the coarse comparison and the two localized trace formulas. -/
theorem finiteTypeDM_of_traces (hC₀ : DMComparisonStatement.{u,0})
    (hC : DMComparisonStatement.{u,v}) (hT : FiniteTypeTraceStatement.{u})
    (hL : FiniteTypeLatticeStatement.{u,v}) : FiniteTypeDMStatement.{u,v} := by
  intro ℓ _ k _ _ _ _ _ _ E hS hLoc D hD G _ X _ a π hπ A
  refine ⟨?_, ?_⟩
  · intro _ _
    obtain ⟨hf, hκ⟩ := (hT ℓ k E hS hLoc G X (a := a)).1
    refine ⟨stackFinite hC₀ hD hπ A hf, fun κ hκc => ?_⟩
    obtain ⟨F, hF, htr⟩ := hκ κ hκc
    refine ⟨F, hF, fun n hn => ?_⟩
    rw [stackMass_eq hC₀ hD hπ A hn (hf n hn) _ (PadicAlgCl ℓ) _ hκc]
    exact htr n hn
  · intro _ L Q _ _ q hq Y _ _ r hst hr
    obtain ⟨b, hf, hb, hχ⟩ := hL ℓ k E hS hLoc G Q L q hq X Y a r hst hr
    refine ⟨b, stackFinite hC hD hπ A hf, hb, fun K _ eK χ hχσ hχL => ?_⟩
    obtain ⟨ξ, hξσ, hξ, F, hF, htr⟩ := hχ.1 K eK χ hχσ hχL
    refine ⟨ξ, hξσ, hξ, F, hF, fun n hn => ?_⟩
    have : CharZero K := eK.symm.toRingHom.charZero
    rw [stackMass_eq hC hD hπ A hn (hf n hn) _ K χ hχσ]
    exact htr n hn

/-- The twisted stack counts of Ngô §8.1 on a Deligne–Mumford stack with a coarse scheme,
from the Library proofs of the coarse comparison and the two localized trace formulas. -/
theorem finiteTypeDM : FiniteTypeDMStatement.{u,v} :=
  finiteTypeDM_of_traces dmComparison dmComparison finiteTypeTrace finiteTypeLattice

end Langlands.Ngo.Counting
