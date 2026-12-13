import Langlands.Representation.RealReductive.FaceRayOppositeNilradicalBound
import Langlands.Representation.RealReductive.FaceRaySplitBound
import Langlands.Representation.RealReductive.OppositeParabolicRho
import Langlands.Representation.RealReductive.ParabolicLeviAlgebra
import Langlands.Representation.RealReductive.ParabolicOrbitGeneration
import Langlands.Representation.RealReductive.ZeroGroupHarishChandraModule

/-! # Propagation of a neutral polynomial bound to every source vector -/

noncomputable section

open Langlands.FiniteVectors
open scoped InnerProductSpace TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P₀ : ParabolicPair R)

/-- In an irreducible unitary representation, the neutral degree and
top support bound for a single nonzero source vector extends to every
Harish-Chandra source vector with the same test vector. -/
def FaceRayGlobalPolynomialBoundStatement : Prop :=
  ∀ (hmin : P₀.IsMinimal) {H₀ : P₀.splitPart} (hH₀ : H₀ ∈ P₀.closedPositiveChamber),
    let P := P₀.chamberPointParabolic hmin H₀
    let h := P₀.chamberPointStandardFace hmin hH₀
    ∀ (π : HilbertRepresentation.{v, w} G), π.IsIrreducible → π.IsUnitary →
      IsAdmissibleLC π.action R.maximalCompact →
    let V := harishChandraSpace R π.toFrechet
    let f (x y : V) (g : G) := @inner ℂ π.Space _ x.val (π.action g y.val)
    ∀ (E : ∀ x y, CompatibleFaceExpansion h (f x y)) (x y₀ : V), y₀ ≠ 0 →
      ∀ (d : ℕ) (frequencies : Set P.ComplexDual), frequencies.Finite →
        (E x y₀).face.HasNeutralPolynomialBound Set.univ d frequencies →
        ∀ y, (E x y).face.HasNeutralPolynomialBound Set.univ d frequencies

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
theorem faceRayGlobalPolynomialBound : FaceRayGlobalPolynomialBoundStatement.{u, v, w} P₀ := by
  intro hmin H₀ hH₀ P h π hirr hu ha V f E x y₀ hy₀ d frequencies hfreq hy
  obtain ⟨W, hW, hcompact, hLevi⟩ := faceRayBoundSubmodule hmin hH₀ π hu ha x (E x) d frequencies hfreq
  let D := harishChandraRealDerivative R π.toFrechet
  let X : GKModule.{u, v, w} R :=
    { Space := V
      compactAction := harishChandraKAction R π.toFrechet
      lieAction := harishChandraLieAction R π.toFrechet
      compatible := isGKModule_harishChandra R π.toFrechet }
  have hX : X.IsIrreducible := isIrreducibleGKModule_of_isHarishChandraModuleOf (R := R) (H := π)
    ha hirr (isHarishChandraModuleOf_harishChandra R π.toFrechet)
  have horb : orbitSpan X.compactAction y₀ ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact (hcompact y₀).mp hy k
  have hSplit (U : P.splitPart) (y : V) (hyW : y ∈ W) : D (P.splitLieMap U) y ∈ W :=
    (hW _).mpr (faceRaySplitBound hmin hH₀ π x (E x) d frequencies y U ((hW y).mp hyW)).1
  have hNil (Z : R.lieAlgebra) (hZ : (Z : 𝔸) ∈ P.oppositeNilradical) (y : V) : D Z y ∈ W := by
    let I := Set.range fun p : R.maximalCompact × P.zeroLeviSubgroup =>
      (p.1, p.2, (1 : R.maximalCompact))
    let C := E x (D Z y)
    have hzero := (C.hasNeutralPolynomialBound_iff_groupedRayBound I 0 Set.finite_empty).mp
      (faceRayOppositeNilradicalBound P₀ hmin hH₀ π hu ha E x y Z hZ)
    apply (hW _).mpr ((C.hasNeutralPolynomialBound_iff_groupedRayBound I d hfreq).mpr ?_)
    intro H hH ζ hζ k _ a ha'
    apply hzero H hH ζ hζ k _ a ha'
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · exact Or.inl hk
  have hStable (Z : R.lieAlgebra) (y : X.Space) (hZ : (Z : 𝔸) ∈ P.opposite.parabolicSubalgebra)
      (hyW : y ∈ W) : X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Z) y ∈ W := by
    rw [P.opposite.parabolicSubalgebra_eq, P.opposite_nilradical] at hZ
    change (Z : 𝔸) ∈ P.leviLie ⊔ P.oppositeNilradical at hZ
    obtain ⟨A, hA, N, hN, hsum⟩ := Submodule.mem_sup.mp hZ
    let L : P.leviLieSubalgebra := ⟨A, hA⟩
    let ZN := Z - P.leviInclusion L
    have hZN : (ZN : 𝔸) = N := by
      change (Z : 𝔸) - A = N
      rw [← hsum]
      abel
    let U := P.leviSplitProjection L
    let Y := P.leviZeroProjection zeroLeviLieAlgebra L
    have hdecomp : Z = P.splitLieMap U + P.zeroLeviLieMap zeroLeviLieAlgebra Y + ZN := by
      apply Subtype.ext
      change (Z : 𝔸) = P.splitProj A + (A - P.splitProj A) + ((Z : 𝔸) - A)
      abel
    change harishChandraLieAction R π.toFrechet ((1 : ℂ) ⊗ₜ[ℝ] Z) y ∈ W
    rw [harishChandraLieAction_tmul, one_smul]
    change D Z y ∈ W
    rw [hdecomp, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
    exact W.add_mem (W.add_mem (hSplit U y hyW) (hLevi Y y hyW)) (hNil ZN (hZN.symm ▸ hN) y)
  have htop : W = ⊤ := parabolicOrbitGeneration P.opposite X hX y₀ hy₀ W horb hStable
  exact fun y => (hcompact y).mpr fun k => htop.symm ▸ Submodule.mem_top

end Langlands.RealReductive.CoefficientExpansion
