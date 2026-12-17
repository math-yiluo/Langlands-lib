import Langlands.Ngo.PrincipalAction
import Langlands.Ngo.PrincipalConstructionProof
import Langlands.Ngo.PrincipalHeightProof
import Langlands.Algebra.GradedSl2SplittingProof
import Langlands.Algebra.GradedSl2SemisimplicityProof

/-! # The bounded graded principal action of a split pinning -/

noncomputable section

universe u v w z

namespace Langlands.Algebra.IsGradedSl2

/-- Raising by more than the width of the support kills the whole space. -/
theorem pow_raise_eq_zero {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {A : ℤ → Submodule k V} {E F : Module.End k V} {d : ℕ} (h : IsGradedSl2 A E F d) :
    E ^ (2 * d + 1) = 0 := by
  rw [← LinearMap.ker_eq_top, ← top_le_iff, ← h.total]
  refine iSup_le fun n => ?_
  by_cases hn : d < n.natAbs
  · rw [h.bounded n hn]
    exact bot_le
  intro x hx
  have hm := h.pow_raise_mem hx (2 * d + 1)
  rwa [h.bounded _ (by omega), Submodule.mem_bot] at hm

end Langlands.Algebra.IsGradedSl2

namespace Langlands.Ngo

variable {ι : Type v} {X : Type w} {Y : Type z} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} [Finite ι]

/-- Opposite roots turn the maximum positive height into an absolute bound. -/
theorem natAbs_height_add_one_le_coxeterBound (b : P.Base) (i : ι) :
    (b.height i).natAbs + 1 ≤ coxeterBound b := by
  let := P.indexNeg
  have bound (j : ι) : (b.height j + 1).toNat ≤ coxeterBound b := by
    let := Fintype.ofFinite ι
    unfold coxeterBound
    exact Finset.le_sup (f := fun a => (b.height a + 1).toNat) (Finset.mem_univ j)
  have hp := bound i
  have hn := bound (-i)
  rw [b.height_reflectionPerm_self] at hn
  omega

/-- The weaker characteristic hypothesis for the construction, including the torus case. -/
theorem GoodCharacteristic.isEmpty_or_two_ne_zero {k : Type u} [Field k] {b : P.Base}
    (hc : GoodCharacteristic k b) : IsEmpty ι ∨ (2 : k) ≠ 0 := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact .inl h
  obtain ⟨i⟩ := h
  have hb := natAbs_height_add_one_le_coxeterBound b i
  right
  simpa using Algebra.IsGradedSl2.cast_ne_zero (d := coxeterBound b) hc
    (show 0 < (2 : ℕ) by decide) (by omega)

/-- The characteristic bound for the graded action with radius `coxeterBound b - 1`. -/
theorem GoodCharacteristic.sl2_bound {k : Type u} [Field k] {b : P.Base}
    (hc : GoodCharacteristic k b) : ringChar k = 0 ∨ 2 * (coxeterBound b - 1) < ringChar k :=
  hc.imp_right fun h => by omega

end Langlands.Ngo

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Ngo

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

/-- There are no root lines in a degree outside the Coxeter bound. -/
theorem principalGrade_eq_bot_of_lt_natAbs (n : ℤ) (hn : coxeterBound p.base - 1 < n.natAbs) :
    principalGrade p n = ⊥ := by
  rw [principalGrade, ite_eq_right (show n ≠ 0 by omega)]
  apply bot_unique
  refine iSup₂_le fun i hi => ?_
  have := natAbs_height_add_one_le_coxeterBound p.base i
  omega

/-- When a homogeneous lowering entry exists, the chosen one satisfies both requirements. -/
theorem principalMinus_spec_of_exists
    (h : ∃ f ∈ principalGrade p (-1), IsPrincipalTriple p (principalH p) f) :
    principalMinus p ∈ principalGrade p (-1) ∧
      IsPrincipalTriple p (principalH p) (principalMinus p) := by
  rw [principalMinus, dite_eq_left h]
  exact h.choose_spec

/-- The homogeneous principal triple acts by a bounded graded pair on the whole Lie algebra. -/
theorem isGradedSl2_of_principalTriple {f : Additive (lieKernel G k)}
    (hf : f ∈ principalGrade p (-1))
    (ht : IsPrincipalTriple p (principalH p) f)
    (hh : ∀ (n : ℤ) (x : Additive (lieKernel G k)), x ∈ principalGrade p n →
      ⁅principalH p, x⁆ = (2 * (n : k)) • x) :
    Algebra.IsGradedSl2 (principalGrade p) (LieAlgebra.ad k _ (principalPlus p))
      (LieAlgebra.ad k _ f) (coxeterBound p.base - 1) := by
  obtain ⟨htop, hind, hbr, he, _⟩ := principalHeight k G p
  refine ⟨htop, hind, principalGrade_eq_bot_of_lt_natAbs p, ?_, ?_, ?_⟩
  · intro n x hx
    rw [add_comm]
    exact hbr _ _ _ _ he hx
  · intro n x hx
    rw [sub_eq_add_neg, add_comm]
    exact hbr _ _ _ _ hf hx
  · intro n x hx
    change ⁅principalPlus p, ⁅f, x⁆⁆ - ⁅f, ⁅principalPlus p, x⁆⁆ = _
    rw [← lie_lie, ht.2.2.2.2.1, hh n x hx]

/-- The principal triple, its graded action, nilpotence and stable complements. -/
theorem principalGrading : PrincipalGradingStatement.{u} := by
  intro k _ G _ p hc
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  let : FiniteDimensional k (Additive (lieKernel G k)) := Lie.finiteDimensional_lieKernel G
  obtain ⟨_, hh, hex⟩ := principalConstruction k G p hc.isEmpty_or_two_ne_zero
  obtain ⟨hf, ht⟩ := principalMinus_spec_of_exists p hex
  have graded := isGradedSl2_of_principalTriple p hf ht hh
  exact ⟨ht, hf, graded, graded.pow_raise_eq_zero,
    Algebra.gradedSl2Semisimplicity k _ _ _ _ _ graded hc.sl2_bound⟩

end Langlands.Ngo
