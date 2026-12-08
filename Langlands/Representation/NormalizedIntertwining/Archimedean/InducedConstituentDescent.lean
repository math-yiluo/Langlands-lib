import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedConstituentCoordinate

/-! # Preserving constituents through successive coefficient quotients -/

set_option autoImplicit false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear
open BlockInductionSubquotient ConstituentCompression
open HarishChandraPair (coefficientIntertwiners mem_coefficientIntertwiners)
open scoped Matrix TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}
  {J : Type*} [AddCommGroup J] [Module ℂ J]
  {σ : Representation ℂ (Matrix.unitaryGroup (Fin N) F) J}
  {τ : (ℂ ⊗[ℝ] Matrix (Fin N) (Fin N) F) →ₗ⁅ℂ⁆ Module.End ℂ J}
  {s : Fin B.length → ℂ}

/-- The given compact and Lie actions form a constituent of the indicated induction. -/
abbrev IsInducedGKConstituent (A : Blocks F B) (s : Fin B.length → ℂ)
    (σ : Representation ℂ (Matrix.unitaryGroup (Fin N) F) J)
    (τ : (ℂ ⊗[ℝ] Matrix (Fin N) (Fin N) F) →ₗ⁅ℂ⁆ Module.End ℂ J) : Prop :=
  IsGKConstituent (inducedRep A s) (inducedLie A s) σ τ

private def replaceOn (A b : Blocks F B) (u : Finset (Fin B.length)) : Blocks F B :=
  fun i => if i ∈ u then b i else A i

private theorem replaceOn_empty (A b : Blocks F B) : replaceOn A b ∅ = A := by
  funext i
  simp [replaceOn]

private theorem replaceOn_univ (A b : Blocks F B) : replaceOn A b Finset.univ = b := by
  funext i
  simp [replaceOn]

private theorem replaceOn_insert (A b : Blocks F B) (j : Fin B.length)
    (u : Finset (Fin B.length)) :
    replaceOn A b (insert j u) = Function.update (replaceOn A b u) j (b j) := by
  funext i
  by_cases h : i = j
  · subst i
    simp [replaceOn]
  · simp [replaceOn, h]

/-- Constituents pull back along a family of surjective coefficient intertwiners. -/
theorem inducedGKConstituent_of_blockSurjections (hkernel : BlockInductionKernelFor F)
    {A b : Blocks F B}
    (a : ∀ i, coefficientIntertwiners (A i).gkRep (A i).gkLie (b i).gkRep (b i).gkLie)
    (ha : ∀ i, Function.Surjective (a i).val)
    (hb : IsInducedGKConstituent b s σ τ) : IsInducedGKConstituent A s σ τ := by
  suffices h : ∀ u, IsInducedGKConstituent (replaceOn A b u) s σ τ →
      IsInducedGKConstituent A s σ τ by
    exact h Finset.univ (by simpa only [replaceOn_univ] using hb)
  intro u
  induction u using Finset.induction_on with
  | empty =>
    rw [replaceOn_empty]
    exact id
  | @insert j u hj ih =>
    rw [replaceOn_insert]
    intro h
    exact ih (inducedGKConstituent_of_coefficientSurjection hkernel (ite_eq_right hj) (a j) (ha j) h)

private theorem inducedGKConstituent_update_of_no_cover
    (hkernel : BlockInductionKernelFor F) (hquotient : BlockInductionQuotientFor F)
    {T : Blocks F B} {j : Fin B.length} {d b : Block F (B.size j)} (hd : T j = d)
    (a : coefficientIntertwiners d.gkRep d.gkLie b.gkRep b.gkLie)
    (ha : Function.Surjective a.val)
    (h₁ : WellFoundedLT (GKStableSubspaces d.gkRep d.gkLie))
    (h₂ : WellFoundedGT (GKStableSubspaces d.gkRep d.gkLie))
    (hJ : IsIrreducibleGKModule σ τ)
    (hcover : ∀ (U W : GKStableSubspaces d.gkRep d.gkLie),
      W.val ≤ LinearMap.ker a.val → U ⋖ W →
      ∃ (c : Block F (B.size j))
        (p : coefficientIntertwiners c.gkRep c.gkLie
          (subquotientRep d.gkRep W.prop.1 U.prop.1) (subquotientLie d.gkLie W.prop.2 U.prop.2)),
        Function.Surjective p.val ∧
          ¬ IsInducedGKConstituent (Function.update T j c) s σ τ)
    (h : IsInducedGKConstituent T s σ τ) :
    IsInducedGKConstituent (Function.update T j b) s σ τ := by
  subst d
  rcases inducedGKConstituent_update_or_cover hkernel hquotient a ha h₁ h₂ hJ h with h | h
  · exact h
  · obtain ⟨U, W, hle, hUW, hh⟩ := h
    obtain ⟨c, p, hp, hbad⟩ := hcover U W hle hUW
    exact (hbad (hh c p hp)).elim

private theorem exists_identity_coefficient {n : ℕ} (d : Block F n) :
    ∃ p : coefficientIntertwiners d.gkRep d.gkLie d.gkRep d.gkLie, Function.Surjective p.val :=
  ⟨⟨LinearMap.id, mem_coefficientIntertwiners.mpr ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩,
    fun x => ⟨x, rfl⟩⟩

/-- A constituent survives all the coefficient quotients if each cover in a
coefficient kernel is covered by a coefficient that excludes the constituent
when used in place of that single original coefficient. -/
theorem inducedGKConstituent_of_cover_exclusion
    (hkernel : BlockInductionKernelFor F) (hquotient : BlockInductionQuotientFor F)
    {A b : Blocks F B}
    (a : ∀ i, coefficientIntertwiners (A i).gkRep (A i).gkLie (b i).gkRep (b i).gkLie)
    (ha : ∀ i, Function.Surjective (a i).val)
    (h₁ : ∀ i, WellFoundedLT (GKStableSubspaces (A i).gkRep (A i).gkLie))
    (h₂ : ∀ i, WellFoundedGT (GKStableSubspaces (A i).gkRep (A i).gkLie))
    (hJ : IsIrreducibleGKModule σ τ)
    (hcover : ∀ (j : Fin B.length) (U W : GKStableSubspaces (A j).gkRep (A j).gkLie),
      W.val ≤ LinearMap.ker (a j).val → U ⋖ W →
      ∃ (c : Block F (B.size j))
        (p : coefficientIntertwiners c.gkRep c.gkLie
          (subquotientRep (A j).gkRep W.prop.1 U.prop.1)
          (subquotientLie (A j).gkLie W.prop.2 U.prop.2)),
        Function.Surjective p.val ∧
          ¬ IsInducedGKConstituent (Function.update A j c) s σ τ)
    (hA : IsInducedGKConstituent A s σ τ) : IsInducedGKConstituent b s σ τ := by
  suffices h : ∀ u, IsInducedGKConstituent (replaceOn A b u) s σ τ by
    simpa only [replaceOn_univ] using h Finset.univ
  intro u
  induction u using Finset.induction_on with
  | empty =>
    simpa only [replaceOn_empty] using hA
  | @insert j u hj ih =>
    rw [replaceOn_insert]
    refine inducedGKConstituent_update_of_no_cover hkernel hquotient (ite_eq_right hj)
      (a j) (ha j) (h₁ j) (h₂ j) hJ ?_ ih
    intro U W hle hUW
    obtain ⟨c, p, hp, hbad⟩ := hcover j U W hle hUW
    refine ⟨c, p, hp, fun h => hbad ?_⟩
    let M := Function.update A j c
    let Q := Function.update (replaceOn A b u) j c
    have hmaps (i) : ∃ q : coefficientIntertwiners (M i).gkRep (M i).gkLie
        (Q i).gkRep (Q i).gkLie, Function.Surjective q.val := by
      let S (d e : Block F (B.size i)) : Prop :=
        ∃ q : coefficientIntertwiners d.gkRep d.gkLie e.gkRep e.gkLie, Function.Surjective q.val
      change S (M i) (Q i)
      by_cases hi : i = j
      · subst i
        simp only [M, Q, Function.update_self]
        exact exists_identity_coefficient c
      · simp only [M, Q, Function.update_of_ne hi, replaceOn]
        by_cases hiu : i ∈ u
        · rw [ite_eq_left hiu]
          exact ⟨a i, ha i⟩
        · rw [ite_eq_right hiu]
          exact exists_identity_coefficient (A i)
    choose q hq using hmaps
    exact inducedGKConstituent_of_blockSurjections hkernel q hq h

end Langlands.NormalizedIntertwining.Archimedean
