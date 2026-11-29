import Langlands.Correspondence.Laumon.SlopeCalculus

/-!
# An irreducible representation has a single slope

Laumon 1987, (2.1.2.4)–(2.1.2.5), p. 152: an irreducible continuous ℓ-adic representation with a
finite model has a single slope, `s(V) / rank(V)`, and its slope summand is the whole space.
The module states the implication `SlopesExactStatement → IrreducibleSingleSlopeStatement` as
`IrreducibleSingleSlopeReductionStatement` and proves it: the slope summands are stable subspaces
forming an internal direct sum, so irreducibility leaves exactly one nonzero summand.
-/

noncomputable section

universe u₁ u₂ u₃ u₄

namespace Representation.IsIrreducible

variable {k G V ι : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]

/-- The underlying space of an irreducible representation is nonzero. -/
theorem submodule_bot_ne_top (ρ : Representation k G V) [IsIrreducible ρ] :
    (⊥ : Submodule k V) ≠ ⊤ := fun h =>
  (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤) (Subrepresentation.toSubmodule_injective h)

/-- A stable subspace of an irreducible representation is `⊥` or `⊤`. -/
theorem submodule_eq_bot_or_eq_top (ρ : Representation k G V) [IsIrreducible ρ]
    (N : Submodule k V) (hN : ∀ (g : G), ∀ v ∈ N, ρ g v ∈ N) : N = ⊥ ∨ N = ⊤ :=
  (IsSimpleOrder.eq_bot_or_eq_top (⟨N, fun g v hv => hN g v hv⟩ : Subrepresentation ρ)).imp
    (congrArg Subrepresentation.toSubmodule) (congrArg Subrepresentation.toSubmodule)

/-- If an irreducible representation is the internal direct sum of a family of stable subspaces,
then exactly one of them is the whole space and all the others are zero. -/
theorem exists_eq_top_of_isInternal [DecidableEq ι] (ρ : Representation k G V)
    [IsIrreducible ρ] (N : ι → Submodule k V) (hN : DirectSum.IsInternal N)
    (hstab : ∀ (i : ι) (g : G), ∀ v ∈ N i, ρ g v ∈ N i) :
    ∃ i, N i = ⊤ ∧ ∀ j, j ≠ i → N j = ⊥ := by
  have hdich : ∀ i, N i = ⊥ ∨ N i = ⊤ := fun i =>
    submodule_eq_bot_or_eq_top ρ (N i) (hstab i)
  obtain ⟨i, hi⟩ : ∃ i, N i = ⊤ := by
    by_contra hcon
    push Not at hcon
    apply submodule_bot_ne_top ρ
    rw [← hN.submodule_iSup_eq_top]
    exact (iSup_eq_bot.mpr fun i => (hdich i).resolve_right (hcon i)).symm
  refine ⟨i, hi, fun j hj => ?_⟩
  have hdis : Disjoint (N j) (N i) := hN.submodule_iSupIndep.pairwiseDisjoint hj
  rw [hi] at hdis
  exact disjoint_top.mp hdis

end Representation.IsIrreducible

namespace Langlands.Henniart.Laumon

/-- Laumon (2.1.2.4)–(2.1.2.5): slope exactness implies that an irreducible representation has
the single slope `s(V) / rank(V)`, with slope summand the whole space. -/
def IrreducibleSingleSlopeReductionStatement : Prop :=
  SlopesExactStatement.{u₁, u₂, u₃, u₄} → IrreducibleSingleSlopeStatement.{u₁, u₂, u₃, u₄}

theorem irreducibleSingleSlope_of_slopesExact :
    IrreducibleSingleSlopeReductionStatement.{u₁, u₂, u₃, u₄} := by
  intro hSE K _ _ _ _ Ω _ _ _ ℓ _ hℓ H _ _ f hf hP A hcont hfin hirr
  obtain ⟨-, hint, hstab, -⟩ := (hSE K Ω ℓ hℓ H f hf hP).1 A hcont hfin
  obtain ⟨μ₀, htop, hbot⟩ := Representation.IsIrreducible.exists_eq_top_of_isInternal
    A.representation (slopeSummand f A) hint hstab
  have hne : (⊤ : Submodule (PadicAlgCl ℓ) A) ≠ ⊥ :=
    (Representation.IsIrreducible.submodule_bot_ne_top A.representation).symm
  have hrank : (A.rank : ℝ) ≠ 0 := by
    have h0 : A.rank ≠ 0 := by
      intro h
      apply hne
      rw [← Submodule.finrank_eq_zero, finrank_top]
      exact h
    exact_mod_cast h0
  have hswan : ladicSwan f A = μ₀ * A.rank := by
    unfold ladicSwan
    rw [finsum_eq_single _ μ₀ (fun μ hμ => by rw [hbot μ hμ]; simp), htop, finrank_top]
    rfl
  have hμ : ladicSwan f A / A.rank = μ₀ := by
    rw [hswan]
    field_simp
  rw [hμ]
  refine ⟨?_, htop⟩
  ext μ
  simp only [slopeSupport, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hμ'
    exact h (hbot μ hμ')
  · rintro rfl
    rw [htop]
    exact hne

end Langlands.Henniart.Laumon
