import Langlands.Representation.Unitary.CompactGroupFiniteType
import Langlands.Representation.Unitary.DiscretePartHilbertSum
import Langlands.Representation.Unitary.IrreducibleIntertwining
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.RepresentationTheory.Irreducible

/-! # Hilbert bases from compact irreducible summands -/

noncomputable section

open MeasureTheory Set Submodule
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : Type*} {J : ι → Type*} [∀ i, Fintype (J i)]

private theorem orthonormal_subspaceBasis (P : ι → Submodule ℂ E)
    (horth : Pairwise (fun i j => P i ⟂ P j)) (b : ∀ i, OrthonormalBasis (J i) ℂ (P i)) :
    Orthonormal ℂ (fun a : Sigma J => (b a.1 a.2 : E)) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i, a⟩ ⟨j, c⟩
  by_cases hij : i = j
  · subst j
    simpa only [Sigma.mk.injEq, true_and, heq_eq_eq, Submodule.coe_inner] using
      orthonormal_iff_ite.mp (b i).orthonormal a c
  · have hne : (⟨i, a⟩ : Sigma J) ≠ ⟨j, c⟩ := fun h => hij (congrArg Sigma.fst h)
    rw [ite_eq_right hne]
    exact (horth hij).inner_eq (b i a).2 (b j c).2

variable [CompleteSpace E]

/-- The basis vectors of a family of orthogonal subspaces of dense sum, taken
together, form a Hilbert basis. -/
def hilbertBasisOfOrthogonalSubspaces (P : ι → Submodule ℂ E)
    (horth : Pairwise (fun i j => P i ⟂ P j)) (hspan : (⨆ i, P i).topologicalClosure = ⊤)
    (b : ∀ i, OrthonormalBasis (J i) ℂ (P i)) : HilbertBasis (Sigma J) ℂ E := by
  refine HilbertBasis.mk (orthonormal_subspaceBasis P horth b) ?_
  rw [← hspan]
  apply Submodule.topologicalClosure_mono
  refine iSup_le fun i x hx => ?_
  let S := Submodule.span ℂ (range (fun a : Sigma J => (b a.1 a.2 : E)))
  change x ∈ S
  have h := congrArg Subtype.val ((b i).sum_repr' ⟨x, hx⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h
  rw [← h]
  exact S.sum_mem fun a _ => S.smul_mem _ (Submodule.subset_span ⟨⟨i, a⟩, rfl⟩)

@[simp]
theorem hilbertBasisOfOrthogonalSubspaces_apply (P : ι → Submodule ℂ E)
    (horth : Pairwise (fun i j => P i ⟂ P j)) (hspan : (⨆ i, P i).topologicalClosure = ⊤)
    (b : ∀ i, OrthonormalBasis (J i) ℂ (P i)) (a : Sigma J) :
    hilbertBasisOfOrthogonalSubspaces P horth hspan b a = (b a.1 a.2 : E) := by
  unfold hilbertBasisOfOrthogonalSubspaces
  rw [HilbertBasis.coe_mk]

section Compact

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (ρ : Representation ℂ K E) (hρ : ∀ k x, ‖ρ k x‖ = ‖x‖)
  (hcont : ∀ x, Continuous (fun k => ρ k x))

include hρ hcont in
private theorem exists_finiteDimensional_invariant_le {P : Submodule ℂ E}
    (hPc : IsClosed (P : Set E)) (hP0 : P ≠ ⊥) (hP : ∀ k, ∀ x ∈ P, ρ k x ∈ P) :
    ∃ V ≤ P, V ≠ ⊥ ∧ FiniteDimensional ℂ V ∧ ∀ k, ∀ x ∈ V, ρ k x ∈ V := by
  have : CompleteSpace P := hPc.completeSpace_coe
  have : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hP0
  let ρP : Representation ℂ K P := (⟨P, fun k _ hx => hP k _ hx⟩ : Subrepresentation ρ).toRepresentation
  have hn (k : K) (x : P) : ‖ρP k x‖ = ‖x‖ := hρ k x
  let πP := boundedAction ρP hn
  have hco (x : P) : Continuous (fun k => πP k x) := (hcont x).subtype_mk _
  obtain ⟨V, hV0, hVf, hVi⟩ := Langlands.CompactUnitary.exists_finiteDimensional_invariant πP
    (fun k x y => inner_map_map_of_norm hn k x y) hco
  let := hVf
  refine ⟨V.map P.subtype, Submodule.map_subtype_le _ _, fun hz => hV0 ?_, inferInstance, ?_⟩
  · apply Submodule.map_injective_of_injective P.subtype_injective
    simpa only [Submodule.map_bot] using hz
  · rintro k _ ⟨x, hx, rfl⟩
    exact ⟨πP k x, hVi k x hx, rfl⟩

include hρ hcont in
/-- For a compact group every irreducible closed invariant subspace is finite-dimensional. -/
theorem finiteDimensional_isIrreducibleSubrepresentation {P : Submodule ℂ E}
    (hP : IsIrreducibleSubrepresentation ρ P) : FiniteDimensional ℂ P := by
  obtain ⟨V, hVP, hV0, hVf, hVi⟩ := exists_finiteDimensional_invariant_le ρ hρ hcont
    hP.1 hP.2.1 hP.2.2.1
  let := hVf
  rwa [(hP.2.2.2 V hVP V.closed_of_finiteDimensional hVi).resolve_left hV0] at hVf

include hρ hcont in
/-- The discrete part of a compact unitary representation is the whole space. -/
theorem discretePart_eq_top_of_compact : discretePart ρ = ⊤ := by
  classical
  let P := discretePart ρ
  have : CompleteSpace P := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  change P = ⊤
  rw [← Submodule.orthogonal_eq_bot_iff]
  by_contra hW
  have hWi := orthogonal_invariant hρ (discretePart_invariant ρ hρ)
  obtain ⟨V, hVW, hV0, hVf, hVi⟩ := exists_finiteDimensional_invariant_le ρ hρ hcont
    P.isClosed_orthogonal hW hWi
  let := hVf
  have hex : ∃ n, ∃ U : Submodule ℂ E, U ≤ V ∧ U ≠ ⊥ ∧
      (∀ k, ∀ x ∈ U, ρ k x ∈ U) ∧ Module.finrank ℂ U = n :=
    ⟨_, V, le_rfl, hV0, hVi, rfl⟩
  obtain ⟨U, hUV, hU0, hUi, hUn⟩ := Nat.find_spec hex
  let : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le hUV
  have hU : IsIrreducibleSubrepresentation ρ U := by
    refine ⟨U.closed_of_finiteDimensional, hU0, hUi, fun T hTU _ hTi => ?_⟩
    by_cases hz : T = ⊥
    · exact Or.inl hz
    right
    by_contra hne
    have hlt : Module.finrank ℂ T < Nat.find hex := by
      rw [← hUn]
      exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hTU hne)
    exact Nat.find_min hex hlt ⟨T, hTU.trans hUV, hz, hTi, rfl⟩
  have hle : U ≤ P ⊓ Pᗮ := le_inf (le_discretePart ρ hU) (hUV.trans hVW)
  exact hU0 (le_bot_iff.mp (P.inf_orthogonal_eq_bot ▸ hle))

include hρ hcont in
/-- A compact unitary representation is the Hilbert sum of an orthogonal family
of finite-dimensional irreducible invariant subspaces. -/
theorem exists_orthogonal_irreducible_family_of_compact :
    ∃ A : Set (Submodule ℂ E),
      (∀ P ∈ A, IsIrreducibleSubrepresentation ρ P ∧ FiniteDimensional ℂ P) ∧
      A.Pairwise (fun P Q => P ⟂ Q) ∧ (sSup A).topologicalClosure = ⊤ := by
  obtain ⟨A, hA, horth, hspan⟩ := exists_orthogonal_irreducible_family ρ hρ
  exact ⟨A, fun P hP => ⟨hA P hP, finiteDimensional_isIrreducibleSubrepresentation ρ hρ hcont
    (hA P hP)⟩, horth, hspan.trans (discretePart_eq_top_of_compact ρ hρ hcont)⟩

end Compact

omit [CompleteSpace E] in
/-- The restriction to a finite-dimensional irreducible closed invariant
subspace is algebraically irreducible. -/
theorem isIrreducible_restrict_of_finiteDimensional {K : Type*} [Group K]
    {ρ : Representation ℂ K E} {P : Submodule ℂ E} [FiniteDimensional ℂ P]
    (hP : IsIrreducibleSubrepresentation ρ P) :
    (⟨P, fun k _ hx => hP.2.2.1 k _ hx⟩ : Subrepresentation ρ).toRepresentation.IsIrreducible := by
  let ρP := (⟨P, fun k _ hx => hP.2.2.1 k _ hx⟩ : Subrepresentation ρ).toRepresentation
  have : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hP.2.1
  have : Nontrivial (Subrepresentation ρP) := by
    refine ⟨⟨⊥, ⊤, fun h => ?_⟩⟩
    exact (bot_ne_top : (⊥ : Submodule ℂ P) ≠ ⊤) (congrArg Subrepresentation.toSubmodule h)
  change IsSimpleOrder (Subrepresentation ρP)
  refine ⟨fun V => ?_⟩
  let R (k : K) : P →L[ℂ] P := (ρP k).toContinuousLinearMap
  have hV := eq_bot_or_eq_top_of_isIrreducibleSubrepresentation ρ hP R (fun _ _ => rfl)
    V.toSubmodule V.toSubmodule.closed_of_finiteDimensional (fun k x hx => V.apply_mem_toSubmodule k hx)
  rcases hV with h | h
  · exact Or.inl (Subrepresentation.toSubmodule_injective
      (show V.toSubmodule = (⊥ : Subrepresentation ρP).toSubmodule from h))
  · exact Or.inr (Subrepresentation.toSubmodule_injective
      (show V.toSubmodule = (⊤ : Subrepresentation ρP).toSubmodule from h))

end Langlands.Analysis
