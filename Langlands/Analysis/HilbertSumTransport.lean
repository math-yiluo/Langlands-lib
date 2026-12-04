import Mathlib.Analysis.InnerProductSpace.l2Space
import Langlands.Representation.Unitary.DiscretePart

/-! # Transport of irreducible subrepresentations and Hilbert sums along isometries

For a linear isometric equivalence `e : X ≃ₗᵢ[ℂ] Y` of complex inner product spaces:

* if `e` intertwines representations `ρ` on `X` and `σ` on `Y`, the image of an irreducible closed
  invariant subspace of `ρ` is an irreducible closed invariant subspace of `σ`
  (`IsIrreducibleSubrepresentation.map_linearIsometryEquiv`);
* an irreducible closed invariant subspace of the restriction of a representation to a closed
  invariant subspace is one of the representation itself
  (`IsIrreducibleSubrepresentation.map_subtype`);
* the images of the summands of an internal Hilbert sum of closed subspaces of `X` form an internal
  Hilbert sum of `Y` (`isHilbertSum_map_linearIsometryEquiv`).

The closure of the sum of the summands of an internal Hilbert sum is the whole space
(`top_le_topologicalClosure_iSup_of_isHilbertSum`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Analysis

universe uH uX uY uι

variable {X : Type uX} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {Y : Type uY} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- The image of an irreducible closed invariant subspace under a linear isometric equivalence
intertwining two representations is an irreducible closed invariant subspace. -/
theorem IsIrreducibleSubrepresentation.map_linearIsometryEquiv {H : Type uH} [Group H]
    {ρ : Representation ℂ H X} {σ : Representation ℂ H Y} (e : X ≃ₗᵢ[ℂ] Y)
    (he : ∀ (h : H) (x : X), e (ρ h x) = σ h (e x)) {V : Submodule ℂ X}
    (hV : IsIrreducibleSubrepresentation ρ V) :
    IsIrreducibleSubrepresentation σ (V.map (e.toLinearEquiv : X →ₗ[ℂ] Y)) := by
  obtain ⟨hcl, hne, hinv, hirr⟩ := hV
  have hsymm : ∀ (h : H) (y : Y), e.symm (σ h y) = ρ h (e.symm y) := by
    intro h y
    apply e.injective
    rw [LinearIsometryEquiv.apply_symm_apply, he, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Submodule.map_coe]
    exact e.toHomeomorph.isClosedMap _ hcl
  · intro h
    apply hne
    rw [eq_bot_iff]
    intro x hx
    have hex : (e.toLinearEquiv : X →ₗ[ℂ] Y) x ∈ V.map (e.toLinearEquiv : X →ₗ[ℂ] Y) :=
      Submodule.mem_map_of_mem hx
    rw [h, Submodule.mem_bot] at hex
    rw [Submodule.mem_bot]
    have hex' : e x = 0 := hex
    exact (LinearIsometryEquiv.map_eq_zero_iff e).1 hex'
  · intro h y hy
    rw [Submodule.mem_map_equiv] at hy ⊢
    change e.symm (σ h y) ∈ V
    rw [hsymm]
    exact hinv h _ hy
  · intro W hW hWcl hWinv
    let W' : Submodule ℂ X := W.comap (e.toLinearEquiv : X →ₗ[ℂ] Y)
    have hmemW' : ∀ x : X, x ∈ W' ↔ e x ∈ W := fun x => Iff.rfl
    have hW'V : W' ≤ V := by
      intro x hx
      have hx' := hW ((hmemW' x).1 hx)
      rw [Submodule.mem_map_equiv] at hx'
      have : e.symm (e x) ∈ V := hx'
      rwa [LinearIsometryEquiv.symm_apply_apply] at this
    have hW'cl : IsClosed (W' : Set X) := by
      rw [Submodule.comap_coe]
      exact hWcl.preimage e.continuous
    have hW'inv : ∀ (h : H), ∀ x ∈ W', ρ h x ∈ W' := by
      intro h x hx
      rw [hmemW', he]
      exact hWinv h _ ((hmemW' x).1 hx)
    rcases hirr W' hW'V hW'cl hW'inv with h0 | h1
    · left
      rw [eq_bot_iff]
      intro y hy
      have hy' : e.symm y ∈ W' := by
        rw [hmemW', LinearIsometryEquiv.apply_symm_apply]
        exact hy
      rw [h0, Submodule.mem_bot] at hy'
      rw [Submodule.mem_bot]
      have := congrArg e hy'
      rwa [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.map_zero] at this
    · right
      apply le_antisymm hW
      intro y hy
      rw [Submodule.mem_map_equiv] at hy
      have hy' : e.symm y ∈ W' := by
        rw [h1]
        exact hy
      rw [hmemW', LinearIsometryEquiv.apply_symm_apply] at hy'
      exact hy'

/-- An irreducible closed invariant subspace of the restriction of a representation to a closed
invariant subspace `S` is an irreducible closed invariant subspace of the representation. -/
theorem IsIrreducibleSubrepresentation.map_subtype {H : Type uH} [Group H]
    {ρ : Representation ℂ H X} (S : Submodule ℂ X) (hS : IsClosed (S : Set X))
    {σ : Representation ℂ H S} (hσ : ∀ (h : H) (x : S), (σ h x : X) = ρ h x)
    {P : Submodule ℂ S} (hP : IsIrreducibleSubrepresentation σ P) :
    IsIrreducibleSubrepresentation ρ (P.map S.subtype) := by
  obtain ⟨hcl, hne, hinv, hirr⟩ := hP
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Submodule.map_coe]
    exact hS.isClosedEmbedding_subtypeVal.isClosedMap _ hcl
  · intro h
    apply hne
    rw [eq_bot_iff]
    intro y hy
    have hy' : (y : X) ∈ P.map S.subtype := Submodule.mem_map_of_mem hy
    rw [h, Submodule.mem_bot] at hy'
    rw [Submodule.mem_bot]
    exact Subtype.ext hy'
  · intro h x hx
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨σ h y, hinv h y hy, ?_⟩
    exact hσ h y
  · intro W hW hWcl hWinv
    let W' : Submodule ℂ S := W.comap S.subtype
    have hW'P : W' ≤ P := by
      intro y hy
      obtain ⟨y', hy', hyy'⟩ := hW hy
      have : y' = y := Subtype.ext hyy'
      exact this ▸ hy'
    have hW'cl : IsClosed (W' : Set S) := by
      rw [Submodule.comap_coe]
      exact hWcl.preimage continuous_subtype_val
    have hW'inv : ∀ (h : H), ∀ y ∈ W', σ h y ∈ W' := by
      intro h y hy
      change ((σ h y : S) : X) ∈ W
      rw [hσ]
      exact hWinv h _ hy
    rcases hirr W' hW'P hW'cl hW'inv with h0 | h1
    · left
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨y, -, rfl⟩ := hW hx
      have hy : y ∈ W' := hx
      rw [h0, Submodule.mem_bot] at hy
      rw [Submodule.mem_bot, hy]
      rfl
    · right
      apply le_antisymm hW
      rintro x ⟨y, hy, rfl⟩
      have hy' : y ∈ W' := h1 ▸ hy
      exact hy'

/-- The closure of the sum of the summands of an internal Hilbert sum is the whole space. -/
theorem top_le_topologicalClosure_iSup_of_isHilbertSum [CompleteSpace X] {ι : Type uι}
    (Q : ι → Submodule ℂ X) [∀ i, CompleteSpace (Q i)]
    (hQ : IsHilbertSum ℂ (fun i => Q i) fun i => (Q i).subtypeₗᵢ) :
    ⊤ ≤ (⨆ i, Q i).topologicalClosure := by
  intro x _
  obtain ⟨f, rfl⟩ := hQ.surjective_isometry x
  have hmem : hQ.OrthogonalFamily.linearIsometry f ∈
      LinearMap.range hQ.OrthogonalFamily.linearIsometry.toLinearMap := ⟨f, rfl⟩
  rw [hQ.OrthogonalFamily.range_linearIsometry] at hmem
  simpa [Submodule.subtypeₗᵢ_toLinearMap, Submodule.range_subtype] using hmem

/-- The images of the summands of an internal Hilbert sum of closed subspaces under a linear
isometric equivalence form an internal Hilbert sum. -/
theorem isHilbertSum_map_linearIsometryEquiv [CompleteSpace X] [CompleteSpace Y] {ι : Type uι}
    (e : X ≃ₗᵢ[ℂ] Y) (Q : ι → Submodule ℂ X) (hQc : ∀ i, IsClosed (Q i : Set X))
    (hQ : IsHilbertSum ℂ (fun i => Q i) fun i => (Q i).subtypeₗᵢ) :
    IsHilbertSum ℂ (fun i => (Q i).map (e.toLinearEquiv : X →ₗ[ℂ] Y))
      fun i => ((Q i).map (e.toLinearEquiv : X →ₗ[ℂ] Y)).subtypeₗᵢ := by
  have : ∀ i, CompleteSpace (Q i) := fun i => (hQc i).completeSpace_coe
  have : ∀ i, CompleteSpace ((Q i).map (e.toLinearEquiv : X →ₗ[ℂ] Y)) := fun i => by
    have hcl : IsClosed (((Q i).map (e.toLinearEquiv : X →ₗ[ℂ] Y) : Submodule ℂ Y) : Set Y) := by
      rw [Submodule.map_coe]
      exact e.toHomeomorph.isClosedMap _ (hQc i)
    exact hcl.completeSpace_coe
  refine IsHilbertSum.mkInternal _ ?_ ?_
  · intro i j hij v w
    obtain ⟨v, hv⟩ := v
    obtain ⟨w, hw⟩ := w
    have hv' : e.symm v ∈ Q i := (Submodule.mem_map_equiv _).1 hv
    have hw' : e.symm w ∈ Q j := (Submodule.mem_map_equiv _).1 hw
    have h0 := hQ.OrthogonalFamily hij ⟨_, hv'⟩ ⟨_, hw'⟩
    simp only [Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype] at h0 ⊢
    rw [LinearIsometryEquiv.inner_map_map] at h0
    exact h0
  · have htop := top_le_topologicalClosure_iSup_of_isHilbertSum Q hQ
    intro y _
    have hy : e.symm y ∈ (⨆ i, Q i).topologicalClosure := htop Submodule.mem_top
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hy ⊢
    have hmaps : Set.MapsTo e ((⨆ i, Q i : Submodule ℂ X) : Set X)
        ((⨆ i, (Q i).map (e.toLinearEquiv : X →ₗ[ℂ] Y) : Submodule ℂ Y) : Set Y) := by
      intro x hx
      rw [SetLike.mem_coe, ← Submodule.map_iSup]
      exact Submodule.mem_map_of_mem hx
    have := map_mem_closure e.continuous hy hmaps
    rwa [LinearIsometryEquiv.apply_symm_apply] at this

end Langlands.Analysis
