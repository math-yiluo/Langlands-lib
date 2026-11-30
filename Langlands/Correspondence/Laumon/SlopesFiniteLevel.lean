import Langlands.Correspondence.Laumon.Slopes
import Langlands.LocalFactor.Ramification.Herbrand.IntegerUpperGroups
import Langlands.Representation.FiniteImageSplitting
import Langlands.LinearAlgebra.ComplementChainDecomposition

/-!
# The slope summands at a finite level

Let `H` act on `V` and map to the absolute Galois group by `f`, with `f(H)` containing wild
inertia `P`, and let `L` be a finite Galois level through which the action of wild inertia
factors: an element `h` with `f h ∈ P` restricting trivially to `L` acts trivially. Then the
operator of such an `h` depends only on the restriction of `f h` to `L`. So a subgroup of `P`
acts through a finite set of operators, and two subgroups of `P` with the same restriction to
`L` act through the same operators.

Restriction carries `G^v` (`v > 0`) onto `Gal(L/K)_{⌈ψ v⌉}` and `G^{μ+}` (`μ ≥ 0`) onto
`Gal(L/K)_{⌊ψ μ⌋ + 1}`. So the slope summands are computed by the subgroups
`P_j = P ∩ res_L⁻¹ (Gal(L/K)_j)`, `j ≥ 1`. They agree with the finite-level summands
(`finiteSlopeSummand_eq_slopeSummand`). Along the decreasing chain `P_1 ≥ P_2 ≥ ⋯`, which ends
in a subgroup acting trivially, they form an internal direct sum decomposition with finitely
many nonzero members (`isInternal_slopeSummand`, `slopeSupport_finite`). The nonzero members
sit at the slopes `φ(n)`, `n ∈ ℕ`.
-/

noncomputable section

universe uK uΩ uH uV

open ValuativeRel Representation
open Langlands.Ramification.Local
open Langlands.FiniteImageSplitting

namespace Langlands.Henniart.Laumon

section Lower

variable (K : Type uK) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  (Ω : Type uΩ) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  (L : FiniteGaloisIntermediateField K Ω)

/-- The elements of wild inertia whose restriction to `L` lies in the lower ramification group
`Gal(L/K)_j`. -/
def finiteLevelLowerGroup (j : ℤ) : Subgroup (Ω ≃ₐ[K] Ω) :=
  localWildInertia K Ω ⊓
    (lowerRamificationGroupInt (localTopologicalData K L) K j).comap
      (absoluteFiniteRestriction K Ω L).toMonoidHom

variable {K Ω L}

theorem finiteLevelLowerGroup_le (j : ℤ) :
    finiteLevelLowerGroup K Ω L j ≤ localWildInertia K Ω :=
  inf_le_left

theorem finiteLevelLowerGroup_antitone : Antitone (finiteLevelLowerGroup K Ω L) :=
  fun _ _ hij => inf_le_inf_left _
    (Subgroup.comap_mono (lowerRamificationGroupInt_antitone _ K hij))

variable (K Ω L)

theorem finiteLevelLowerGroup_one : finiteLevelLowerGroup K Ω L 1 = localWildInertia K Ω := by
  refine inf_eq_left.2 ?_
  rw [← map_localWildInertia K Ω L]
  exact Subgroup.le_comap_map _ _

theorem map_finiteLevelLowerGroup {j : ℤ} (hj : 1 ≤ j) :
    (finiteLevelLowerGroup K Ω L j).map (absoluteFiniteRestriction K Ω L).toMonoidHom =
      lowerRamificationGroupInt (localTopologicalData K L) K j :=
  map_localWildInertia_inf_comap_lowerInt K Ω L hj

theorem finiteLevelUpperGroup_eq (v : ℝ) :
    finiteLevelUpperGroup K Ω L v =
      finiteLevelLowerGroup K Ω L ⌈herbrandPsi (localTopologicalData K L) K v⌉ :=
  rfl

theorem finiteLevelUpperGroup_herbrandPhi (j : ℤ) :
    finiteLevelUpperGroup K Ω L (herbrandPhi (localTopologicalData K L) K j) =
      finiteLevelLowerGroup K Ω L j := by
  rw [finiteLevelUpperGroup_eq, herbrandPsi_herbrandPhi, Int.ceil_intCast]

/-- The right limit of the finite-level groups at `μ` is `P_{⌊ψ μ⌋ + 1}`. -/
theorem iSup_finiteLevelUpperGroup_gt (μ : ℝ) :
    ⨆ (v : ℝ) (_ : μ < v), finiteLevelUpperGroup K Ω L v =
      finiteLevelLowerGroup K Ω L (⌊herbrandPsi (localTopologicalData K L) K μ⌋ + 1) := by
  apply le_antisymm
  · exact iSup₂_le fun v hv => finiteLevelLowerGroup_antitone
      (floor_herbrandPsi_add_one_le_ceil _ K hv)
  · rw [← finiteLevelUpperGroup_herbrandPhi]
    exact le_iSup₂ (f := fun v (_ : μ < v) => finiteLevelUpperGroup K Ω L v) _
      (lt_herbrandPhi_floor_herbrandPsi_add_one _ K μ)

theorem map_localAbsoluteUpperRamificationGroup_eq_map {v : ℝ} (hv : 0 < v) :
    (localAbsoluteUpperRamificationGroup K Ω v).map
        (absoluteFiniteRestriction K Ω L).toMonoidHom =
      (finiteLevelLowerGroup K Ω L ⌈herbrandPsi (localTopologicalData K L) K v⌉).map
        (absoluteFiniteRestriction K Ω L).toMonoidHom := by
  have hψ : 0 < herbrandPsi (localTopologicalData K L) K v := by
    simpa using herbrandPsi_strictMono (localTopologicalData K L) K hv
  rw [map_localAbsoluteUpperRamificationGroup K Ω L (by linarith),
    map_finiteLevelLowerGroup K Ω L (Int.one_le_ceil_iff.2 hψ)]

theorem map_upperPlusRamificationGroup_eq_map {μ : ℝ} (hμ : 0 ≤ μ) :
    (upperPlusRamificationGroup K Ω μ).map (absoluteFiniteRestriction K Ω L).toMonoidHom =
      (finiteLevelLowerGroup K Ω L
          (⌊herbrandPsi (localTopologicalData K L) K μ⌋ + 1)).map
        (absoluteFiniteRestriction K Ω L).toMonoidHom := by
  have hψ : 0 ≤ herbrandPsi (localTopologicalData K L) K μ := by
    simpa using (herbrandPsi_strictMono (localTopologicalData K L) K).monotone hμ
  rw [upperPlusRamificationGroup, map_closure_iSup_localAbsoluteUpperRamificationGroup K Ω L
    (by linarith), map_finiteLevelLowerGroup K Ω L (by linarith [Int.floor_nonneg.2 hψ])]

end Lower

section Operators

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {Ω : Type uΩ} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {L : FiniteGaloisIntermediateField K Ω}
  {H : Type uH} [Group H] {f : H →* (Ω ≃ₐ[K] Ω)}
  {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {ρ : Representation k H V}

/-- If the action of wild inertia factors through `L`, the operator of an element of `H` over
wild inertia depends only on its restriction to `L`. -/
theorem eq_of_restriction_eq
    (hL : ∀ h : H, f h ∈ localWildInertia K Ω →
      absoluteFiniteRestriction K Ω L (f h) = 1 → ρ h = 1)
    {h₁ h₂ : H} (h₁P : f h₁ ∈ localWildInertia K Ω) (h₂P : f h₂ ∈ localWildInertia K Ω)
    (he : absoluteFiniteRestriction K Ω L (f h₁) = absoluteFiniteRestriction K Ω L (f h₂)) :
    ρ h₁ = ρ h₂ := by
  have h1 : ρ (h₁⁻¹ * h₂) = 1 := by
    refine hL _ ?_ ?_
    · rw [map_mul, map_inv]
      exact (localWildInertia K Ω).mul_mem ((localWildInertia K Ω).inv_mem h₁P) h₂P
    · rw [map_mul, map_inv, map_mul, map_inv, he, inv_mul_cancel]
  calc ρ h₁ = ρ h₁ * ρ (h₁⁻¹ * h₂) := by rw [h1, mul_one]
    _ = ρ h₂ := by rw [← map_mul, mul_inv_cancel_left]

/-- If the action of wild inertia factors through `L`, every subgroup of wild inertia acts
through finitely many operators. -/
theorem finite_image_comap_of_le_localWildInertia
    (hL : ∀ h : H, f h ∈ localWildInertia K Ω →
      absoluteFiniteRestriction K Ω L (f h) = 1 → ρ h = 1)
    {S : Subgroup (Ω ≃ₐ[K] Ω)} (hS : S ≤ localWildInertia K Ω) :
    (ρ '' (S.comap f : Set H)).Finite := by
  classical
  let g : Gal(L/K) → Module.End k V := fun σ =>
    if hσ : ∃ h : H, f h ∈ localWildInertia K Ω ∧ absoluteFiniteRestriction K Ω L (f h) = σ
    then ρ hσ.choose else 1
  refine (Set.finite_range g).subset ?_
  rintro _ ⟨h, hh, rfl⟩
  have hP : f h ∈ localWildInertia K Ω := hS hh
  have hex : ∃ h' : H, f h' ∈ localWildInertia K Ω ∧
      absoluteFiniteRestriction K Ω L (f h') = absoluteFiniteRestriction K Ω L (f h) :=
    ⟨h, hP, rfl⟩
  refine ⟨absoluteFiniteRestriction K Ω L (f h), ?_⟩
  simp only [g, hex, ↓reduceDIte]
  exact eq_of_restriction_eq hL hex.choose_spec.1 hP hex.choose_spec.2

/-- Two subgroups of wild inertia with the same restriction to `L` act through the same
operators. -/
theorem image_comap_subset_of_map_le (hP : localWildInertia K Ω ≤ f.range)
    (hL : ∀ h : H, f h ∈ localWildInertia K Ω →
      absoluteFiniteRestriction K Ω L (f h) = 1 → ρ h = 1)
    {S S' : Subgroup (Ω ≃ₐ[K] Ω)} (hS : S ≤ localWildInertia K Ω)
    (hS' : S' ≤ localWildInertia K Ω)
    (h : S.map (absoluteFiniteRestriction K Ω L).toMonoidHom ≤
      S'.map (absoluteFiniteRestriction K Ω L).toMonoidHom) :
    ρ '' (S.comap f : Set H) ⊆ ρ '' (S'.comap f : Set H) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨s', hs', he⟩ := h ⟨f x, hx, rfl⟩
  obtain ⟨y, rfl⟩ := hP (hS' hs')
  exact ⟨y, hs', eq_of_restriction_eq hL (hS' hs') (hS hx) he⟩

theorem image_comap_eq_of_map_eq (hP : localWildInertia K Ω ≤ f.range)
    (hL : ∀ h : H, f h ∈ localWildInertia K Ω →
      absoluteFiniteRestriction K Ω L (f h) = 1 → ρ h = 1)
    {S S' : Subgroup (Ω ≃ₐ[K] Ω)} (hS : S ≤ localWildInertia K Ω)
    (hS' : S' ≤ localWildInertia K Ω)
    (h : S.map (absoluteFiniteRestriction K Ω L).toMonoidHom =
      S'.map (absoluteFiniteRestriction K Ω L).toMonoidHom) :
    ρ '' (S.comap f : Set H) = ρ '' (S'.comap f : Set H) :=
  (image_comap_subset_of_map_le hP hL hS hS' h.le).antisymm
    (image_comap_subset_of_map_le hP hL hS' hS h.ge)

end Operators

section Summands

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {Ω : Type uΩ} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {L : FiniteGaloisIntermediateField K Ω}
  {H : Type uH} [Group H] {f : H →* (Ω ≃ₐ[K] Ω)} {ℓ : ℕ} [Fact ℓ.Prime]
  {A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H}

/-- The slope summands can be computed at every finite level `L` through which the action of
wild inertia factors. -/
theorem finiteSlopeSummand_eq_slopeSummand (hP : localWildInertia K Ω ≤ f.range)
    (hL : ∀ h : H, f h ∈ localWildInertia K Ω →
      absoluteFiniteRestriction K Ω L (f h) = 1 → A.representation h = 1)
    (μ : ℝ) : finiteSlopeSummand f L A μ = slopeSummand f A μ := by
  unfold finiteSlopeSummand slopeSummand
  split_ifs with h0 hpos
  · rfl
  · rw [iSup_finiteLevelUpperGroup_gt, finiteLevelUpperGroup_eq]
    congr 1
    · exact fixedVectors_eq_of_image_eq (image_comap_eq_of_map_eq hP hL
        (finiteLevelLowerGroup_le _)
        (closure_iSup_localAbsoluteUpperRamificationGroup_le_localWildInertia K Ω hpos.le)
        (map_upperPlusRamificationGroup_eq_map K Ω L hpos.le).symm)
    · exact coinvariantsKer_eq_of_image_eq (image_comap_eq_of_map_eq hP hL
        (finiteLevelLowerGroup_le _)
        (localAbsoluteUpperRamificationGroup_le_localWildInertia K Ω hpos)
        (map_localAbsoluteUpperRamificationGroup_eq_map K Ω L hpos).symm)
  · rfl

/-- At a finite level through which the action of wild inertia factors, the finite-level slope
summands form an internal direct sum decomposition with finitely many nonzero members. -/
theorem isInternal_finiteSlopeSummand
    (hL : ∀ h : H, f h ∈ localWildInertia K Ω →
      absoluteFiniteRestriction K Ω L (f h) = 1 → A.representation h = 1) :
    DirectSum.IsInternal (finiteSlopeSummand f L A) ∧
      {μ | finiteSlopeSummand f L A μ ≠ ⊥}.Finite := by
  classical
  let Z : ℤ → Subgroup H := fun j => (finiteLevelLowerGroup K Ω L j).comap f
  have hZ : Antitone Z := fun _ _ hij => Subgroup.comap_mono (finiteLevelLowerGroup_antitone hij)
  have hcompl : ∀ j, IsCompl (fixedVectors A.representation (Z j))
      (Coinvariants.ker (A.representation.comp (Z j).subtype)) :=
    fun j => isCompl_fixedVectors_coinvariantsKer
      (finite_image_comap_of_le_localWildInertia hL (finiteLevelLowerGroup_le j))
  let a : ℕ → Submodule (PadicAlgCl ℓ) A := fun n =>
    fixedVectors A.representation (Z ((n : ℤ) + 1))
  let b : ℕ → Submodule (PadicAlgCl ℓ) A := fun n =>
    if n = 0 then ⊤ else Coinvariants.ker (A.representation.comp (Z n).subtype)
  let g : ℕ → ℝ := fun n => herbrandPhi (localTopologicalData K L) K ((n : ℤ) : ℝ)
  have hg0 : g 0 = 0 := by simp [g]
  have hgpos : ∀ n : ℕ, n ≠ 0 → 0 < g n := by
    intro n hn
    have h := herbrandPhi_strictMono (localTopologicalData K L) K
      (show (0 : ℝ) < ((n : ℤ) : ℝ) by exact_mod_cast Nat.pos_of_ne_zero hn)
    simpa [g] using h
  refine ComplementChain.isInternal_of_chain (a := a) (b := b)
    (N := ramificationCutoff (localTopologicalData K L) K) (g := g) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro m n hmn
    exact fixedVectors_antitone (hZ (by simp only [add_le_add_iff_right, Nat.cast_le]; exact hmn))
  · intro m n hmn
    by_cases hm : m = 0
    · simp only [b, hm, ↓reduceIte]
      exact le_top
    · have hn : n ≠ 0 := by omega
      simp only [b, hm, hn, ↓reduceIte]
      exact coinvariantsKer_mono (hZ (by exact_mod_cast hmn))
  · simp [b]
  · intro n
    simp only [a, b, Nat.succ_ne_zero, ↓reduceIte]
    exact hcompl _
  · rw [fixedVectors_eq_top_iff]
    intro h hh
    refine hL h hh.1 ?_
    have h2 : (absoluteFiniteRestriction K Ω L).toMonoidHom (f h) ∈
        lowerRamificationGroupInt (localTopologicalData K L) K
          ((ramificationCutoff (localTopologicalData K L) K : ℤ) + 1) := hh.2
    rw [lowerRamificationGroupInt_eq_bot_of_cutoff _ K (by omega), Subgroup.mem_bot] at h2
    exact h2
  · intro n
    by_cases hn : n = 0
    · subst hn
      simp only [hg0, a, b, ↓reduceIte, inf_top_eq, finiteSlopeSummand, Nat.cast_zero, zero_add,
        finiteLevelLowerGroup_one, Z]
    · have hne : g n ≠ 0 := (hgpos n hn).ne'
      simp only [finiteSlopeSummand, hne, ↓reduceIte, hgpos n hn, ↓reduceIte, a, b, hn, Z]
      rw [iSup_finiteLevelUpperGroup_gt, finiteLevelUpperGroup_herbrandPhi]
      simp only [g, herbrandPsi_herbrandPhi, Int.floor_intCast]
  · intro x hx
    unfold finiteSlopeSummand
    split_ifs with h0 hpos
    · exact absurd ⟨0, hg0.trans h0.symm⟩ hx
    · set t := herbrandPsi (localTopologicalData K L) K x
      have ht : 0 < t := by
        simpa using herbrandPsi_strictMono (localTopologicalData K L) K hpos
      rw [iSup_finiteLevelUpperGroup_gt, finiteLevelUpperGroup_eq]
      by_cases hc : ⌈t⌉ = ⌊t⌋ + 1
      · rw [hc]
        exact (hcompl _).inf_eq_bot
      · exfalso
        have hle : ⌈t⌉ ≤ ⌊t⌋ := by
          have := Int.ceil_le_floor_add_one t
          omega
        have htf : t = (⌊t⌋ : ℝ) :=
          le_antisymm ((Int.le_ceil t).trans (by exact_mod_cast hle)) (Int.floor_le t)
        have hfl : 0 ≤ ⌊t⌋ := Int.floor_nonneg.2 ht.le
        refine hx ⟨⌊t⌋.toNat, ?_⟩
        simp only [g, Int.toNat_of_nonneg hfl, ← htf, t, herbrandPhi_herbrandPsi]
    · rfl

/-- The slope summands form an internal direct sum decomposition. -/
theorem isInternal_slopeSummand (hP : localWildInertia K Ω ≤ f.range)
    (hL : ∀ h : H, f h ∈ localWildInertia K Ω →
      absoluteFiniteRestriction K Ω L (f h) = 1 → A.representation h = 1) :
    DirectSum.IsInternal (slopeSummand f A) := by
  have h := (isInternal_finiteSlopeSummand hL).1
  rwa [show finiteSlopeSummand f L A = slopeSummand f A from
    funext (finiteSlopeSummand_eq_slopeSummand hP hL)] at h

/-- The set of slopes is finite. -/
theorem slopeSupport_finite (hP : localWildInertia K Ω ≤ f.range)
    (hL : ∀ h : H, f h ∈ localWildInertia K Ω →
      absoluteFiniteRestriction K Ω L (f h) = 1 → A.representation h = 1) :
    (slopeSupport f A).Finite := by
  have h := (isInternal_finiteSlopeSummand hL).2
  rwa [show finiteSlopeSummand f L A = slopeSummand f A from
    funext (finiteSlopeSummand_eq_slopeSummand hP hL)] at h

end Summands

end Langlands.Henniart.Laumon
