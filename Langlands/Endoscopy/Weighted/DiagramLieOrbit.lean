import Langlands.Endoscopy.Weighted.DiagramRootChart

/-! # From centralizer roots to indivisible restricted root orbits -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [Field K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}

namespace DiagramRootChart
variable (R : DiagramRootChart C K S)

/-- The representative or its double is the given centralizer root. -/
def Represents (i : R.Index) (j : G.I) : Prop :=
  (∀ y, G.datum.root' j y = diagramRestriction C (R.orbit i).α y) ∨
  (∀ y, G.datum.root' j y = 2 * diagramRestriction C (R.orbit i).α y)

/-- The orbit of the representative or its double contains the given root. -/
def Covers (i : R.Index) (j : G.I) : Prop :=
  ∃ σ, (∀ y, G.datum.root' j y = diagramRestriction C (R.orbit i).α (R.act σ y)) ∨
    (∀ y, G.datum.root' j y = 2 * diagramRestriction C (R.orbit i).α (R.act σ y))

theorem Represents.covers {R : DiagramRootChart C K S} {i : R.Index} {j : G.I}
    (h : R.Represents i j) : R.Covers i j := by
  refine ⟨1, ?_⟩
  rw [map_one]
  exact h

/-- No centralizer root can be four times an integral functional. -/
theorem half_indivisible (j : G.I) (α : D.I)
    (h : ∀ y, G.datum.root' j y = 2 * diagramRestriction C α y) : ¬DiagramHasHalfRoot C α := by
  rintro ⟨β, hβ⟩
  have hr := h (G.datum.coroot j)
  rw [RootPairing.root'_coroot_eq_pairing, RootPairing.pairing_same] at hr
  have he : diagramRestriction C α (G.datum.coroot j) =
      2 * diagramRestriction C β (G.datum.coroot j) := hβ _
  omega

theorem exists_cover (ε : rationalPoints S.toGrp)
    (hc : HasDiagramCentralizerRoots C (R.point ε)) (j : G.I) : ∃ i, R.Covers i j := by
  have hj : G.datum.root' j ∈ Set.range G.datum.root' := ⟨j, rfl⟩
  rw [hc] at hj
  obtain ⟨α, _, he⟩ := hj
  change diagramRestriction C α = G.datum.root' j at he
  by_cases hh : DiagramHasHalfRoot C α
  · obtain ⟨β, hβ⟩ := hh
    have hd (y) : G.datum.root' j y = 2 * diagramRestriction C β y := by rw [← he]; exact hβ y
    obtain ⟨i, ⟨σ, hσ⟩, _⟩ := R.existsUnique_orbit β (half_indivisible j β hd)
    exact ⟨i, σ, Or.inr fun y => by rw [hd, hσ]⟩
  · obtain ⟨i, ⟨σ, hσ⟩, _⟩ := R.existsUnique_orbit α hh
    exact ⟨i, σ, Or.inl fun y => by rw [← he, hσ]⟩

variable (ha : ∀ σ α, ∃ β, ∀ y, diagramRestriction C α (R.act σ y) = diagramRestriction C β y)

include ha in
private theorem no_double (i k : R.Index) (σ τ : K ≃ₐ[F] K)
    (h : ∀ y, diagramRestriction C (R.orbit i).α (R.act σ y) =
      2 * diagramRestriction C (R.orbit k).α (R.act τ y)) : False := by
  obtain ⟨β, hβ⟩ := ha (τ * σ⁻¹) (R.orbit k).α
  apply (R.orbit i).indivisible
  refine ⟨β, fun y => ?_⟩
  have he := h (R.act σ⁻¹ y)
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, ← Module.End.mul_apply,
    ← map_mul, hβ] at he
  exact he

include ha in
theorem cover_unique {i k : R.Index} {j : G.I} (hi : R.Covers i j) (hk : R.Covers k j) : i = k := by
  obtain ⟨σ, hσ⟩ := hi
  obtain ⟨τ, hτ⟩ := hk
  have he (y) : diagramRestriction C (R.orbit i).α (R.act σ y) =
      diagramRestriction C (R.orbit k).α (R.act τ y) := by
    rcases hσ with hs | hs <;> rcases hτ with ht | ht
    · rw [← hs, ← ht]
    · exact (R.no_double ha i k σ τ fun z => (hs z).symm.trans (ht z)).elim
    · exact (R.no_double ha k i τ σ fun z => (ht z).symm.trans (hs z)).elim
    · exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) ((hs y).symm.trans (ht y))
  refine (Quotient.out_eq (s := R.rel) i).symm.trans
    ((Quotient.sound ?_).trans (Quotient.out_eq (s := R.rel) k))
  refine ⟨σ * τ⁻¹, fun y => ?_⟩
  have h := he (R.act τ⁻¹ y)
  rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
    map_one] at h
  exact h

include ha in
theorem existsUnique_cover (ε : rationalPoints S.toGrp)
    (hc : HasDiagramCentralizerRoots C (R.point ε)) (j : G.I) : ∃! i, R.Covers i j := by
  obtain ⟨i, hi⟩ := R.exists_cover ε hc j
  exact ⟨i, hi, fun _ hk => R.cover_unique ha hk hi⟩

/-- A symmetric orbit contains the negative of its representative. -/
def Symmetric (i : R.Index) : Prop :=
  ∃ σ, ∀ y, diagramRestriction C (R.orbit i).α (R.act σ y) = -diagramRestriction C (R.orbit i).α y

theorem symmetric_iff {i : R.Index} {j : G.I} (h : R.Represents i j) :
    R.Symmetric i ↔ ∃ σ, ∀ y, G.datum.root' j (R.act σ y) = -G.datum.root' j y := by
  rcases h with h | h
  · simp only [h, Symmetric]
  · simp only [h, ← mul_neg, mul_right_inj' (by decide : (2 : ℤ) ≠ 0), Symmetric]

end DiagramRootChart
end Langlands.Endoscopy.Weighted
