import Langlands.Endoscopy.Classification.LateHeckeFibre

/-! # A finite row expansion of one transferred Hecke class -/

noncomputable section
open scoped Classical
open Langlands.Global Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
namespace Langlands.Endoscopy.Classification.Late
set_option autoImplicit false
set_option maxHeartbeats 1600000
universe d j

variable {I Q : Type*} {J : Type j} [Fintype J]

/-- At a given level, group the rows under each individual eigenvalue
family in the specified class. A zero row may be absent. -/
structure LevelRows (q : I → Q) (c : Q) (u : I →₀ ℂ) (term : J → ℂ) where
  display : Finset I
  maps : ∀ i ∈ display, q i = c
  covers : ∀ i ∈ u.support, q i = c → i ∈ display
  slot : J → Option I
  visible : ∀ k, term k ≠ 0 → ∃ i ∈ display, slot k = some i
  value : ∀ i ∈ display, u i = ∑ k, if slot k = some i then term k else 0

namespace LevelRows
variable {q : I → Q} {c : Q} {u : I →₀ ℂ} {term : J → ℂ}

theorem grouped (R : LevelRows q c u term) : Finsupp.mapDomain q u c = ∑ k, term k := by
  have hg : Finsupp.mapDomain q u c = ∑ i ∈ R.display, u i := by
    rw [Finsupp.mapDomain_apply, Finsupp.sum]
    simp only [Finsupp.single_apply, ← Finset.sum_filter]
    refine Finset.sum_subset (fun i hi => ?_) (fun i hi h => ?_)
    · obtain ⟨hu,hq⟩ := Finset.mem_filter.mp hi
      exact R.covers i hu hq
    · by_contra hne
      exact h (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, R.maps i hi⟩)
  rw [hg, Finset.sum_congr rfl R.value, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : term k = 0
  · simp [h]
  obtain ⟨i,hi,he⟩ := R.visible k h
  simp [he, hi]

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{d}} {N : ℕ} {Z X : HeckeStage F}

theorem form (P : HeckeParameter Z K A N) (ψ : LinearParameters A N)
    (q₀ : ↥(X.U.CA X.D) → Z.U.CA Z.D)
    {C : ℝ → X.U.ClassParts X.D} {U : ℝ → X.U.LevelParts X.D}
    {L : ℝ → X.D.space →ₗ[ℂ] ℂ} (hex : Expands X.V (L (P.t ψ)) (U (P.t ψ)) (C (P.t ψ)))
    {S : Finset (FinitePlace F)} (hS : X.V ⊆ S) (f : X.Level S)
    (R : LevelRows (q₀ ∘ classOf) (P.c ψ) (U (P.t ψ) S f) term) :
    P.form q₀ C ψ (includeLevel f) = ∑ k, term k := by
  change Finsupp.mapDomain q₀ (C (P.t ψ) (includeLevel f)) (P.c ψ) = _
  rw [← hex.group S hS f, ← Finsupp.mapDomain_comp]
  exact R.grouped

end LevelRows
end Langlands.Endoscopy.Classification.Late
