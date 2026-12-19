import Langlands.Endoscopy.Outer.CosetTraceStatement
import Langlands.Endoscopy.Tempered.CosetRestrictionProof

/-! # Test functions and individual characters on the outer orthogonal coset -/

noncomputable section
namespace Langlands.Endoscopy.Outer
open Langlands.Endoscopy.Classification Tempered
open MeasureTheory HarmonicAnalysis BaseChange

universe u v w i g r o

/-- For an index-two subgroup, undo the translation and restrict to recover the test. -/
private theorem existsUnique_outerTest (L : LocalGroup.{g}) (ε : L.X)
    (hi : L.identity.toSubgroup.index = 2) (hε : ε ∉ L.identity.toSubgroup)
    (f : SchwartzBruhat L.X) (hf : ∀ y, y ∈ L.identity.toSubgroup → f y = 0) :
    ∃! φ, outerTest L ε φ = f := by
  let H := L.identity.toSubgroup
  have ho : IsOpen (H : Set L.X) := L.identity.isOpen
  let t := Hecke.TestFunction.leftTranslate ε
  let φ := SchwartzBruhat.restrictClosed (H.isClosed_of_isOpen ho) (t.symm f)
  have he : SchwartzBruhat.extendZero ho φ = t.symm f := by
    apply Hecke.TestFunction.ext
    intro y
    by_cases hy : y ∈ (H : Set L.X)
    · exact SchwartzBruhat.extendZero_apply_of_mem ho φ hy
    · rw [SchwartzBruhat.extendZero_apply_of_not_mem ho φ hy]
      change 0 = f (ε⁻¹⁻¹ * y)
      rw [inv_inv]
      exact (hf _ ((Subgroup.mul_mem_iff_of_index_two hi).mpr (iff_of_false hε hy))).symm
  refine ⟨φ, t.eq_symm_apply.mp he, ?_⟩
  intro ψ hψ
  exact SchwartzBruhat.extendZero_injective ho
    ((t.eq_symm_apply.mpr hψ).trans he.symm)

/-- The identity twist on the full group inserts precisely `π(ε)` on restriction. -/
private theorem theta_outerTest (L : LocalGroup.{g}) (ε : L.X)
    (φ : SchwartzBruhat L.identity.toSubgroup) (π : LocalGroup.Irr.{g,r} L) :
    L.theta π (outerTest L ε φ) = cosetTrace L ε π φ := by
  let H := L.identity.toSubgroup
  let ν := L.haar.comap ((↑) : H → L.X)
  let : LocallyCompactSpace H := L.identity.isOpen.locallyCompactSpace
  have : ν.IsHaarMeasure := isHaarMeasure_comap_subtypeVal H L.identity.isOpen L.haar
  let ρ := (L.model π).representation
  have hρ : IsAdmissible (ρ.comp H.subtype) :=
    Renard.CompactRepresentation.isAdmissible_restrict_openSubgroup (L.model π) π.property L.identity
  have h := cosetRestriction H L.identity.isOpen L.haar ν rfl ρ π.property hρ ε 1 φ
  rw [twistedDistribution_one] at h
  exact h

/-- The outer chart parametrizes exactly the supported tests, with their individual traces. -/
theorem outerCosetTrace : CosetTraceStatement.{u,v,w,i,g,r,o} := by
  intro W _ _ K B x s ε hk hd hs hε
  have hi : (B.group x).identity.toSubgroup.index = 2 := by
    have h := B.components (B.P x).group (by rw [B.group_eq]; exact hd)
    rw [hk] at h
    exact h
  have supported : ∀ φ, B.S.Support (B.P x) s (outerTest (B.group x) ε φ) := by
    intro φ _
    refine ⟨fun h => (hs h).elim, fun _ y hy => ?_⟩
    apply SchwartzBruhat.extendZero_apply_of_not_mem (B.group x).identity.isOpen φ
      (x := ε⁻¹ * y)
    intro h
    exact hε ((B.group x).identity.toSubgroup.inv_mem_iff.mp
      (((Subgroup.mul_mem_iff_of_index_two hi).mp h).mpr hy))
  refine ⟨fun f => ⟨fun hf => ?_, ?_⟩, fun φ => ⟨supported φ, theta_outerTest _ ε φ⟩⟩
  · exact existsUnique_outerTest (B.group x) ε hi hε f ((hf hk).2 hs)
  · rintro ⟨φ, rfl, _⟩
    exact supported φ

end Langlands.Endoscopy.Outer
