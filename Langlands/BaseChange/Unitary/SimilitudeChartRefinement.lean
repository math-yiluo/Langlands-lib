import Langlands.BaseChange.Unitary.SimilitudeChartGroup
import Langlands.TraceFormula.SingleOrbitGeometricTrace

/-! # Refining an ambient twisted class by chart classes -/

noncomputable section

set_option autoImplicit false

open Langlands.TraceFormula
open Langlands.Shimura.KottwitzLocal (ConjugacyRepresentatives)

namespace Langlands.BaseChange.Unitary

variable {P : Type*} [Group P] {τ : P →* P} {X : Set P}

/-- Move a system of representatives within the same ambient classes to a prescribed subset. -/
theorem exists_representatives_in (r : ConjugacyRepresentatives τ X) (S : Set P)
    (h : ∀ x : X, ∃ y : X, y.val ∈ S ∧ IsTwistedConjugate ⊤ τ x.val y.val) :
    ∃ s : ConjugacyRepresentatives τ X, ∀ i, (s.rep i).val ∈ S := by
  choose y hy he using fun i => h (r.rep i)
  refine ⟨⟨r.count, y, ?_, ?_⟩, hy⟩
  · intro x
    obtain ⟨i,hi⟩ := r.covers x
    exact ⟨i, (he i).symm.trans hi⟩
  · intro i j hij
    exact r.distinct i j ((he i).trans (hij.trans (he j).symm))

variable {J : Subgroup P} {σ : J →* J} {Y : Set J}

/-- Each chart representative belongs to an ambient orbit, with the indicated conjugator. -/
structure ChartRefinement (r : ConjugacyRepresentatives τ X) (s : ConjugacyRepresentatives σ Y) where
  index : Fin s.count → Fin r.count
  conjugator : Fin s.count → P
  spec (j) : twistedConj τ (conjugator j) (r.rep (index j)).val = (s.rep j).val.val

namespace ChartRefinement

variable {r : ConjugacyRepresentatives τ X} {s : ConjugacyRepresentatives σ Y}

theorem nonempty (r : ConjugacyRepresentatives τ X) (s : ConjugacyRepresentatives σ Y)
    (h : ∀ y : Y, y.val.val ∈ X) : Nonempty (ChartRefinement r s) := by
  choose i g _ hg using fun j => r.covers ⟨(s.rep j).val.val,h _⟩
  exact ⟨⟨i,g,hg⟩⟩

variable (R : ChartRefinement r s)

/-- Enumerate the chart indices belonging to one ambient class. -/
def fibre (i : Fin r.count) := (Fintype.equivFin {j // R.index j = i}).symm

theorem fibre_spec (i : Fin r.count) (k) :
    twistedConj τ (R.conjugator (R.fibre i k).val) (r.rep i).val =
      (s.rep (R.fibre i k).val).val.val := by
  have h := R.spec (R.fibre i k).val
  rwa [(R.fibre i k).property] at h

theorem sum_fibre (a : Fin s.count → ℂ) :
    (∑ i, ∑ k, a (R.fibre i k).val) = ∑ j, a j := by
  rw [← Fintype.sum_fiberwise R.index a]
  exact Finset.sum_congr rfl fun i _ => Fintype.sum_equiv (R.fibre i) _ _ fun _ => rfl

variable (hσ : ∀ g : J, (σ g).val = τ g.val)

include hσ in
private theorem conjugate_iff (x y : J) :
    IsTwistedConjugate ⊤ σ x y ↔ IsTwistedConjugate J τ x.val y.val := by
  constructor
  · rintro ⟨g,-,hg⟩
    refine ⟨g.val,g.property,?_⟩
    rw [← hσ]
    exact congrArg Subtype.val hg
  · rintro ⟨g,hg,e⟩
    refine ⟨⟨g,hg⟩,Subgroup.mem_top _,Subtype.ext ?_⟩
    change g⁻¹ * x.val * (σ ⟨g,hg⟩).val = y.val
    rw [hσ]
    exact e

include hσ in
/-- The fibre is a complete irredundant list of the chart classes of its ambient orbit. -/
theorem isChartClassFamily (hY : ∀ y : J, y ∈ Y ↔ y.val ∈ X)
    (hX : ∀ x ∈ X, ∀ g : P, twistedConj τ g x ∈ X) (i : Fin r.count) :
    IsChartClassFamily J τ (r.rep i).val (fun k => R.conjugator (R.fibre i k).val) := by
  refine ⟨fun k => ?_, ?_, ?_⟩
  · rw [R.fibre_spec]
    exact (s.rep _).val.property
  · intro g hg
    let y : Y := ⟨⟨_,hg⟩,(hY _).mpr (hX _ (r.rep i).property g)⟩
    obtain ⟨j,hj⟩ := s.covers y
    have hc := (conjugate_iff hσ _ _).mp hj
    have htop : IsTwistedConjugate ⊤ τ (s.rep j).val.val y.val.val :=
      ⟨hc.choose,Subgroup.mem_top _,hc.choose_spec.2⟩
    have he : R.index j = i := r.distinct _ _
      ((show IsTwistedConjugate ⊤ τ _ (s.rep j).val.val from
        ⟨_,Subgroup.mem_top _,R.spec j⟩).trans (htop.trans
          (show IsTwistedConjugate ⊤ τ (r.rep i).val y.val.val from
            ⟨g,Subgroup.mem_top _,rfl⟩).symm))
    refine ⟨(R.fibre i).symm ⟨j,he⟩, ?_⟩
    rw [R.fibre_spec, Equiv.apply_symm_apply]
    exact hc
  · intro k l hkl
    rw [R.fibre_spec, R.fibre_spec] at hkl
    exact (R.fibre i).injective (Subtype.ext (s.distinct _ _ ((conjugate_iff hσ _ _).mpr hkl)))

end ChartRefinement
end Langlands.BaseChange.Unitary
