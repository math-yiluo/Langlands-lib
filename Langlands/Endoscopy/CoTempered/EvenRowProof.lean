import Langlands.Endoscopy.CoTempered.EvenRow
import Langlands.Representation.Filtration.LengthCriterionProof

/-! # Removing the repeated standard induction at even Arthur length -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram

universe u g r i o l

theorem evenRow : EvenRowStatement.{u,g,r,i,o,l} := by
  intro D Λ S ρ R M he hrow hmult
  have hb : Even (D.factors.b : ℕ) := he
  obtain ⟨σ, hσ, ⟨e⟩⟩ := hrow
  have hs : σ = D.residual.packet.label D.residual.occ :=
    eq_of_heq (Sigma.mk.inj (hσ.trans (R.tempered.2.1 hb).symm)).2
  subst σ
  let E := e.trans R.equiv.symm
  let j := E.toIntertwiningMap.comp M.into
  obtain ⟨n, s, hsimple, -⟩ := hmult
  have hfin := LengthCriterionProof.isFiniteLength_of_hasCompositionSeriesLength
    (A := Rep.of D.std.act) (n := n) ⟨s, hsimple⟩
  let : IsArtinian (MonoidAlgebra ℂ D.G) D.std.act.asModule :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).2
  have hinj : Function.Injective j := E.injective.comp M.injective
  have hj : Function.Surjective j := IsArtinian.surjective_of_injective_endomorphism
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _ j) hinj
  have onto : Function.Surjective M.into := by
    intro f
    obtain ⟨v, hv⟩ := hj (E f)
    exact ⟨v, E.injective hv⟩
  refine ⟨ite_eq_left hb, ?_, onto, ?_⟩
  · intro t ht
    obtain ⟨k, hk⟩ := hb
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp ht
    simp only [HalfSegment.translate]
    omega
  intro hM
  have top : ∀ f, M.top f = f := by
    intro f
    obtain ⟨v, rfl⟩ := onto f
    rw [hM.2, ite_eq_left he, one_smul]
  have image : Set.range M.vertical = Set.range D.incl :=
    (onto.range_comp M.vertical).symm.trans hM.1
  refine ⟨top, image, fun c => ⟨?_, ?_⟩⟩
  · intro h v
    obtain ⟨f, hf⟩ := (show D.incl v ∈ Set.range M.vertical by
      rw [image]
      exact Set.mem_range_self v)
    rw [← hf, h, top]
  · intro h f
    obtain ⟨v, hv⟩ := (show M.vertical f ∈ Set.range D.incl by
      rw [← image]
      exact Set.mem_range_self f)
    rw [top, ← hv, h]

end Langlands.Endoscopy.CoTempered.MainDiagram
