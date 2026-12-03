import Langlands.Covering.KazhdanPatterson.CoverCuspidalInputStatements
import Langlands.Representation.Aubert.General.ConjugationComposition
import Langlands.Representation.CuspidalSupport.CuspidalTensorAssociationProof
import Langlands.Representation.Filtration.MultiplicityStatement
import Langlands.Representation.Filtration.ZeroFactorDeletionProof
import Langlands.Representation.Filtration.LengthTwoMatching

/-! # Multiplicity one in the Jacquet module on the inducing covered Levi -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open NormalizedTwoCocycle.Extension (projection)
open Aubert.General (conjugationEquiv conjugationFunctor conjugationFunctorInnerIso)

attribute [local instance] trivialCoefficientAction

universe u

set_option maxHeartbeats 1500000 in
/-- The cuspidal geometric lemma gives self-Jacquet multiplicity one when a Weyl lift
preserving the isomorphism class of the inducing representation lies in the Levi. -/
theorem kpLeviJacquetInduction_multiplicity_one
    (hgeom : KPLeviCuspidalGeometricLemmaStatement.{u})
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    {I K : Finset (Fin (r - 1))} (hIK : I ⊆ K) :
    letI := D.topology
    letI := D.isTopologicalGroup
    ∀ (ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)),
      ρ.IsIrreducible → IsKPStandardCuspidal σ D hn I ρ →
      (∀ g : σ.Extension, KPWeylAssociate σ I I g →
        ∀ hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I,
          Nonempty (ρ ≅ (conjugationFunctor g hg).obj ρ) → g ∈ kpStandardLevi σ I) →
      HasJordanHolderMultiplicity
        ((kpLeviJacquet.{u, u} σ D hn hIK).obj
          ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ)).obj ρ.obj 1 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro ρ hirr hcus hrigid
  let Y := (kpLeviJacquet.{u, u} σ D hn hIK).obj ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ)
  obtain ⟨l, s, full, g, hfull, hproper, hinj, hsurj⟩ :=
    hgeom F r n σ D hn I I K hIK hIK ρ hcus
  have hzero (j : Fin l) (hj : j ∉ full) : Subsingleton (s.gradedRepresentation j) := by
    rcases hproper j hj with h | ⟨J, hJ, hcard, _⟩
    · exact h
    · exact ((Finset.card_lt_card hJ).ne hcard).elim
  obtain ⟨k, e, t, ht⟩ := ObjectRepFiltration.zeroFactorDeletionTheorem
    ℂ (kpStandardLevi σ I) Y.obj l s (fun j => j ∈ full) hzero
  have hi (i : Fin k) :
      (t.gradedRepresentation i).ρ.IsIrreducible ∧
      (Nonempty ((t.gradedRepresentation i).ρ.Equiv ρ.representation) ↔
        g (e i).val ∈ kpStandardLevi σ I) := by
    obtain ⟨_, hw, hg, ⟨E⟩⟩ := hfull (e i).val (e i).property
    obtain ⟨f⟩ := ht i
    let q := f.trans (SmoothRep.equivOfIso E)
    have hconj : ((conjugationFunctor (g (e i).val) hg).obj ρ).IsIrreducible := by
      let : ρ.representation.IsIrreducible := hirr
      exact CuspidalSupport.isIrreducible_comp_of_surjective ρ.representation
        (conjugationEquiv (g (e i).val) hg).toMonoidHom
        (conjugationEquiv (g (e i).val) hg).surjective
    refine ⟨LengthTwo.isIrreducible_of_equiv q.symm hconj, ?_, ?_⟩
    · rintro ⟨a⟩
      exact hrigid _ hw hg ⟨SmoothRep.mkIso (a.symm.trans q)⟩
    · intro hgmem
      exact ⟨q.trans (SmoothRep.equivOfIso (conjugationFunctorInnerIso ⟨_, hgmem⟩ ρ))⟩
  obtain ⟨j₀, hj₀, hg₀⟩ :=
    hsurj 1 (one_mem _) (KPWeylAssociate.one σ I) (by intro x; simp)
  have hgmem : g j₀ ∈ kpStandardLevi σ I := by
    simpa only [mul_one, Subgroup.inv_mem_iff] using hg₀
  refine ⟨k, t, fun i => (hi i).1, ?_⟩
  let S := {j : {j : Fin l // j ∈ full} // g j.val ∈ kpStandardLevi σ I}
  have hcount : t.factorMultiplicity ρ.obj = Nat.card S :=
    Nat.card_congr (e.subtypeEquiv fun i => (hi i).2)
  rw [hcount]
  let : Unique S :=
    { default := ⟨⟨j₀, hj₀⟩, hgmem⟩
      uniq := fun j => Subtype.ext (Subtype.ext
        (hinj j.val.val j.val.property j₀ hj₀
          (Subgroup.mul_mem _ (Subgroup.inv_mem _ j.property) hgmem))) }
  exact Nat.card_unique

end Langlands.KazhdanPatterson
