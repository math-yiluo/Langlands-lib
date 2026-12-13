import Langlands.Covering.KazhdanPatterson.KPDensitySpectralReduction
import Langlands.Representation.Character.IrreducibleTraceDetection
import Langlands.Representation.Induction.UnitaryTwistTraceContinuation
import Langlands.Representation.Smooth.Contragredient.ExactProof
import Langlands.Representation.Classification.TemperedModCenterHaarProof

/-! # Tempered trace vanishing for admissible inductions -/

noncomputable section

namespace Langlands

open MeasureTheory HarmonicAnalysis

section Subquotient

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]
  {A D : SmoothRep.{0,u,v} ℂ G}

/-- The same central character acts on a smooth subquotient. -/
def UnitaryCentralCharacter.onSubquotient (c : UnitaryCentralCharacter A.representation)
    (h : SmoothRep.IsSubquotient D A) : UnitaryCentralCharacter D.representation where
  character := c.character
  isOpen_ker := c.isOpen_ker
  norm_eq_one := c.norm_eq_one
  acts := by
    obtain ⟨B, i, q, hi, hq⟩ := SmoothRep.isSubquotient_iff_exists.mp h
    intro z x
    obtain ⟨y, rfl⟩ := hq x
    have hy : B.representation z y = (c.character z : ℂ) • y := by
      apply hi
      rw [Representation.IntertwiningMap.isIntertwining, c.acts, map_smul]
    rw [← Representation.IntertwiningMap.isIntertwining, hy, map_smul]

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] [MeasurableSpace (G ⧸ Subgroup.center G)]

/-- Every smooth coefficient of an admissible subquotient lifts to a smooth
coefficient of the ambient representation, so temperedness descends. -/
theorem IsTemperedModCenter.of_isSubquotient
    {ν : Measure (G ⧸ Subgroup.center G)} [ν.IsHaarMeasure]
    (hA : IsTemperedModCenter A.representation ν)
    (h : SmoothRep.IsSubquotient D A) (ha : D.IsAdmissible) :
    IsTemperedModCenter D.representation ν := by
  obtain ⟨_, c, hc⟩ := hA
  refine ⟨ha, c.onSubquotient h, ?_⟩
  intro ℓ v ε hε
  obtain ⟨B, i, q, hi, hq⟩ := SmoothRep.isSubquotient_iff_exists.mp h
  obtain ⟨w, hw⟩ := hq v
  have hcof := Langlands.Renard.CompactRepresentation.ProjectionDistribution.compactOpenCofinal (G := G)
  obtain ⟨m, hm⟩ := contragredientMap_surjective_of_injective_of_compact_cofinal hcof
    B.isSmooth A.isSmooth (SmoothRep.hom i) hi (contragredientMap (SmoothRep.hom q) ℓ)
  have he : (c.onSubquotient h).coefficientNorm ℓ v = c.coefficientNorm m (SmoothRep.hom i w) := by
    funext x
    induction x using Quotient.inductionOn with
    | h g =>
      have hext := congrArg (fun φ : SmoothDual B.representation => φ.val (B.representation g w)) hm
      change m.val (SmoothRep.hom i (B.representation g w)) =
        ℓ.val (SmoothRep.hom q (B.representation g w)) at hext
      rw [Representation.IntertwiningMap.isIntertwining,
        Representation.IntertwiningMap.isIntertwining, hw] at hext
      exact congrArg norm hext.symm
  rw [he]
  exact hc m _ ε hε

end Subquotient

namespace KazhdanPatterson

open Induction

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
  {f : SchwartzBruhat G} {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The irreducible trace tests imply vanishing on every tempered representation. -/
theorem KPTemperedTraceVanishing.tempered (ht : KPTemperedTraceVanishing μ f)
    (π : Representation ℂ G V) (ha : IsAdmissible π)
    (hp : let Q := G ⧸ Subgroup.center G
          letI : MeasurableSpace Q := borel Q
          ∀ (ν : Measure Q) [ν.IsHaarMeasure], IsTemperedModCenter π ν) :
    Character.distribution μ π ha f = 0 := by
  let Q := G ⧸ Subgroup.center G
  let : MeasurableSpace Q := borel Q
  by_contra hne
  obtain ⟨D, hd, hi, hsub, hD⟩ := Character.exists_irreducible_subquotient_distribution_ne_zero
    μ f (SmoothRep.of π ha.1) ha hne
  exact hD (ht D D.representation hd hi (fun ν _ =>
    IsTemperedModCenter.of_isSubquotient (hp ν) hsub hd))

/-- For compact-quotient induction it suffices to prove temperedness on the
unitary axis. Neither irreducibility nor finite length of the inductions is needed. -/
theorem KPTemperedTraceVanishing.induced [SecondCountableTopology G]
    (ht : KPTemperedTraceVanishing μ f)
    (P : Subgroup G) (hP : IsClosed (P : Set G)) [CompactSpace (LeftQuotient P)]
    (σ : Representation ℂ P V) (ha : IsAdmissible σ)
    (χ : P →* ℂˣ) (ho : IsOpen (χ.ker : Set P))
    (hc : ∀ H : Subgroup P, IsCompact (H : Set P) → H ≤ χ.ker)
    (hu : let Q := G ⧸ Subgroup.center G
          letI : MeasurableSpace Q := borel Q
          haveI : BorelSpace Q := ⟨rfl⟩
          ∀ ψ : P →* ℂˣ, χ.ker ≤ ψ.ker → (∀ p, ‖(ψ p : ℂ)‖ = 1) →
            IsTemperedModCenter (smoothInduced P (twist ψ σ)) (Measure.haar : Measure Q))
    (h : IsAdmissible (smoothInduced P (twist χ σ))) :
    Character.distribution μ (smoothInduced P (twist χ σ)) h f = 0 := by
  let Q := G ⧸ Subgroup.center G
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  refine induced_distribution_eq_zero_of_unitaryTwists μ P hP σ ha f χ ho hc ?_ h
  intro ψ hle hψ hadm
  exact ht.tempered _ hadm (fun ν _ =>
    (isTemperedModCenter_iff_haar _ Measure.haar ν).mp (hu ψ hle hψ))

end KazhdanPatterson

end Langlands
