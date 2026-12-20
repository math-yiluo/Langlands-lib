import Langlands.Endoscopy.Generic.TableRestriction
import Langlands.Endoscopy.Tempered.CosetRestrictionProof
import Langlands.Endoscopy.Tempered.CliffordRestrictionProof
import Langlands.Representation.Character.WeightedTest
import Langlands.Representation.Compact.AdmissibleFiniteMultiplicityProof
import Langlands.Representation.CompactCoefficient.GroupTransport

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis BaseChange Tempered
open scoped Classical

universe u v w i g r o h j b

private theorem traceAverage {H : Type g} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
    {V : Type b} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ H V)
    (ha : IsAdmissible σ) (c : H ≃ₜ* H) (hp : MeasurePreserving c ν ν)
    (f : SchwartzBruhat H)
    (hinv : outerAverage c f = f ∨ Nonempty (σ.Equiv (σ.comp c.toMonoidHom))) :
    Character.distribution ν σ ha (outerAverage c f) = Character.distribution ν σ ha f := by
  rcases hinv with h | he
  · rw [h]
  have h' := isAdmissible_comp_continuousMulEquiv σ c ha
  rw [outerAverage, map_smul, map_add, smul_eq_mul,
    ← Character.distribution_comp_automorphism ν σ c hp ha h' f,
    ← Character.distribution_eq_of_equiv ν ha h' he.some]
  ring

private theorem restrictedTrace (L : LocalGroup.{g}) (k : ECR.Kind) {J : Type o}
    [Fintype J] [Nonempty J] (p : J → LocalGroup.Irr.{g,r} L)
    [LocallyCompactSpace L.identity.toSubgroup]
    {V : Type b} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ L.identity.toSubgroup V) (ha : IsAdmissible σ) (hi : σ.IsIrreducible)
    (ν : Measure L.identity.toSubgroup) [ν.IsHaarMeasure]
    (hm : ν = L.haar.comap ((↑) : L.identity.toSubgroup → L.X))
    (f : SchwartzBruhat L.identity.toSubgroup) (hb : TableBranching L k p σ ν f) :
    ∑ a, L.theta (p a) (SchwartzBruhat.extendZero L.identity.isOpen f) =
      (k.index : ℂ) * Character.distribution ν σ ha f := by
  let H := L.identity.toSubgroup
  let ρ := fun a => (L.model (p a)).representation
  have hadm (a : J) : IsAdmissible ((ρ a).comp H.subtype) :=
    Renard.CompactRepresentation.isAdmissible_restrict_openSubgroup (L.model (p a))
      (p a).property L.identity
  have htrace (a : J) : L.theta (p a) (SchwartzBruhat.extendZero L.identity.isOpen f) =
      Character.distribution ν ((ρ a).comp H.subtype) (hadm a) f := by
    have h := cosetRestriction H L.identity.isOpen L.haar ν hm (ρ a) (p a).property
      (hadm a) 1 1 f
    have ho : (1 : Module.End ℂ (L.model (p a))) ∘ₗ ρ a 1 = 1 := by rw [map_one]; rfl
    rw [ho, twistedDistribution_one, twistedDistribution_one] at h
    change Character.distribution L.haar (ρ a) (p a).property
      (Hecke.TestFunction.leftTranslate 1 (SchwartzBruhat.extendZero L.identity.isOpen f)) = _ at h
    rw [Hecke.TestFunction.leftTranslate_one] at h
    exact h
  simp_rw [htrace]
  by_cases hk : k = .evenO
  · obtain ⟨ε, c, hε, h2, cov, hc, hp, hpinj, hsub, hpair, hinv⟩ := hb.2 hk
    have hirr (a : J) := (p a).val.exists_eq.choose_spec.choose
    have hdistinct (a d : J) (h : Nonempty ((ρ a).Equiv (ρ d))) : a = d := by
      apply hpinj
      apply Subtype.ext
      exact (p a).val.exists_eq.choose_spec.choose_spec.symm.trans
        (((SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv (hirr a) (hirr d)).mpr h).trans
          (p d).val.exists_eq.choose_spec.choose_spec)
    have h := (cliffordRestriction.{g,r,b,o} H ν ε c hε h2 cov hc hp σ ha).2 hi
      ρ hadm hirr hdistinct hsub hpair f
    rw [h, traceAverage ν σ ha c hp f hinv, hk]
    norm_num [ECR.Kind.index]
  · obtain ⟨hJ, he⟩ := hb.1 hk
    let : Unique J := uniqueOfSubsingleton (Classical.arbitrary J)
    obtain ⟨e⟩ := he default
    have hk1 : k.index = 1 := by cases k <;> first | rfl | contradiction
    rw [Fintype.sum_unique, hk1, Nat.cast_one, one_mul,
      Character.distribution_eq_of_equiv ν ha (hadm default) e]

private theorem transportedTrace {H : Type h} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (β : H ≃ₜ* G) {V : Type b} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ H V)
    (ha : IsAdmissible σ) (f : SchwartzBruhat H) :
    letI := β.isHaarMeasure_map μ
    Character.distribution (μ.map β) (σ.comp β.symm.toMonoidHom)
      (isAdmissible_comp_continuousMulEquiv σ β.symm ha) (Hecke.TestFunction.pullback β.symm.toHomeomorph f) =
      Character.distribution μ σ ha f := by
  let := β.isHaarMeasure_map μ
  have h := twistedDistribution_comp_equiv β.symm (μ.map β) σ ha
    (isAdmissible_comp_continuousMulEquiv σ β.symm ha) 1
    (Hecke.TestFunction.pullback β.symm.toHomeomorph f)
  have hm : (μ.map β).map β.symm = μ := by
    rw [Measure.map_map (show Measurable β.symm from β.symm.continuous.measurable)
      (show Measurable β from β.continuous.measurable)]
    rw [show (β.symm ∘ β) = id from funext β.symm_apply_apply, Measure.map_id]
  have hf : Hecke.TestFunction.pullback β.symm.symm.toHomeomorph
      (Hecke.TestFunction.pullback β.symm.toHomeomorph f) = f := by
    ext y
    change f (β.symm (β y)) = f y
    rw [β.symm_apply_apply]
  rw [twistedDistribution_one, twistedDistribution_one, hf] at h
  simpa only [hm] using h

theorem tableRestriction : TableRestrictionStatement.{u,v,w,i,g,r,o,h,j,b} := by
  intro W _ _ K B x H _ _ _ _ _ _ _ _ μ _ β hm I res hres V _ _ σ ha hi f hb a
  let J := {d : (B.packet x).Occ // res d = a}
  let : Nonempty J := ⟨⟨(hres a).choose, (hres a).choose_spec⟩⟩
  let : LocallyCompactSpace (B.group x).identity.toSubgroup :=
    (B.group x).identity.isOpen.locallyCompactSpace
  let := β.isHaarMeasure_map μ
  dsimp only
  rw [← transportedTrace μ β (σ a) (ha a) f]
  exact restrictedTrace (B.group x) (B.C.kind (B.P x).group)
    (fun d : J => (B.packet x).label d.val) ((σ a).comp β.symm.toMonoidHom)
    (isAdmissible_comp_continuousMulEquiv (σ a) β.symm (ha a))
    ((isIrreducible_comp_continuousMulEquiv_iff (σ a) β.symm).mpr (hi a))
    (μ.map β) hm (Hecke.TestFunction.pullback β.symm.toHomeomorph f) (hb a)

end Langlands.Endoscopy.Generic
