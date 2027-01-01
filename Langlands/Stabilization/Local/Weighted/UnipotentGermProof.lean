import Langlands.Stabilization.Local.Weighted.UnipotentGermStatement
import Langlands.Stabilization.Local.Weighted.GermConsequencesProof
import Langlands.Stabilization.Local.Weighted.StableLocalizationProof
import Langlands.Stabilization.Local.Weighted.EquisingularComparisonProof

/-! # Localizing the equisingular inputs and comparing germs at the identity -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances

namespace UnipotentGerm

section

variable {A : Tests.{0,0}} {X T : Type} [TopologicalSpace T] (P : ClopenTests A X T)

private def finitePart (E : Set T) : Submodule ℂ (Dist A) where
  carrier := {δ | ∃ S ⊆ E, S.Finite ∧ δ ∈ P.supported S}
  zero_mem' := ⟨∅, empty_subset _, finite_empty, Submodule.zero_mem _⟩
  add_mem' := by
    rintro x y ⟨S, hs, fs, hx⟩ ⟨U, hu, fu, hy⟩
    refine ⟨S ∪ U, union_subset hs hu, fs.union fu, ?_⟩
    intro f hf
    rw [LinearMap.add_apply, hx f (fun z hz => hf z (Or.inl hz)),
      hy f (fun z hz => hf z (Or.inr hz)), add_zero]
  smul_mem' := by
    rintro a x ⟨S, hs, fs, hx⟩
    exact ⟨S, hs, fs, Submodule.smul_mem _ a hx⟩

private theorem split [ZeroDimensionalSpace T] [T2Space T] (H K : Submodule ℂ (Dist A))
    (h : ∀ V (hv : IsClopen V), ∀ δ ∈ H, (P.project hv).dualMap δ ∈ H)
    (E : Set T) (he : ∀ c ∈ E, H ⊓ P.supported {c} ≤ K) :
    H ⊓ finitePart P E ≤ K := by
  classical
  suffices ∀ S : Set T, S.Finite → S ⊆ E → H ⊓ P.supported S ≤ K by
    rintro δ ⟨hd, S, hs, fs, hx⟩
    exact this S fs hs ⟨hd, hx⟩
  intro S hs
  induction S, hs using Set.Finite.induction_on with
  | empty => simp only [P.supported_empty, inf_bot_eq, bot_le, implies_true]
  | @insert c S hc hs ih =>
    intro hse
    obtain ⟨V, hv, hcv, hvs⟩ := exists_isClopen_mem_of_isOpen hs.isClosed.isOpen_compl
      (show c ∈ Sᶜ from hc)
    rintro δ ⟨hd, hsup⟩
    let v := (P.project hv).dualMap δ
    have hvH : v ∈ H := h V hv δ hd
    have h₁ : v ∈ K := by
      refine he c (hse (mem_insert _ _)) ⟨hvH, ?_⟩
      intro f hf
      change δ (A.classOf (P.cut hv f)) = 0
      apply hsup
      intro x hx
      rw [P.cut_fn]
      by_cases hV : P.point x ∈ V
      · rw [indicator_of_mem (show x ∈ P.point ⁻¹' V from hV)]
        exact hf x ((mem_insert_iff.mp hx).resolve_right (hvs hV))
      · exact indicator_of_notMem (show x ∉ P.point ⁻¹' V from hV) _
    have h₂ : δ - v ∈ K := by
      refine ih ((subset_insert _ _).trans hse) ⟨H.sub_mem hd hvH, ?_⟩
      intro f hf
      change δ (A.classOf f) - δ (A.classOf (P.cut hv f)) = 0
      rw [← map_sub, ← map_sub]
      apply hsup
      intro x hx
      rw [map_sub, Pi.sub_apply, P.cut_fn]
      apply sub_eq_zero.mpr
      by_cases hV : P.point x ∈ V
      · exact (indicator_of_mem (show x ∈ P.point ⁻¹' V from hV) _).symm
      · rw [indicator_of_notMem (show x ∉ P.point ⁻¹' V from hV)]
        exact hf x ((mem_insert_iff.mp hx).resolve_left (fun heq => hV (heq.symm ▸ hcv)))
    exact (sub_add_cancel δ v) ▸ K.add_mem h₂ h₁

end

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M}
  {D : GermCentre M} {U : GermCentre X}

private theorem decompose (R : StableSource M) (P : StableClassParameter M)
    (h : EquisingularSaturation L P) : stableEquisingularSupport L R ≤
      ⨆ c, ⨆ _ : EquisingularClass L true (P.fibre c), stableSourceOver M R (P.fibre c) := by
  let A := sourceTests M.d P.P
  let E := {c | EquisingularClass L true (P.fibre c)}
  have eq (c : P.T) : A.supported {c} =
      onSet A.fn id (overSemisimple M.α (P.fibre c)) := by
    rw [supported_eq_onSet id A P.P.value (fun _ => rfl) {c}]
    have hp : P.P.value ⁻¹' {c} = overSemisimple M.α (P.fibre c) :=
      P.jordan.preimage (fun s hs => by simp [StableClassParameter.fibre, hs])
    rw [hp]
  have hm : equisingularSupport L ≤ sourceGeom M ⊓ finitePart A E := by
    refine iSup_le fun O => iSup_le fun ho => ?_
    obtain ⟨c, hc, he⟩ := h O ho
    intro δ hδ
    refine ⟨hδ.1, {c}, singleton_subset_iff.mpr he, finite_singleton c, ?_⟩
    rw [eq]
    refine onSet_mono _ _ ?_ hδ.2
    rintro x ⟨s, hs, hx⟩
    exact ⟨s, hc hs, hx⟩
  refine le_trans (b := stableSourceGeom M R ⊓ finitePart A E) ?_
    (split A _ _ ((stableLocalizationLaws M R).1 P).1 E ?_)
  · exact fun _ hz => ⟨⟨(hm hz.1).1, hz.2⟩, (hm hz.1).2⟩
  · intro c hc
    refine le_iSup_of_le c (le_iSup_of_le hc ?_)
    rw [eq]
    exact fun _ hz => ⟨⟨hz.1.1, hz.2⟩, hz.1.2⟩

omit [CharZero F] in
private theorem input (hD : D.param.fibre D.c = {1}) (R : StableSource M) :
    stableSourceOver M R {1} = D.param.inputs R D.c := by
  rw [stableSourceOver, ← hD, show sourceOver M (D.param.fibre D.c) = _ from D.distributions_eq]
  simp only [regularNear, nhdsSet_singleton]
  rfl

private theorem compare_term {P : ComparisonDomain} {Q : GermPairDomain}
    (ih : LocalInductionHypotheses (UnipotentAgreement P) t L)
    (ig : LocalInductionHypotheses (GermPairAssertion Q) t L)
    (m : GermPairTerm P Q t L D) (hm : m.target.param.fibre m.target.c = {1}) :
    ∀ᶠ x in D.near (equisingularSupport L),
      m.rows.E.integral m.rows.stable (m.gE x) = m.rows.invariant.integral (m.g x) := by
  have h := ig.1 m.triplet m.prior m.levi.lower m.lower D m.target m.gE m.g m.contains m.germs
  have he := ih.2 m.levi.upper m.larger m.rows m.selected
  filter_upwards [h.filter_mono (D.near_mono m.restrict)] with x hx
  rw [hx.1]
  apply (((sourceStabilityLaws m.levi.Y X).2.2 _ _).1 _).mp he
  rw [← hm]
  exact hx.2

private theorem stable_term {S : StableInputs t L} {P : StabilityDomain} {Q : StableGermDomain}
    (ih : LocalInductionHypotheses (UnipotentStability P) t L)
    (ig : LocalInductionHypotheses (StableGermAssertion Q) t L)
    (B : LocalSystemB X) (m : StableGermTerm P Q S D) (hm : m.target.param.fibre m.target.c = {1}) :
    ∀ᶠ x in D.near (stableEquisingularSupport L S.levi),
      m.rows.integral B (m.g x) ∈ stableDual X.tests (sourceRows X S.ambient) := by
  have h := ig.1 m.triplet m.prior m.levi.lower m.lower m.system D m.target m.g m.contains m.germ
  have hs := ih.2 m.levi.upper m.larger m.rows m.selected B
  filter_upwards [h.filter_mono (D.near_mono m.restrict)] with x hx
  rw [← m.ambient]
  apply (((sourceStabilityLaws m.levi.Y X).2.2 _ _).2 _).mp hs
  rw [← hm, ← m.compatible]
  exact hx

private theorem nearby {C : ComparisonInputs t L} (he : C.expands)
    (hr : EndoscopicWeightedIdentityRegular C) :
    ∀ x ∈ equisingularSupport L, C.E.integral C.stable x = C.invariant.integral x := by
  have hle : equisingularSupport L ≤ LinearMap.ker (C.E.integral C.stable - C.invariant.integral) := by
    refine iSup_le fun O => iSup_le fun ho => ?_
    have h := ((equisingularComparisonLaws L).2.2 t).1 C he hr O ho
    intro x hx
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr
      ((((sourceStabilityLaws M X).2.2 _ _).1 _).mp h x hx))
  exact fun _ hx => sub_eq_zero.mp (LinearMap.mem_ker.mp (hle hx))

private theorem nearby_stable {S : StableInputs t L} {B : LocalSystemB X}
    (hs : EquisingularSaturation L D.param) (he : S.Equisingular B) (hr : S.RegularStability B) :
    stableEquisingularSupport L S.levi ≤
      (stableDual X.tests (sourceRows X S.ambient)).comap (S.integral B) := by
  refine (decompose S.levi D.param hs).trans (iSup_le fun c => iSup_le fun hc => ?_)
  have h := ((equisingularComparisonLaws L).2.2 t).2 S B he hr _ hc
  exact (((sourceStabilityLaws M X).2.2 _ _).2 _).mp h

end UnipotentGerm

open UnipotentGerm in
theorem unipotentGermLaws : UnipotentGermLaws := by
  intro F _ _ _ _ _ X M t L D U hD _ _
  let : FiniteDimensional ℂ (LocalTests X.tests (regularNear X.tests U.index {U.c})) := U.finite
  refine ⟨fun R => ⟨input hD R, decompose R D.param⟩, ?_, ?_⟩
  · intro C P Q he hr hu ih ig H _ m htarget gE g hE hg
    have eq := nearby he hr
    have eu := (((sourceStabilityLaws M X).2.2 _ _).1 _).mp hu
    have hm := eventually_all.mpr (fun i : H => compare_term ih ig (m i) (htarget i))
    have h : ∀ᶠ x in D.near (equisingularSupport L), x ∈ Set.univ → gE x = g x := by
      refine eventually_eq_of_geometricAt (L := regularNear X.tests U.index {U.c})
        (d := gE) (d' := g) (fun x => U.distributions_eq.le (hE.mem x))
        (fun x => U.distributions_eq.le (hg.mem x)) ?_
      intro f
      filter_upwards [D.eventually_mem _, hm, hE.2 f, hg.2 f] with x hx hx' ha hb _
      have ho : D.ordinary x ∈ sourceOver M {1} := by rw [← hD]; exact D.ordinary_mem x
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
        eq x hx, eu _ ho, hx'] at ha hb
      exact add_right_cancel (ha.symm.trans hb)
    exact h.mono fun x hx => ⟨hx (mem_univ x), hg.mem x⟩
  · intro S B P Q hs he hr st ih ig H _ m htarget g hg
    let : FiniteDimensional ℂ (LocalTests M.tests (regularNear M.tests D.index {D.c})) := D.finite
    have hm := eventually_all.mpr (fun i : H => stable_term ih ig B (m i) (htarget i))
    have hu := (eventually_stable_germ M.tests (sourceRows M S.levi) D.index {D.c}
      (shalikaProjection_represents M.tests D.index {D.c})).filter_mono
      (show D.near (stableEquisingularSupport L S.levi) ≤ nearClasses M.tests D.index {D.c}
        from inf_le_left)
    have h : ∀ᶠ x in D.near (stableEquisingularSupport L S.levi),
        g x ∈ stableDual X.tests (sourceRows X S.ambient) := by
      apply eventually_kills_subspace (g := g) (L := regularNear X.tests U.index {U.c})
        (by rintro _ ⟨x, rfl⟩; exact U.distributions_eq.le (hg.mem x))
      intro f hf
      filter_upwards [D.eventually_mem _, hu, hm, hg.2 f] with x hx ho hp hrow
      have h₁ : S.integral B x ∈ stableDual X.tests (sourceRows X S.ambient) :=
        nearby_stable hs he hr hx
      have hv : D.ordinary x ∈ D.param.inputs S.levi D.c := by
        rw [← input hD, ← hD]
        exact ⟨D.ordinary_mem x, ho hx.2⟩
      have h₂ := st ⟨D.ordinary x, hv⟩
      have h₃ := Submodule.sum_mem (stableDual X.tests (sourceRows X S.ambient))
        (t := Finset.univ) (fun i _ => hp i)
      have hz := (Submodule.mem_dualAnnihilator _).mp
        ((stableDual X.tests (sourceRows X S.ambient)).add_mem h₂ h₃) f hf
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply] at hrow hz
      rw [(Submodule.mem_dualAnnihilator _).mp h₁ f hf, hz, add_zero] at hrow
      exact hrow.symm
    exact h.mono fun x hx => ⟨hg.mem x, hx⟩

end Langlands.Stabilization.Local.Weighted
