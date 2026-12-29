import Langlands.Stabilization.Geometric.AuxiliaryResiduals
import Langlands.Stabilization.Geometric.OrdinaryLevelsProof

/-! # Evaluating the full residual distributions on the auxiliary groups -/

noncomputable section

open Langlands.Global
open scoped Classical

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}

private theorem allowed_of_eval {k : GeometricRange} {f : T.space} (hf : f ∈ k.tests T)
    {δ : D.ΔE} (hn : D.endoscopic δ f ≠ 0) : k.allowed δ.1 := by
  cases k with
  | orbital => trivial
  | elliptic =>
    have h : ¬ Disjoint (T.support f) (ζ.locus V δ.1) :=
      fun hd => hn ((localization D).1 _ _ f hd)
    obtain ⟨y, hy, s, hs, hsy⟩ := Set.not_disjoint_iff.mp h
    obtain ⟨j, t, he, _⟩ := s.property
    have hx : s.val.Nonempty := by rw [he]; exact ⟨_, Z.mem_orbit (Z.domain V) j t⟩
    obtain ⟨x, hx⟩ := hx
    change G.AdmissibleSet V (T.support f) at hf
    apply Admissible.mono hf
    rintro _ ⟨z, hz, rfl⟩
    have hw := ζ.weylConstant V
    exact ⟨y, hy, (hw _ _ hs x hx y ⟨s, hs, hsy⟩).symm.trans (hw _ _ hs x hx z hz)⟩

private theorem stable_sum {C : CoefficientFamilies.{0,0,0,0} D} {k : GeometricRange}
    {E : Set D.Γ} {L : Set D.ΔE} (hex : C.ExpandsOn k E L) (hb : C.OffStableZero k L)
    (hq : G.toMultipleGroup.IsQuasiSplit) {g : T.space} (hg : g ∈ k.tests T) :
    C.residualForm k hq g = ∑ᶠ d : ↥D.Δ, C.residualTerm k g d.val := by
  have hmem (δ) (hn : C.residualTerm k g δ ≠ 0) : δ ∈ L ∧ δ ∈ D.Δ := by
    have hr := left_ne_zero_of_mul hn
    have hδ := hex.1.2.2 hq δ hr
    exact ⟨hδ, Classical.byContradiction fun hd =>
      hr (hb δ hδ (allowed_of_eval hg (right_ne_zero_of_mul hn)) hd)⟩
  rw [hex.2.2.2.2.2 hq g, finsum_set_coe_eq_finsum_mem, finsum_mem_def, finsum_mem_def]
  apply finsum_congr
  intro δ
  by_cases hn : C.residualTerm k g δ = 0
  · simp [Set.indicator, hn]
  · rw [Set.indicator_of_mem (hmem δ hn).1, Set.indicator_of_mem (hmem δ hn).2]

private theorem lower_eq (B : CoefficientCase.{0,0,0,0} F) {e : B.C.proper.reps.Index}
    {C : CoefficientFamilies.{0,0,0,0} (B.C.proper.aux e).basis} (hu : B.Uses e C)
    {k : GeometricRange} {E : Set (B.C.proper.aux e).basis.Γ}
    {L : Set (B.C.proper.aux e).basis.ΔE} (hex : C.ExpandsOn k E L) (hb : C.OffStableZero k L)
    {g : (B.C.proper.aux e).tests.space} (hg : g ∈ k.tests (B.C.proper.aux e).tests) :
    B.C.lowerForm k e g = C.residualForm k (B.C.proper.aux e).quasiSplit g := by
  rw [stable_sum hex hb _ hg]
  apply finsum_congr
  intro d
  unfold CoefficientFamilies.lowerTerm CoefficientFamilies.residualTerm
  cases k with
  | orbital => rw [(hu d).2.1]; rfl
  | elliptic =>
    rw [(hu d).2.2]
    by_cases he : (B.C.proper.aux e).basis.endoscopic d.val g = 0
    · rw [he, mul_zero, mul_zero]
    · let Q := B.C.proper.aux e
      have ha := (((localization Q.basis).2.2 (Q.character.weylConstant B.V)).2.1 d.val).mpr
        (allowed_of_eval hg he)
      rw [ite_eq_left ha]
      rfl

namespace OrdinaryFamily.Solution

variable {A : OrdinaryFamily F} {U : A.Solution}
    {i : ↥A.settings} {k : GeometricRange}

private theorem identifies [DecidableEq (Place F)] (hc : A.Conclusions U.a)
    (hd : ∀ D : U.Levels, D.Conclusions)
    (h : i.val.UsesRange (A.large i.val.V) k)
    (hl : k = orbital → Nonempty U.Levels) (hs : U.StableBelow i k) : U.IdentifiesBelow i k := by
  intro e g hg
  let m := (A.system U.a).next i e
  cases k with
  | orbital =>
    obtain ⟨D⟩ := hl rfl
    obtain ⟨_, _, _, _, _, _, _, ht⟩ := (hd D).2 m
    exact lower_eq (U.problem i) (U.solves i e) ht.1
      ((ht.2.2.2 ((A.transfers i).aux e).quasiSplit).mpr (hs e)) hg
  | elliptic =>
    -- Passing to the auxiliary setting preserves the set of places.
    have ht := (hc.2.2.2.2 U.b U.solves).2.1 m h
    exact lower_eq (U.problem i) (U.solves i e) ht.1
      ((ht.2.2.2 ((A.transfers i).aux e).quasiSplit).mpr (hs e)) hg

private theorem stable (hc : A.Conclusions U.a) (hi : U.IdentifiesBelow i k) :
    U.StableBelow i k := by
  intro e g hg hn
  change U.auxiliaryResidual i k e g = 0
  rw [← hi e g hg]
  have hf := (((hc.2.2.2.2 U.b U.solves).1 i).2 k).1
  exact ((properExpansion (U.problem i).C k hf.2.1 hf.2.2).2.2.1 e).2.1 g hn

private theorem matched (hc : A.Conclusions U.a) (hi : U.IdentifiesBelow i k) :
    U.MatchedExpansion i k := by
  intro f hf M
  have hm : (A.transfers i).Matches := hc.2.1 i
  constructor
  · have hex (e) : ∃ g ∈ k.tests ((A.transfers i).aux e).tests, ((A.transfers i).aux e).Match f g := by
      cases k with
      | orbital =>
        obtain ⟨g, hg⟩ := (hm e).1.1 f
        exact ⟨g, Submodule.mem_top, hg⟩
      | elliptic => exact (hm e).1.2 f hf
    choose g hg he using hex
    exact ⟨g, fun e => ⟨hg e, he e⟩⟩
  · intro g hg
    have hs := (((hc.2.2.2.2 U.b U.solves).1 i).2 k).1
    have he := ((geometricExpansion (U.problem i).C).1 k hs).2.2.2.2.1 hm f g (fun e => (hg e).2)
    refine he.trans (congrArg (· + _) (finsum_congr fun e => ?_))
    rw [hi e (g e) (hg e).1]
    rfl

end OrdinaryFamily.Solution

open OrdinaryFamily.Solution in
theorem auxiliaryResiduals : AuxiliaryResidualsStatement := by
  intro F _ _ _ A H U i k h hl
  obtain ⟨hc, hd⟩ := (ordinaryLevels A H).2.2 U
  have hi : U.StableBelow i k → U.IdentifiesBelow i k := identifies hc hd h hl
  exact ⟨⟨hi, stable hc⟩, fun hs => matched hc (hi hs)⟩

end Langlands.Stabilization.Geometric
