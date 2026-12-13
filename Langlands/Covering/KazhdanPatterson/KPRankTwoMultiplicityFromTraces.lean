import Langlands.Covering.KazhdanPatterson.KPDiscretePacketDecomposition
import Langlands.Covering.KazhdanPatterson.KPRankTwoDiscreteTraceComparisonStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoCentralCharacterAgreementStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoStrongMultiplicityOneStatement
import Langlands.Representation.Character.ProductTraceMultiplicityOne

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open Langlands.HarmonicAnalysis MeasureTheory.Measure

/-- Even allowing the zero distribution on the right, at most one summand occurs. -/
theorem HasSimpleProductTrace.subsingleton (P : Type) [Fintype P] (G : P → Type) [∀ v, Group (G v)]
    [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
    [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, TotallyDisconnectedSpace (G v)]
    [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    (μ : ∀ v, Measure (G v)) [∀ v, IsHaarMeasure (μ v)]
    (ι : Type) (U : ι → P → Type) [∀ i v, AddCommGroup (U i v)]
    [∀ i v, Module ℂ (U i v)] (π : ∀ i v, Representation ℂ (G v) (U i v))
    (hπ : ∀ i v, IsAdmissible (π i v))
    (hi : ∀ i v, (π i v).IsIrreducible) (hs : HasSimpleProductTrace P G μ ι U π hπ) :
    Subsingleton ι := by
  constructor
  intro i j
  rcases hs with hz | ⟨W, aW, mW, τ, ht, ht', hsum⟩
  · let r : ι ⊕ Unit → ι := Sum.elim id (fun _ => i)
    have he (f : ∀ v, SchwartzBruhat (G v)) :
        HasSum (fun a => ∏ v, Character.distribution (μ v) (π (r a) v) (hπ (r a) v) (f v))
          (∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f v)) := by
      let z := ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f v)
      have h : HasSum (fun _ : Unit => z) z := by simp
      simpa only [zero_add] using HasSum.sum (a := 0) (b := z)
        (f := fun a => ∏ v, Character.distribution (μ v) (π (r a) v) (hπ (r a) v) (f v)) (hz f) h
    obtain ⟨a, ha, _⟩ := Character.productTraceMultiplicityOne P G μ (U i) (π i) (hπ i)
      (ι ⊕ Unit) (fun b => U (r b)) (fun b => π (r b)) (fun b => hπ (r b))
      (hi i) (fun b => hi (r b)) he
    exact False.elim (Sum.inl_ne_inr ((ha (.inl i)).trans (ha (.inr ())).symm))
  · obtain ⟨a, ha, _⟩ := Character.productTraceMultiplicityOne P G μ W τ ht ι U π hπ ht' hi hsum
    exact (ha i).trans (ha j).symm

/-- The Hilbert-space and character separation steps in rank-two multiplicity one. -/
def KPRankTwoMultiplicityFromTracesStatement : Prop :=
  KPRankTwoCentralCharacterAgreementStatement → KPRankTwoDiscreteTraceComparisonStatement →
    KPRankTwoStrongMultiplicityOneStatement

set_option maxHeartbeats 3200000 in
/-- Decompose the spectrum with fixed outside components, count the summands,
then use irreducibility to identify the two given subspaces. -/
theorem kpRankTwoMultiplicityFromTraces : KPRankTwoMultiplicityFromTracesStatement := by
  classical
  intro hcent htrace K _ _ _ n _ hζ hc ρ J hJ s hs hcoeff hTor _ _ hopen hπ
    ε hε ν hν hne hfin V V' hV hV' hcommon
  obtain ⟨χ, hχ, hχa, hχV, hχV'⟩ := hcent K n hζ hc ρ J hJ s hs hcoeff hTor hopen hπ
    ε hε ν hν hne hfin V V' hV hV' hcommon
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs
  let central := fun X : Submodule ℂ (Lp ℂ 2 ν) =>
    ∀ z : Subgroup.center D.cocycle.Extension, ∀ w ∈ X, kpL2RightAction ν hν z.val w = (χ z : ℂ) • w
  let common := fun (v : HeightOneSpectrum (𝓞 K)) (X : Submodule ℂ (Lp ℂ 2 ν)) =>
      ∃ (Wt : Type) (_ : AddCommGroup Wt) (_ : Module ℂ Wt)
        (τt : Representation ℂ (kpFinitePlaceTwistedCocycle hζ v 0 hc ρ).Extension Wt)
        (Dv : LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v 0 hc ρ))),
        @IsHomeomorph _ _ _ Dv.topology
          ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v 0 hc ρ hJ s hs).trans
            (kpFinitePlaceTwistedCoverEquiv hζ v 0 hc ρ).symm) ∧
        τt.IsIrreducible ∧ (letI := Dv.topology; IsAdmissible τt) ∧
        IsKPL2RightTranslationIsotypic ν hν τt
          (kpFinitePlaceTwistedAdelicEmbedding hζ v 0 hc ρ hJ s hs) V ∧
        IsKPL2RightTranslationIsotypic ν hν τt
          (kpFinitePlaceTwistedAdelicEmbedding hζ v 0 hc ρ hJ s hs) X
  have hf := eventually_cofinite.mp (show ∀ᶠ v in cofinite, common v V' from hcommon)
  let T := hf.toFinset
  have ht (v) (hv : v ∉ T) : common v V' := by
    by_contra hn
    exact hv (hf.mem_toFinset.mpr hn)
  have htV (v) (hv : v ∉ T) : common v V := by
    obtain ⟨W, a, m, τ, B, hb, hi, ha, h, _⟩ := ht v hv
    exact ⟨W, a, m, τ, B, hb, hi, ha, h, h⟩
  obtain ⟨S, hTS, hS⟩ := htrace K n hζ hc ρ J hJ s hs hcoeff hTor hopen hπ ε hε
    ν hν hne hfin χ hχ hχa V hV hχV T htV
  let packet := {X | IsKPDiscreteAutomorphicRepresentation ν hν ε X ∧ central X ∧
    ∀ v ∉ S, common v X}
  have hv : V ∈ packet := ⟨hV, hχV, fun v h => htV v (mt (@hTS v) h)⟩
  have hv' : V' ∈ packet := ⟨hV', hχV', fun v h => ht v (mt (@hTS v) h)⟩
  have hnorm (g) (x) : ‖kpL2RightAction ν hν g x‖ = ‖x‖ := (kpL2RightTranslate ν hν g).norm_map x
  have hstable : ∀ X ∈ packet, ∀ Y, Analysis.IsIrreducibleSubrepresentation (kpL2RightAction ν hν) Y →
      ∀ F : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν,
        (∀ g x, F (kpL2RightAction ν hν g x) = kpL2RightAction ν hν g (F x)) →
        (∀ x ∈ X, ‖F x‖ = ‖x‖) → X.map F.toLinearMap = Y → Y ∈ packet := by
    rintro X ⟨hx, hcx, hox⟩ Y hy F hF hn rfl
    refine ⟨⟨?_, hy⟩, ?_, ?_⟩
    · rintro _ ⟨x, h, rfl⟩ a
      change kpL2RightAction ν hν _ (F x) = _ • F x
      rw [← hF, hx.1 h a, map_smul]
    · rintro z _ ⟨x, h, rfl⟩
      change kpL2RightAction ν hν _ (F x) = _ • F x
      rw [← hF, hcx z x h, map_smul]
    · intro v h
      obtain ⟨W, a, m, τ, B, hb, hi, ha, h1, h2⟩ := hox v h
      exact ⟨W, a, m, τ, B, hb, hi, ha, h1, h2.map_isometry F hF hn⟩
  obtain ⟨A, hVA, ha, ho, hd⟩ := exists_orthogonal_packet (kpL2RightAction ν hν) hnorm
    packet (fun _ h => h.1.2) hstable hv
  obtain ⟨B, _, μ, hμ, U, aU, mU, π, had, hl, hsum⟩ := hS A hVA ha ho hd
  let G := fun v : S => (kpFinitePlaceTwistedCocycle hζ v.1 0 hc ρ).Extension
  let _ : ∀ v, TopologicalSpace (G v) := fun v => (B v).topology
  have : ∀ v, IsTopologicalGroup (G v) := fun v => (B v).isTopologicalGroup
  have : ∀ v, T2Space (G v) := fun v => (B v).t2Space
  have : ∀ v, LocallyCompactSpace (G v) := fun v => (B v).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    let F := (HeightOneSpectrum.adicAbv K v.1).Completion
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
    exact (B v).totallyDisconnectedSpace
  let _ : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  have hsub := HasSimpleProductTrace.subsingleton S G μ A U π had (fun i v => (hl i v).2) hsum
  have hle : V' ≤ V := by
    refine (hd V' hv').trans (Submodule.topologicalClosure_minimal _ (sSup_le ?_) hV.2.1)
    intro Y hy
    exact (congrArg Subtype.val (hsub.elim (⟨Y, hy⟩ : A) ⟨V, hVA⟩)).le
  exact (hV.2.2.2.2 V' hle hV'.2.1 hV'.2.2.2.1).resolve_left hV'.2.2.1

end Langlands.KazhdanPatterson
