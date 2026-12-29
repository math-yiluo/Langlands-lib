import Langlands.Stabilization.Geometric.OrdinaryRecursion
import Langlands.Stabilization.Geometric.InvariantExtractionProof
import Langlands.Stabilization.Geometric.RealizedTransfersProof

/-! # Construction and comparison of the ordinary geometric coefficients -/

noncomputable section

open Langlands.Global
open scoped Classical

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type} [Field F] [NumberField F]

private theorem GeometricSetting.Realized.matches {A : GeometricSetting F}
    {P : ProperTransfers.{0,0,0,0} A.D} (h : A.Realized P) : P.Matches := by
  obtain ⟨S, Z, ζ, V, T, D, R, hi, he, hp⟩ := h
  have eq := congrArg (fun X : Σ B : GeometricSetting F, ProperTransfers.{0,0,0,0} B.D =>
    X.2.Matches) hp
  exact eq.mpr (realizedTransfers R hi he).1

namespace OrdinaryFamily

variable {A : OrdinaryFamily F} {a : A.Coordinates}

private theorem Inputs.uniqueCoordinates (H : A.Inputs) : ∃! a, A.Extracts a := by
  have one (i : ↥A.settings) (k : GeometricRange) :
      ∃! q : ∀ p, i.val.D.gamma p →₀ ℂ,
        (∀ h, i.val.D.Recovers k (A.form i k h) q) ∧
        (¬ i.val.UsesRange (A.large i.val.V) k → q = 0) := by
    by_cases h : i.val.UsesRange (A.large i.val.V) k
    · have hk : k = orbital ∨
          (i.val.T.IsHecke ∧ ∃ v : FinitePlace F, Sum.inr v ∈ i.val.V) :=
        h.imp_right fun hv => ⟨H.hecke i, hv.2⟩
      obtain ⟨q, hq, hu⟩ := (invariantExtraction i.val.D k (H.normalized i) hk).2
        (A.form i k h) (H.expansion i k h)
      exact ⟨q, ⟨fun _ => hq, fun hn => (hn h).elim⟩, fun y hy => hu y (hy.1 h)⟩
    · exact ⟨0, ⟨fun hp => (h hp).elim, fun _ => rfl⟩, fun _ hy => hy.2 h⟩
  refine ⟨fun i k => (one i k).choose, fun i k => (one i k).choose_spec.1, ?_⟩
  intro y hy
  funext i k
  exact (one i k).choose_spec.2 _ (hy i k)

private theorem Extracts.systemInputs (ha : A.Extracts a) (H : A.Inputs) : (A.system a).Inputs := by
  intro i
  refine ⟨?_, ?_, H.bounded i⟩
  · intro k
    by_cases h : i.val.UsesRange (A.large i.val.V) k
    · exact ((ha i k).1 h).1
    · change i.val.T.LocallyFinite {p | a i k p ≠ 0}
      rw [(ha i k).2 h]
      intro X _
      simp
  · intro γ hγ
    by_cases h : i.val.UsesRange (A.large i.val.V) elliptic
    · exact ((ha i elliptic).1 h).2.1.1.2 rfl γ hγ
    · change a i elliptic γ.1 γ.2 ≠ 0 at hγ
      simp [(ha i elliptic).2 h] at hγ

private theorem Extracts.criteria (ha : A.Extracts a) (i : ↥A.settings)
    (b : (A.system a).Lower i) (k : GeometricRange) (h : i.val.UsesRange (A.large i.val.V) k)
    (E : Set i.val.D.Γ) (L : Set i.val.D.ΔE) :
    let C := (A.system a).families i b
    C.ExpandsOn k E L → (C.CoefficientsAgree k E ↔ C.FormsAgree k) →
      (∀ hG, C.OffStableZero k L ↔ C.ResidualStable k hG) → A.Criteria i k h C E L := by
  intro C hex hc hs
  have hi (f : ↥(k.tests i.val.T)) : C.invariantForm k f.val = A.form i k h f :=
    (((ha i k).1 h).2.2.1 f).symm
  refine ⟨hex, hi, hc.trans ⟨?_, ?_⟩, hs⟩
  · exact fun hf f => (hf f.val f.property).trans (hi f)
  · exact fun hf f hmem => (hf ⟨f, hmem⟩).trans (hi ⟨f, hmem⟩).symm

private theorem fromEllipticCriteria (i : GeometricSetting F)
    (C : CoefficientFamilies.{0,0,0,0} i.D) (hc : C.EllipticCriteria) :
    (C.CoefficientsAgree elliptic C.ΓEell ↔ C.FormsAgree elliptic) ∧
      ∀ hG, C.OffStableZero elliptic C.ΔEell ↔ C.ResidualStable elliptic hG := by
  obtain ⟨hg, hd, _⟩ := (localization i.D).2.2 (i.ζ.weylConstant i.V)
  constructor
  · exact Iff.trans ⟨fun h γ hγ ha => h γ hγ ((hg γ).mp ha),
      fun h γ hγ ha => h γ hγ ((hg γ).mpr ha)⟩ hc.1
  · intro hG
    refine Iff.trans ⟨?_, ?_⟩ (hc.2 hG)
    · exact fun h δ hδ ha hn => h δ hδ ((hd δ).mp ha) fun hmem => hn ⟨hδ, hmem⟩
    · exact fun h δ hδ ha hn => h δ hδ ((hd δ).mpr ha) fun hmem => hn hmem.2

private theorem Extracts.conclusions (ha : A.Extracts a) (H : A.Inputs) : A.Conclusions a := by
  let P := A.system a
  have hp : P.Inputs := ha.systemInputs H
  have hm : ∀ i, (P.transfers i).Matches := fun i => (H.realized i).matches
  obtain ⟨hu, hcrit⟩ := (heckeGeometricCriteria.{0,0,0,0} (F := F)).2 P hp hm H.global
  obtain ⟨hrank, hind⟩ := coefficientInduction P
  refine ⟨hp, hm, hrank, hu, ?_⟩
  intro b hb
  obtain ⟨he, ho⟩ := hcrit b hb
  refine ⟨((hind hp).2 b hb).1, ?_, ?_⟩
  · intro i h
    have hv := (h.resolve_left (by intro heq; cases heq)).2
    have hc := ((he i).2.2 (H.normalized i) (H.hecke i) hv).2
    obtain ⟨hae, hbe⟩ := fromEllipticCriteria i.val (P.families i (b i)) hc
    exact ha.criteria i (b i) elliptic h _ _ (he i).2.1 hae hbe
  · intro L hi hl ht i
    obtain ⟨hex, hc⟩ := ho L hi hl ht i
    exact ha.criteria i (b i) orbital (Or.inl rfl) _ _ hex (hc (H.normalized i)).1
      (hc (H.normalized i)).2

end OrdinaryFamily

theorem ordinaryRecursion : OrdinaryRecursionStatement := by
  intro F _ _ A H
  exact ⟨H.uniqueCoordinates, fun _ ha => ha.conclusions H⟩

end Langlands.Stabilization.Geometric
