import Langlands.Stabilization.Geometric.LeviCorrespondence
import Langlands.Stabilization.Ordinary.Spectral.InvariantTransfer
import Langlands.Stabilization.Vanishing.GlobalVanishing

/-! The spectral extension sum and the global vanishing input at a level. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical
open Langlands.Stabilization.Geometric Langlands.Stabilization.Vanishing

namespace Langlands.Stabilization.Ordinary.Spectral.InvariantInduction.Site

universe a b c e v w r

variable {F : Type} [Field F] [NumberField F] (X : Site.{a,b,c} F)
    {E : Type e} (D : LeviExtensionSum.{e,v,w,r} E)

theorem placesNonempty : Nonempty ↥X.level.V := by
  obtain ⟨p⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
  exact ⟨⟨.inl p, X.admissible.infinite_mem p⟩⟩

/-- Levi inclusions on the star group. The extra local value for a
quasisplit source supplies the invariant side of the spectral (6.3). -/
structure StarLevis where
  obj : D.Star → GroupScheme (Spec (CommRingCat.of F))
  map : ∀ R, obj R ⟶ X.S.twist.star.G
  levi : ∀ R, IsLeviIn (map R)
  quasi : X.S.G.toMultipleGroup.IsQuasiSplit → ∀ R, ComesFrom X.S.twist (map R)
  invariant : X.S.G.toMultipleGroup.IsQuasiSplit → ∀ R d, D.Index R d → X.Test →ₗ[ℂ] ℂ

namespace StarLevis

variable {X D} (L : X.StarLevis D) (f : X.Test)

/-- The proper extension sum is the whole endoscopic value in the
nonquasisplit case. In the other case the stable value is the residual. -/
def correspondence : LeviCorrespondence X.S.G D where
  twist := X.S.twist
  obj := L.obj
  map := L.map
  levi := L.levi
  I R d φ := if h : X.S.G.toMultipleGroup.IsQuasiSplit then L.invariant h R d φ f else D.B R d φ
  S R d φ := if h : X.S.G.toMultipleGroup.IsQuasiSplit then
    L.invariant h R d φ f - D.B R d φ else 0

theorem formula : (L.correspondence f).LocalFormula := by
  intro R d φ
  by_cases h : X.S.G.toMultipleGroup.IsQuasiSplit <;> simp [correspondence, h]

/-- Compare one datum of the extension sum with the marked elliptic
parameters in (9.15). The spectral labels map to the fixed stable indices. -/
structure Realization (R : D.Star) (d : D.Datum R) where
  datum : LeviDatum X.data.ζ X.level.V (L.map R)
  source : SourceTests X.S X.data.ζ X.level.V
  cover : ZCover X.S
  marking : Marking datum source cover
  tests : GlobalTests source X.model.tests
  series : SpectralInduction marking
  split : letI := X.placesNonempty; StableSplitting series
  parameter : D.Index R d → ↥datum.indices.spectral.Φ
  embed : D.Extension R d ↪ ↥marking.support
  weight : ∀ j, D.extensionWeight R d j = (marking.weight (embed j) : ℂ)

namespace Realization

variable {L} {R : D.Star} {d : D.Datum R} (T : L.Realization R d)

/-- Evaluate a lower stable form on the transferred class, using zero at
irrelevant parameters as in `StableInduction.summand`. -/
def auxiliary (φ : D.Index R d) (p : ↥T.marking.support) : ℂ :=
  if h : (T.marking.family p).group.IsRelevant then
    T.series.stable p p.property h (T.parameter φ)
      ((T.series.transfer p p.property h).toStable (T.tests.extend (X.model.realize f)))
  else 0

theorem summand (φ : D.Index R d) (p : ↥T.marking.support) :
    T.series.summand (T.parameter φ) p (T.tests.extend (X.model.realize f)) =
      (T.marking.weight p : ℂ) * T.auxiliary f φ p := by
  by_cases h : (T.marking.family p).group.IsRelevant <;>
    simp [StableInduction.summand, auxiliary, p.property, h]

/-- Equality at retained extensions and zero contribution from omitted
marked parameters are required separately. -/
structure Matches : Prop where
  value : ∀ φ j, D.value R d j φ = T.auxiliary f φ (T.embed j)
  omitted : ∀ φ p, p ∉ Set.range T.embed → (T.marking.weight p : ℂ) * T.auxiliary f φ p = 0

theorem eq_form (h : T.Matches f) (φ : D.Index R d) :
    D.B R d φ = spectralForm T.tests T.series (T.parameter φ) (X.model.realize f) := by
  let := D.finiteExtension R d
  let := Fintype.ofFinite (D.Extension R d)
  let g := fun p : ↥T.marking.support => (T.marking.weight p : ℂ) * T.auxiliary f φ p
  calc
    D.B R d φ = ∑ j, g (T.embed j) := by
      simp only [LeviExtensionSum.B, finsum_eq_sum_of_fintype, g, T.weight, h.value]
    _ = ∑ p ∈ Finset.univ.map T.embed, g p := (Finset.sum_map _ T.embed g).symm
    _ = ∑ p, g p := by
      refine Finset.sum_subset (Finset.subset_univ _) (fun p _ hp => h.omitted φ p ?_)
      rintro ⟨j, rfl⟩
      exact hp (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    _ = ∑ p ∈ T.marking.support,
        T.series.summand (T.parameter φ) p (T.tests.extend (X.model.realize f)) := by
      rw [← Finset.sum_attach T.marking.support]
      exact Finset.sum_congr rfl fun p _ => (T.summand f φ p).symm
    _ = _ := by
      simp only [spectralForm, StableInduction.form, StableInduction.total,
        LinearMap.comp_apply, LinearMap.sum_apply]

/-- The global vanishing statement at the same inclusions, places,
marking, tests and character. -/
def GlobalInput (hi : ¬ X.S.G.toMultipleGroup.IsQuasiSplit)
    (hm : ¬ ComesFrom X.S.twist (L.map R)) : Prop :=
  letI := X.placesNonempty
  GlobalVanishingStatement (L.map R) hi hm (P := T.marking) T.tests

theorem zero {hi : ¬ X.S.G.toMultipleGroup.IsQuasiSplit}
    {hm : ¬ ComesFrom X.S.twist (L.map R)}
    (h : T.Matches f) (hv : T.GlobalInput hi hm) (φ : D.Index R d) :
    D.B R d φ = 0 := by
  rw [T.eq_form f h φ]
  exact hv.2 T.series T.split (T.parameter φ) (X.model.realize f)

end Realization

/-- On a noncorresponding Levi, identify the extension values term by
term before using the spectral part of global vanishing. -/
theorem vanishing
    (h : ∀ R, ∀ hm : ¬ ComesFrom X.S.twist (L.map R), ∀ d,
      ∃ T : L.Realization R d, T.Matches f ∧ T.GlobalInput (fun hq => hm (L.quasi hq R)) hm) :
    (L.correspondence f).VanishingInput := by
  intro R hm d φ
  have hi : ¬ X.S.G.toMultipleGroup.IsQuasiSplit := fun hq => hm (L.quasi hq R)
  obtain ⟨T, ht, hv⟩ := h R hm d
  simpa only [correspondence, dite_eq_right hi] using T.zero f ht hv φ

end StarLevis

end Langlands.Stabilization.Ordinary.Spectral.InvariantInduction.Site
