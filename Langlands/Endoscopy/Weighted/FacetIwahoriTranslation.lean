import Langlands.Endoscopy.Weighted.FacetIwahoriMinimal
import Langlands.Endoscopy.Weighted.FacetRestrictedHeightProof
import Langlands.Endoscopy.Weighted.FacetNormalization

/-! # Translation lifts via heights in the minimal Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open Langlands.Ngo.Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 120000

variable {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v l : ToralPoint D ℚ}

namespace Transport.Restricts

theorem rationalDirection_iff {s : Transport S k} {h : S ⊆ R}
    (hs : t.Restricts s h) : s.RationalDirection l ↔ t.RationalDirection l := by
  simp only [RationalDirection, hs.weight]

/-- Restricting to minimal roots leaves no further root to remove. -/
theorem minimalRoots_eq {s : Transport t.minimalRoots k} {h : t.minimalRoots ⊆ R}
    (hs : t.Restricts s h) : s.minimalRoots = t.minimalRoots := by
  ext b
  exact ⟨fun hb => hb.1, fun hb => ⟨hb, fun c hc => hb.2 c (hs.rationalDirection_iff.mp hc)⟩⟩

/-- The translations computed in the minimal Levi are the ambient ones. -/
theorem translations_eq {s : Transport t.minimalRoots k} {h : t.minimalRoots ⊆ R}
    (hs : t.Restricts s h) : s.translations = t.translations := by
  simp only [translations, leviRelations, hs.minimalRoots_eq, hs.rationalDirection_iff, hs.weight]

end Transport.Restricts

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {W : Words I} {N : ℕ}
  {M : Chart t.minimalRoots P} {h : t.minimalRoots ⊆ R} {j : M.G ⟶ C.G}

namespace Chart.Restricts

/-- The heights of a rational point of the minimal Levi determine a rational direction. -/
theorem exists_height_direction (hj : C.Restricts M h j) (ht : C.Realizes t)
    (m : rationalPoints M.G) :
    ∃ l : ToralPoint D ℚ, t.RationalDirection l ∧
      ∀ χ, valuationHeight M.G m χ = (l (LeviHeight.restrict M.p M.L χ) : ℝ) := by
  let δ : rationalCharacters M.G →+ ℚ :=
    -((Int.castAddHom ℚ).comp (rationalCharacterValuation M.G m).toAdd)
  obtain ⟨l, -, hl, he⟩ := restrictedHeightStatement t ht h j hj δ
  refine ⟨l, hl, fun χ => ?_⟩
  rw [he]
  simp [valuationHeight, δ]

/-- An invariant direction pairs trivially with all roots of the minimal Levi. Its height
identity, together with preservation of the geometric bounds, gives a translation. -/
theorem carries_add_of_height (hj : C.Restricts M h j)
    (hB : SubsystemBoundsStatement.{i,x,y,r,u}) (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hW : C.NormalizedBy W) (ht : C.Realizes t)
    (hl : t.RationalDirection l) {m : rationalPoints M.G}
    (he : ∀ χ, valuationHeight M.G m χ = (l (LeviHeight.restrict M.p M.L χ) : ℝ))
    (hv : t.Position v)
    (hb : ∀ d X, M.splitBound v d (M.geometricAdjoint m X) ↔ M.splitBound v d X) :
    C.Carries v (v + l) (rationalPoints.map j m) := by
  have hm : M.Carries v (v + l) m := by
    constructor
    · intro χ
      rw [add_sub_cancel_left]
      exact he χ
    · intro d X
      have hz : ∀ a : t.minimalRoots, l (D.datum.root a) = 0 :=
        fun a => a.property.2 l hl
      exact (SubsystemMotion.splitBound_add_iff M hz d _).trans (hb d X)
  exact ⟨SubsystemMotion.height_map hj hm.height, hB hp hr W t hW ht h j hj v (v + l) hv
    (SubsystemMotion.position_add hv hl) m hm⟩

/-- Both directions of the centralizer comparison, retaining the height identity and the
point in the minimal Levi. The two local hypotheses concern just this Levi chart. -/
theorem translation_lifts (hj : C.Restricts M h j)
    (hB : SubsystemBoundsStatement.{i,x,y,r,u}) (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hW : C.NormalizedBy W) (ht : C.Realizes t)
    {s : Transport t.minimalRoots k} (hs : t.Restricts s h)
    (hH : ∀ l, s.RationalDirection l → (∀ a : t.minimalRoots, l (D.datum.root a) = 0) →
      ((∃ m : rationalPoints M.G, ∀ χ, valuationHeight M.G m χ =
        (l (LeviHeight.restrict M.p M.L χ) : ℝ)) ↔ l ∈ s.translations))
    (hA : ∀ v, s.Position v → ∀ (m : rationalPoints M.G) d X,
      M.splitBound v d (M.geometricAdjoint m X) ↔ M.splitBound v d X) :
    (∀ l ∈ t.translations, ∃ m : rationalPoints M.G,
      (∀ χ, valuationHeight M.G m χ = (l (LeviHeight.restrict M.p M.L χ) : ℝ)) ∧
      ∀ v, t.Position v → C.Carries v (v + l) (rationalPoints.map j m)) ∧
    (∀ m : rationalPoints M.G, ∃ l ∈ t.translations,
      (∀ χ, valuationHeight M.G m χ = (l (LeviHeight.restrict M.p M.L χ) : ℝ)) ∧
      ∀ v, t.Position v → C.Carries v (v + l) (rationalPoints.map j m)) := by
  have height_iff (l : ToralPoint D ℚ) (hl : t.RationalDirection l) :
      (∃ m : rationalPoints M.G, ∀ χ, valuationHeight M.G m χ =
        (l (LeviHeight.restrict M.p M.L χ) : ℝ)) ↔ l ∈ t.translations := by
    rw [← hs.translations_eq]
    exact hH l (hs.rationalDirection_iff.mpr hl) fun a => a.property.2 l hl
  constructor
  · intro l hl
    obtain ⟨m, hm⟩ := (height_iff l hl.1).mpr hl
    exact ⟨m, hm, fun v hv => hj.carries_add_of_height hB hp hr hW ht hl.1 hm hv
      (hA v (hs.position hv) m)⟩
  · intro m
    obtain ⟨l, hl, hm⟩ := hj.exists_height_direction ht m
    exact ⟨l, (height_iff l hl).mp ⟨m, hm⟩, hm,
      fun v hv => hj.carries_add_of_height hB hp hr hW ht hl hm hv (hA v (hs.position hv) m)⟩

end Chart.Restricts

end Langlands.Endoscopy.Weighted.Facet
