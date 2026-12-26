import Langlands.Endoscopy.Archimedean.StableCentralTypes
import Langlands.Endoscopy.Archimedean.CentralTraceProof
import Langlands.Endoscopy.Archimedean.FiniteTypeTransferProof
import Langlands.Endoscopy.Archimedean.OmegaTraceTwistProof

/-! # Bounded representatives of projections on auxiliary stable coordinates -/

noncomputable section
open Langlands.RealReductive Langlands.QuotientIntegration MeasureTheory

namespace Langlands.Endoscopy.Archimedean.CompactTransfer

open PW.Levi.Characters
open scoped Classical

namespace TraceModel

variable {A : Tests} {J : Type*} (M : TraceModel A J)

/-- Vanishing of one row of ordinary labels kills every linear combination
of evaluations on the corresponding eigendistributions. -/
theorem eigen_zero {f : A.test} {m : J} {t : A.test → ℂ}
    (ht : t ∈ eigenSpan M.C M.Φ m)
    (hz : ∀ x, M.coords.label x = m → M.coords.transform f x = 0) : t f = 0 := by
  obtain ⟨k, hk, he⟩ := (mem_eigenSpan_iff M.C M.Φ _ _).mp ht
  rw [he]
  exact Finset.sum_eq_zero fun x hx => mul_eq_zero_of_right _ (hz x (hk x hx))

/-- A surjection preserving the compact bounds in both directions permits
the use of ordinary cuts before passage to the quotient. -/
theorem descend {E : Target} (P : A.test →ₗ[ℂ] E.test) (hP : Function.Surjective P)
    (forward : ∀ Ω, ∃ Ω', ∀ f, A.bounded Ω f → E.toTests.bounded Ω' (P f))
    (backward : ∀ Ω', ∃ Ω, ∀ F, E.toTests.bounded Ω' F →
      ∃ f, A.bounded Ω f ∧ P f = F)
    (S : Spectrum E.Stable) (q : S.Label → J) (fin : ∀ m, {n | q n = m}.Finite)
    (vanish : ∀ f y, (∀ x, M.coords.label x = q (S.label y) → M.coords.transform f x = 0) →
      S.transform (E.ker.mkQ (P f)) y = 0) :
    S.TypeComparison E.Image ∧
    ∀ s : Finset J, ∃ Ω : Finset E.Types, ∀ u : E.Stable, ∃ F : E.test,
      E.toTests.bounded Ω F ∧ ∀ y, S.transform (E.ker.mkQ F) y =
        if q (S.label y) ∈ s then S.transform u y else 0 := by
  have project (s : Finset J) : ∃ Ω : Finset E.Types, ∀ u : E.Stable, ∃ F : E.test,
      E.toTests.bounded Ω F ∧ ∀ y, S.transform (E.ker.mkQ F) y =
        if q (S.label y) ∈ s then S.transform u y else 0 := by
    obtain ⟨Ω, hΩ⟩ := M.comparison.2 s
    obtain ⟨Ω', hΩ'⟩ := forward Ω
    refine ⟨Ω', fun u => ?_⟩
    obtain ⟨F, rfl⟩ := E.ker.mkQ_surjective u
    obtain ⟨f, rfl⟩ := hP F
    obtain ⟨g, keep, drop⟩ := M.allows s f
    obtain ⟨h, hh, he⟩ := hΩ g drop
    refine ⟨P h, hΩ' h hh, fun y => ?_⟩
    split
    · rename_i hy
      have hz := vanish (h - f) y fun x hx => by
        rw [map_sub, Pi.sub_apply, he, keep x (by rwa [hx]), sub_self]
      rw [map_sub, map_sub, map_sub, Pi.sub_apply] at hz
      exact sub_eq_zero.mp hz
    · rename_i hy
      exact vanish h y fun x hx => by rw [he, drop x (by rwa [hx])]
  refine ⟨⟨?_, ?_⟩, project⟩
  · intro Ω'
    obtain ⟨Ω, hΩ⟩ := backward Ω'
    obtain ⟨s, hs⟩ := M.comparison.1 Ω
    let t : Finset J := s
    have ht : (q ⁻¹' (t : Set J)).Finite := t.finite_toSet.preimage' fun m _ => fin m
    refine ⟨ht.toFinset, ?_⟩
    rintro _ ⟨F, hF, rfl⟩ y hy
    obtain ⟨f, hf, rfl⟩ := hΩ F hF
    exact vanish f y fun x hx => hs f hf x fun h =>
      hy (ht.mem_toFinset.mpr (show q (S.label y) ∈ t by rwa [← hx]))
  · intro t
    obtain ⟨Ω, hΩ⟩ := project (t.image q)
    refine ⟨Ω, fun u hu => ?_⟩
    obtain ⟨F, hF, he⟩ := hΩ u
    refine ⟨E.ker.mkQ F, ⟨F, hF, rfl⟩, ?_⟩
    funext y
    rw [he]
    split
    · rfl
    · rename_i hy
      exact (hu y fun m => hy (Finset.mem_image_of_mem q m)).symm

end TraceModel

theorem stableCentralTypes : StableCentralTypesStatement := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ _ _ R X _ B hB δ C _ _ _ _ dg _ dc _ _ χ hc hC hχ ν hν ω A D
  obtain ⟨P, hP, hmap, lift⟩ := centralTests R B hB δ C dc χ hc hC hχ
  have surj : Function.Surjective P := fun F => by
    obtain ⟨f, hf, _⟩ := lift F
    exact ⟨f, hf⟩
  have cmp (π : OmegaRepresentation B ω) (hπ : π.CentralAction C χ) (f : A.test) (z : ℂ) :
      π.HasTrace δ dg f.val z ↔ π.HasCentralTrace δ C ν (P f).val z :=
    ((centralTrace R B hB δ C dg dc χ hc hC hχ).2 ν hν ω π hπ).1 f (P f) (hP f) z
  constructor
  · intro π hπ t ht
    obtain ⟨i, hi⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
    have hi' (F : D.test) : P (i F) = F := DFunLike.congr_fun hi F
    refine ⟨t.comp i, fun F => ?_, fun L hL => ?_⟩
    · have h := (cmp π hπ (i F) _).mp (ht (i F))
      rw [hi'] at h
      exact h
    · apply LinearMap.ext
      intro F
      have h := hL F
      have eq := cmp π hπ (i F) (L F)
      rw [hi'] at eq
      exact (eq.mpr h).unique (ht (i F))
  intro J M N E S q fin hexp
  apply M.descend (E := E) P surj _ _ S q fin
  · intro f y hz
    refine Submodule.span_induction (p := fun L _ => L (P f) = 0) ?_ rfl ?_ ?_ (hexp y)
    · rintro L ⟨π, t, hπ, ht, hfull, hquot⟩
      have he := ((cmp π hπ f _).mpr (hquot (P f))).unique (hfull f)
      exact he.trans (M.eigen_zero ht hz)
    · intro L L' _ _ h h'
      simp [h, h']
    · intro c L _ h
      simp [h]
  · intro Ω
    refine ⟨Ω, fun f hf => ?_⟩
    exact ⟨(hmap f ↑Ω).1 hf.1, (hmap f ↑Ω).2 hf.2⟩
  · intro Ω
    let Γ : Finset A.Types := Ω
    refine ⟨Γ, fun F hF => ?_⟩
    obtain ⟨f, hf, he⟩ := lift F
    exact ⟨f, ⟨(he ↑Γ).1.mpr hF.1, (he ↑Γ).2.mpr hF.2⟩, hf⟩

end Langlands.Endoscopy.Archimedean.CompactTransfer
