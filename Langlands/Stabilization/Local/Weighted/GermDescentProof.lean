import Langlands.Stabilization.Local.Weighted.GermDescentStatement
import Langlands.Stabilization.Local.Weighted.WeightedGermProof

/-! # Independence of the germ from the transfer decomposition -/

open Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted

universe u v w x y

/-- MW II.2.6(5)–(7): the sum of the component maximal terms descends along the sum
of transfers to the maximal term of the original expansion, which is unique and
vanishes when all component germs vanish. -/
theorem germDescentLaws : GermDescentLaws.{u, v, w, x, y} := by
  intro A B W _ _ ι _ E Y _ p C hC F H K τ hF ht I P J Q h hex hI hP g value
  -- The sum of the component maximal terms is supported on the output classes.
  have hs (δ : ∀ i, Dist (E i).target) : value δ ∈ supportedOn B p C := by
    exact Submodule.sum_mem _ fun i _ => (hex i).1 ⟨δ i, rfl⟩
  -- Test by test, the integral splits into the summed maximal and proper terms.
  have he (f : B.Q) : ∀ᶠ δ in H, I (τ δ) f = value δ f + P (τ δ) f := by
    have hall : ∀ᶠ δ in H, ∀ i, J i (δ i) f = h i (δ i) f + Q i (δ i) f :=
      eventually_all.mpr fun i => (ht i).eventually ((hex i).2 f)
    filter_upwards [hI, hP, hall] with δ hi hp hd
    simp only [hi, hp, value, LinearMap.sum_apply, hd, Finset.sum_add_distrib]
  -- Locality on the image filter, hence an expansion with the projected representative.
  have hl : WeightedLocality A B (map τ H) p C I P := by
    intro f hf
    apply eventually_map.mpr
    filter_upwards [he f] with δ hδ
    have hv := (geometricAt_regularNear B p C hC).ge (hs δ)
    rw [hδ, (Submodule.mem_dualAnnihilator _).mp hv f hf, zero_add]
  have hg : WeightedExpansion A B (map τ H) p C I P g := hl.expansion hC
  refine ⟨⟨hg.1, fun f => (hg.2 f).filter_mono hF⟩, ?_⟩
  intro hfin
  -- Finite-dimensionality identifies the summed maximal terms with `g ∘ τ`.
  have hv : ∀ᶠ δ in H, value δ = g (τ δ) := by
    have hc := geometricAt_regularNear B p C hC
    have hδ : ∀ᶠ δ in H, δ ∈ Set.univ → value δ = g (τ δ) := by
      refine eventually_eq_of_geometricAt (L := regularNear B p C) (d := value)
        (d' := fun δ => g (τ δ)) (fun δ => hc.ge (hs δ))
        (fun δ => hc.ge (hg.1 ⟨τ δ, rfl⟩)) ?_
      intro f
      filter_upwards [he f, eventually_map.mp (hg.2 f)] with δ h₁ h₂ _
      exact add_right_cancel (h₁.symm.trans h₂)
    exact hδ.mono fun δ hδ' => hδ' (Set.mem_univ δ)
  refine ⟨hv, ?_, fun g' hg' => Germ.coe_eq.mp (hg'.germ_eq hC), ?_⟩
  · refine ⟨{δ | value δ = g (τ δ)}, hv, ?_⟩
    intro δ hδ δ' hδ' hτ
    exact hδ.trans ((congrArg g hτ).trans hδ'.symm)
  · intro hz
    have hz' : ∀ᶠ δ in H, ∀ i, h i (δ i) = 0 :=
      eventually_all.mpr fun i => (ht i).eventually (hz i)
    have he' : ∀ᶠ γ in map τ H, g γ = 0 := by
      apply eventually_map.mpr
      filter_upwards [hv, hz'] with δ hδ hd
      simp only [← hδ, value, hd, Finset.sum_const_zero]
    exact Germ.coe_eq.mpr (he'.filter_mono hF)

end Langlands.Stabilization.Local.Weighted
