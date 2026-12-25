import Langlands.Stabilization.Global.HeckeTwisted

/-! # Twisted stabilization on the global Hecke space: proof

The weights are the reduced weights of the matrix model by the weight
comparison. The ordinary residuals at quasisplit sites are stable, so their
values on matching tests do not depend on the match and vanish on tests that
match a test of an inactive datum. On one covering level, the pair sum, the
spectral subtraction at that level and the ordinary sum identify the trace at
each radius with the finite endoscopic sum; extension by zero and uniqueness
of sums give the identity at every other level.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral HeckeRegroup

universe r u v w b k

/-- Arthur (3.2.3) in the three twisted models, with MW X.8.1 (2)
as the comparison at individual pairs. -/
theorem heckeTwisted : HeckeTwistedStatement.{r,u,v,w,b,k} := by
  unfold HeckeTwistedStatement
  intro hW L hR hPair hC hP hD hO F _ _ X _ _ A _ _ _ _ _ κ H _ _ K ram SpecIndex T S
    Index D₀ D B P N d I R hin hadm hexp hfin hBin hsize hpairs hcov
  -- The weight of each datum is its normalized coefficient.
  have hweight : ∀ j, P.system.iota j = B.weight j := by
    intro j
    have h := (hW.weights hW.comparison hW.determinant hW.kernel hW.indices hW.even
      hW.orders hW.cyclic hW.products (B.globalData j) P.reductive (P.cartan j)).2
      P.modelOrder P.model
    have h2 := (h.2.2.2.2.2.2 (P.ambient j) (P.source j)).2
    show ((HeckeCentre.weight (B.datum j).datum P.modelOrder : ℚ) : ℂ) =
      ((Coefficient.mwCoefficient (B.globalData j) : ℚ) : ℂ)
    rw [h2]
  -- Stability of the residuals at the quasisplit sites.
  have hstab : ∀ t, 0 ≤ t → ∀ j, (P.system.Y j).Stable (P.forms t j) :=
    fun t ht j => hin.stable (P.site j) (P.quasi j) t ht
  have hzero : ∀ t, 0 ≤ t → ∀ j g, (P.system.Y j).stable g = 0 → P.forms t j g = 0 := by
    intro t ht j g hg
    have := hstab t ht j g 0 (by rw [hg, map_zero])
    rw [this, map_zero]
  have hsupp : ∀ t, 0 ≤ t → ∀ V, X.V ⊆ V → ∀ a : X.Level V, ∀ j ∉ B.E V,
      ∀ g, (P.M j).Matches (includeLevel a) g → P.forms t j g = 0 := by
    intro t ht V hV a j hj g hg
    exact hzero t ht j g (hg.symm.trans (hadm.inactive V hV a j hj))
  -- Extension of the active matches by zero.
  have hext : ∀ V, X.V ⊆ V → ∀ a : X.Level V, ∀ h : P.system.Tests,
      P.system.Matching V a h →
      ∃ h' : P.system.Tests, (∀ j, (P.M j).Matches (includeLevel a) (h' j)) ∧
        ∀ j ∈ B.E V, h' j = h j := by
    intro V hV a h hh
    refine ⟨fun j => if j ∈ B.E V then h j else 0, fun j => ?_,
      fun j hj => by simp only [hj, ↓reduceIte]⟩
    by_cases hj : j ∈ B.E V
    · simp only [hj, ↓reduceIte]
      exact hh j hj
    · simp only [hj, ↓reduceIte]
      show (P.M j).orbital (includeLevel a) = (P.system.Y j).stable 0
      rw [map_zero]
      exact hadm.inactive V hV a j hj
  -- The global sum on arbitrary matches.
  have hsum : ∀ t, 0 ≤ t → ∀ (f : X.D.space) (h : P.system.Tests),
      (∀ j, (P.M j).Matches f (h j)) →
      HasSum (fun j => P.system.iota j * P.forms t j (h j)) (I t f) := by
    intro t ht f h hh
    obtain ⟨V, hV, a, rfl, φ, hat, g, hg, h', hh', hal⟩ := hcov f
    have hval : ∀ j ∈ B.E V, P.forms t j (h j) = value B j t (g j) := by
      intro j hj
      rw [hstab t ht j (h j) (h' j) ((hh j).symm.trans (hh' j hj))]
      exact ((hO L hC hP hD D hin).1 _ _ _ (hal j hj)).1 t ht
    have hout : ∀ j ∉ B.E V, P.system.iota j * P.forms t j (h j) = 0 := by
      intro j hj
      rw [hsupp t ht V hV a j hj (h j) (hh j), mul_zero]
    have htot : I t (includeLevel a) = ∑ j ∈ B.E V, P.system.iota j * P.forms t j (h j) := by
      cases hat with
      | joint J S' φ' pairs trace =>
        have h1 := (hPair hR L.regroup L.unit L.finite H J S' d hfin a φ' pairs t (I t)
          (trace t ht)).2.2
        have h2 := ((L.size L.regroup L.regroup L.unit L.unit L.finite L.finite L.level
          L.transfer L.decompose B J.norms hBin hsize V pairs.good φ' pairs.unit g hg
          t).2.2 d hfin).1 (hpairs V J.good pairs.good)
        rw [h1, h2]
        unfold endoscopic
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [hval j hj, hweight j]
    rw [htot]
    exact hasSum_sum_of_ne_finset_zero hout
  -- The finite identity at each admissible level.
  have htotal : ∀ t, 0 ≤ t → P.system.Total (I t) (P.forms t) := by
    intro t ht V hV a h hh
    obtain ⟨h', hh', heq⟩ := hext V hV a h hh
    have hs := hsum t ht _ h' hh'
    have hs' : HasSum (fun j => P.system.iota j * P.forms t j (h' j))
        (∑ j ∈ B.E V, P.system.iota j * P.forms t j (h' j)) :=
      hasSum_sum_of_ne_finset_zero (fun j hj => by
        rw [hsupp t ht V hV a j hj (h' j) (hh' j), mul_zero])
    rw [hs.unique hs']
    exact Finset.sum_congr rfl (fun j hj => by rw [heq j hj])
  have hexist : ∀ f : X.D.space, ∃ h : P.system.Tests, ∀ j, (P.M j).Matches f (h j) := by
    intro f
    obtain ⟨V, hV, a, rfl, φ, -, g, -, h', hh', -⟩ := hcov f
    obtain ⟨h'', hh'', -⟩ := hext V hV a h' hh'
    exact ⟨h'', hh''⟩
  have hchar : X.D.χ = 1 := by
    ext z
    have hz : z = 1 := Subtype.ext (Subgroup.mem_bot.mp (H.central.le z.prop))
    rw [hz, map_one]
    rfl
  have hred : ∀ t, 0 ≤ t → ∀ j, HeckeStage.StableReduction.{0} (P.system.Y j) (P.forms t j) :=
    fun t ht j => (hP D hin (P.site j) t ht).quasi (P.quasi j)
  exact ⟨hweight, fun t ht => ⟨H.central, hchar, hexist, hsum t ht, hsupp t ht, htotal t ht⟩,
    ⟨hadm, hexp, htotal, hred⟩⟩

end Langlands.Stabilization.Global
