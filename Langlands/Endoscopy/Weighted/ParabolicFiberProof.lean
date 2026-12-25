import Langlands.Endoscopy.Weighted.ParabolicFiber
import Langlands.Endoscopy.Weighted.ParabolicIntegralProof
import Langlands.Endoscopy.Weighted.RadicalFiberProof

/-! # Parabolic descent to corrected orbital integrals: proof

The theorem `parabolicFiber` proves `ParabolicFiberStatement`. The reduction
`ParabolicFiberStatement.of_inputs` derives it from `ParabolicIntegralStatement`
and `RadicalFiberStatement`: near one in general position, the first carries
integrability of the ambient integrand to the Levi integrand and identifies the
normalized integrals, and the second applies to the Levi orbit. See the paired
Markdown.
-/

noncomputable section
open Filter Topology MeasureTheory Langlands.QuotientIntegration Langlands.HarmonicAnalysis
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped NNReal

namespace Langlands.Endoscopy.Weighted.Unramified

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe t m e u v w z

/-- The twisted integrand depends only on the point, the character and the
test, not on the proofs of the centralizer and character conditions. -/
theorem twistedIntegrand_congr {G : Type u} [Group G] {X : Type v} {B : TwistedSpace G X}
    {H : Subgroup G} {δ δ' : X} (hδ : δ = δ') (hH : H ≤ B.centralizer δ)
    (hH' : H ≤ B.centralizer δ') {ω ω' : G →* ℂˣ} (hωe : ω = ω')
    (hω : ∀ h : H, ω h = 1) (hω' : ∀ h : H, ω' h = 1) {f f' : X → ℂ} (hf : f = f')
    (v : G → ℂ) (hv : ∀ h : H, ∀ g, v (h.val * g) = v g) :
    twistedIntegrand B δ H hH ω hω f v hv = twistedIntegrand B δ' H hH' ω' hω' f' v hv := by
  subst hδ hωe hf
  rfl

/-- The parabolic descent follows from the integration of a separated weight in
parabolic coordinates and from Fubini in the radical charts of the Levi orbit. -/
theorem ParabolicFiberStatement.of_inputs (hI : ParabolicIntegralStatement.{u, v, w, z})
    (hR : RadicalFiberStatement.{t, m, e, w, z}) :
    ParabolicFiberStatement.{t, m, e, u, v, w, z} := by
  intro F _ _ _ _ I _ S G _ _ _ _ _ _ _ _ X _ _ B H P ν hpar hint
  obtain ⟨M, _, _, _, _, _, _, _, _, Y, _, _, C, A, D, Q, f, c, hν, hf, hωc, hU, hc, hQf,
    hQω, hcov, hev⟩ := hpar
  subst hν
  -- For each generic `b`, the ambient and Levi integrals agree after normalization.
  have key : ∀ᶠ b in 𝓝[positions F S] 1, Integrable (P.integrand b) D.r.ν →
      Integrable (Q.integrand b) D.l.ν ∧ P.integral D.r.ν b = Q.integral D.l.ν b := by
    filter_upwards [hev] with b ⟨hp, ⟨a, hJ, hδ⟩, hsep⟩ hi
    have hr : H ≤ B.centralizer (D.P.j (Q.p b)) := hp ▸ P.hp b
    have hsep' : ∀ (r : M) (n : D.P.U) (k : D.P.K),
        let x := D.P.i r * (n.val * k.val)
        f (B.conj x (D.P.j (Q.p b))) ≠ 0 → P.v b x = Q.v b r * c k := by
      intro r n k x hx
      exact hsep r n k (by rw [hf, hp]; exact hx)
    have hPi : P.integrand b = twistedIntegrand B (D.P.j (Q.p b)) H hr P.ω P.hω f
        (P.v b) (P.hv b) :=
      twistedIntegrand_congr hp _ _ rfl _ _ hf _ _
    have hQi : Q.integrand b = twistedIntegrand C (Q.p b) A (Q.hp b)
        (P.ω.comp D.P.i.toMonoidHom)
        (fun h => by change P.ω (D.P.i h.val) = 1; rw [← D.he h]; exact P.hω (D.e h))
        (D.compactConstant P.ω c f) (Q.v b) (Q.hv b) :=
      twistedIntegrand_congr rfl _ _ hQω _ _ hQf _ _
    have h := (hI D P.ω hωc c hc f).2 (Q.p b) (Q.hp b) hr a hJ hU P.hω (Q.v b) (P.v b)
      (Q.hv b) (P.hv b) hsep' (hPi ▸ hi)
    refine ⟨hQi ▸ h.1, ?_⟩
    simp only [MovingOrbit.integral]
    rw [hδ, hPi, hQi, ← h.2]
    ring
  have hLint : ∀ᶠ b in 𝓝[positions F S] 1, Integrable (Q.integrand b) D.l.ν := by
    filter_upwards [key, hint] with b hb hi using (hb hi).1
  obtain ⟨g, hg, hQg⟩ := hR F I S Q D.l.ν hcov hLint
  refine ⟨g, hg, ?_⟩
  have hPg : ∀ᶠ b in 𝓝[positions F S] 1, P.integral D.r.ν b = g b := by
    filter_upwards [key, hint, eventually_nhdsWithin_iff.mpr hQg] with b hb hi hq
    rw [(hb hi).2]
    exact hq
  exact eventually_nhdsWithin_iff.mp hPg

/-- MW II.1.5: for a generically integrable moving orbit with parabolic data,
the normalized integral is generically a finite combination of corrected terms. -/
theorem parabolicFiber : ParabolicFiberStatement.{t, m, e, u, v, w, z} :=
  ParabolicFiberStatement.of_inputs parabolicIntegral radicalFiberStatement

end Langlands.Endoscopy.Weighted.Unramified
