import Langlands.Endoscopy.Weighted.LeviControl
import Langlands.Endoscopy.Weighted.ParabolicIncidenceProof
import Langlands.Endoscopy.Weighted.UnitIntegrabilityProof

/-! # Absolute convergence at a shifted Levi point: the proof

`leviControl` proves `LeviControlStatement`. The inclusion `Z ≤ H` is part of
`OuterMeasures`. For integrability, `CompactIncidenceStatement` applied to the
support of the test bounds the conjugating cosets modulo `H`, the test pulled
back to the Levi space at the shifted point is Schwartz–Bruhat, and
`leviFiberIntegrability` concludes. See the paired Markdown.
-/

noncomputable section
open Filter Topology MeasureTheory Langlands.HarmonicAnalysis Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Weighted.Unramified

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w s r

/-- Under `LeviControl`, the stabilizer `Z` lies in the Levi `H`, and the weighted
integrand of a Schwartz–Bruhat test at the shifted point is integrable on `Z \ G`. -/
theorem leviControl : LeviControlStatement.{u,v,w,s,r} := by
  intro G _ _ _ _ _ _ _ _ X _ _ B H Z ν ω p hctl
  obtain ⟨M, _, _, _, _, _, _, _, _, A, dg, _, dm, _, O, j, R, L, hOM, Y, _, _, C, D, _, _, _,
    ι, π, N, t, K₀, y, z, hν, hB, hC, hπ, hπC, hιl, hιr, hR, hK₀, hdec, hz, hp, hiso,
    hint⟩ := hctl
  refine ⟨hOM.sub, ?_⟩
  intro hpZ hω f v hv K hK hωK hfK hvK
  subst hν
  -- The Levi map is a closed embedding.
  have hιe : IsClosedEmbedding ι :=
    isClosedEmbedding_of_left_intertwines hB hC O.closed j ι hιl y
  -- Conjugation by the Levi preserves the image of `ι` and the classes.
  have habs : ∀ m ∈ H, ∀ x : Y, ∃ x', π x' = π x ∧ ι x' = B.conj m (ι x) := by
    intro m hm x
    refine ⟨C.conj (j.symm ⟨m, hm⟩) x, hπC _ _, ?_⟩
    rw [← twistedSpace_conj_of_intertwines j ι hιl hιr, ContinuousMulEquiv.apply_symm_apply]
  -- The compact bound modulo `H` for the conjugates of `p` meeting the support of `f`.
  obtain ⟨V, hV, -, hI⟩ := (parabolicIncidenceStatement.{u,v,s,r,0}).1 B ι π H N t K₀
    (π (C.left z y)) hB hπ hR hiso habs hK₀ hdec (tsupport f) f.hasCompactSupport
  have hT : ∃ T : Set (LeftQuotient H), IsCompact T ∧
      ∀ g, f (B.conj g p) ≠ 0 → leftQuotientMap H g ∈ T := by
    refine ⟨Prod.snd '' parabolicIncidence B ι π H (tsupport f) V, hI.image continuous_snd, ?_⟩
    intro g hg
    refine ⟨(⟨π (C.left z y), mem_of_mem_nhds hV⟩, leftQuotientMap H g),
      ⟨g, C.left z y, rfl, rfl, ?_⟩, rfl⟩
    rw [← hp]
    exact subset_tsupport _ hg
  -- Each Levi fiber is the orbital integrand at `y` of a Schwartz–Bruhat test on `Y`.
  have hfib : ∀ g, Integrable (fun q : LeftQuotient A =>
      f (B.conj ((j q.out).val * g) p) * (ω (j q.out).val : ℂ)) L.ν := by
    intro g
    have hΨ : IsClosedEmbedding (fun x => B.conj g (ι (C.left z x))) :=
      (twistedSpace_isClosedEmbedding_conj hB g).comp
        (hιe.comp (twistedSpace_isClosedEmbedding_left hC z))
    let φ : SchwartzBruhat Y := ⟨fun x => f (B.conj g (ι (C.left z x))),
      show IsLocallyConstant _ ∧ HasCompactSupport _ from
        ⟨f.locallyConstant.comp_continuous hΨ.continuous,
          f.hasCompactSupport.comp_isClosedEmbedding hΨ⟩⟩
    have heq : (fun q : LeftQuotient A =>
        f (B.conj ((j q.out).val * g) p) * (ω (j q.out).val : ℂ)) =
        fun q => φ (C.conj q.out y) * (ω (j q.out).val : ℂ) := by
      funext q
      congr 1
      change _ = f (B.conj g (ι (C.left z (C.conj q.out y))))
      rw [hp, B.conj_mul, twistedSpace_conj_of_intertwines j ι hιl hιr,
        twistedSpace_conj_left_of_mem_center hz]
    rw [heq]
    exact hint φ
  exact (leviFiberIntegrability.{u,v,w} hOM B p hpZ ω hω f v hv K hK hωK hfK hvK hT hfib).2

end Langlands.Endoscopy.Weighted.Unramified
