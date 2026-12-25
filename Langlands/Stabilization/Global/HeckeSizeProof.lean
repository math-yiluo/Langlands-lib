import Langlands.Stabilization.Global.HeckeSize

/-! # Proof of taking a radius in the endoscopic trace identity -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global
open Spectral HeckeRegroup

universe v w v' w' u

/-- At a radius `t`, the piece of each transferred row is the radius `t` stable trace of
its source, the piece of `B.coefficients` is their weighted sum over `B.E V`, the same
holds for a semi-finite family with the pair identities, and the piece of the stable
subtraction is the piece of the family minus that sum. -/
theorem heckeSize : HeckeSizeStatement.{v,w,v',w',u} := by
  intro hReg hReg' hUnit hUnit' hLev hLev' hLevU hTr hDisc F _ _ G _ _ _ D K ram I S B N
    hIn hSize V hV f hf g hg t
  -- Transfer realization for each source: the transferred row is semi-finite with the
  -- places `B.r j` added, and its trace at `ν` is the sum over the fibre of `dest`.
  have real : ∀ j, let P := B.source j
      (S.atRam (B.r j)).IsSemiFinite N P.rows.total ∧
      ∀ V', ram ∪ B.r j ⊆ V' → ∀ f' g', P.tests.IsMatch V' f' g' → ∀ ν,
        S.traceAt P.rows.total ν f' =
          ∑' ν' : P.rows.dest ⁻¹' {ν}, P.spectrum.traceAt P.stable ν'.val g' := by
    intro j
    have hP := hIn.each j
    obtain ⟨hsemi, -, hat⟩ := hTr (B.source j).tests (B.source j).rows (B.source j).norms N
      (B.source j).stable hP.induction hP.bounds hP.coherent hP.comparison
    exact ⟨hsemi, fun V' hV' f' g' hm ν => (hat V' hV' f' g' hm ν).1⟩
  -- The first assertion: transfer at the radius `t`.
  have one : ∀ j ∈ B.E V, piece S N (B.source j).rows.total t f = value B j t (g j) := by
    intro j hj
    have hP := hIn.each j
    have hVj : ram ∪ B.r j ⊆ V := Finset.union_subset hV ((B.level V hV j).1 hj)
    have hfib := (real j).2 V hVj f (g j) (hg j hj)
    -- `h` is the stable trace of the source at each infinitesimal character.
    set h : CanonicalInfinitesimalCharacter F (B.source j).H (B.source j).twist.smooth → ℂ :=
      fun ν' => (B.source j).spectrum.traceAt (B.source j).stable ν' (g j) with hh
    -- A nonzero trace forces a contributing character, where `dest` preserves the size.
    have hsupp : ∀ ν', h ν' ≠ 0 →
        N.imaginarySize ((B.source j).rows.dest ν') = (B.source j).norms.imaginarySize ν' := by
      intro ν' hne
      apply hSize j ν'
      by_contra hno
      apply hne
      have hz : ∀ i, (B.source j).spectrum.infinitesimalPart (B.source j).stable ν' i *
          ((B.source j).spectrum.rep i).character (g j) = 0 := by
        intro i
        by_cases hi : (B.source j).spectrum.infinitesimal i = ν'
        · have hs : (B.source j).stable i = 0 := by
            by_contra hs
            exact hno ⟨i, hs, hi⟩
          simp [AdelicSpectrum.infinitesimalPart, Set.indicator, hi, hs]
        · simp [AdelicSpectrum.infinitesimalPart, Set.indicator, hi]
      show ∑' i, _ = 0
      simp [hz]
    -- Absolute convergence of the source traces on the radius `t` shell.
    have hsum : Summable (fun ν' : Shell (B.source j).norms t => h ν'.val) :=
      ((hReg' hUnit' hLev' (B.source j).spectrum (B.source j).norms (B.source j).stable
        hP.induction.1 (g j)).2.2 t).1.of_norm
    let s : Set (CanonicalInfinitesimalCharacter F (B.source j).H (B.source j).twist.smooth) :=
      {ν' | (B.source j).norms.imaginarySize ν' = t}
    have hH : HasSum (s.indicator h) (value B j t (g j)) := by
      have : HasSum (fun ν' : s => h ν'.val) (value B j t (g j)) := hsum.hasSum
      exact hasSum_subtype_iff_indicator.mp this
    -- Group the source shell by the fibres of `dest`.
    have hfw := hH.tsum_fiberwise (B.source j).rows.dest
    -- Only fibres over the target shell contribute.
    have hsupp' : Function.support (fun ν => ∑' ν' : (B.source j).rows.dest ⁻¹' {ν},
        s.indicator h ν'.val) ⊆ {ν | N.imaginarySize ν = t} := by
      intro ν hν
      by_contra hne
      apply hν
      show ∑' ν' : (B.source j).rows.dest ⁻¹' {ν}, s.indicator h ν'.val = 0
      have hz : ∀ ν' : (B.source j).rows.dest ⁻¹' {ν}, s.indicator h ν'.val = 0 := by
        intro ν'
        by_cases hs : ν'.val ∈ s
        · rw [Set.indicator_of_mem hs]
          by_contra hne'
          apply hne
          have hd : (B.source j).rows.dest ν'.val = ν := ν'.property
          show N.imaginarySize ν = t
          rw [← hd, hsupp ν'.val hne']
          exact hs
        · exact Set.indicator_of_notMem hs h
      simp [hz]
    have hshell := (hasSum_subtype_iff_of_support_subset hsupp').mpr hfw
    show ∑' ν : Shell N t, S.traceAt (B.source j).rows.total ν.val f = value B j t (g j)
    refine Eq.trans ?_ hshell.tsum_eq
    refine tsum_congr fun ν => ?_
    show S.traceAt (B.source j).rows.total ν.val f =
      ∑' ν' : (B.source j).rows.dest ⁻¹' {ν.val}, s.indicator h ν'.val
    -- Over the target shell, the whole fibre of `dest` lies in the source shell.
    rw [hfib ν.val]
    refine tsum_congr fun ν' => ?_
    by_cases hs : ν'.val ∈ s
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs]
      by_contra hne'
      apply hs
      have hd : (B.source j).rows.dest ν'.val = ν.val := ν'.property
      show (B.source j).norms.imaginarySize ν'.val = t
      rw [← hsupp ν'.val hne', hd]
      exact ν.property
  -- Summing the transferred rows at the level `V`.
  obtain ⟨hsemiS, hsemiC, hlevV⟩ := hLevU S N B.r B.E B.weight
    (fun j => (B.source j).rows.total) (fun j => (real j).1) B.level hIn.support hIn.archimedean
  have hsemiC' : S.IsSemiFinite N B.coefficients := hsemiC
  -- The second assertion: the piece of `B.coefficients`.
  have two : piece S N B.coefficients t f = endoscopic B V t g := by
    have hat := ((hlevV V hV).2 f hf).2.1
    have hc : ∀ ν : Shell N t, S.traceAt B.coefficients ν.val f =
        ∑ j ∈ B.E V, B.weight j * S.traceAt (B.source j).rows.total ν.val f :=
      fun ν => hat ν.val
    show ∑' ν : Shell N t, S.traceAt B.coefficients ν.val f = _
    rw [tsum_congr hc, Summable.tsum_finsetSum fun j _ =>
      (((hReg hUnit hLev S N _ (hsemiS j) f).2.2 t).1.of_norm.mul_left (B.weight j))]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [tsum_mul_left, ← one j hj]
    rfl
  refine ⟨one, two, fun d hd => ⟨fun hpair => ?_, fun A => ?_⟩⟩
  · -- Equal parts at every pair give equal pieces.
    have hd' := (((hReg hUnit hLev S N d hd f).2.2 t).2.1 V hV hf).2
    have hc' := (((hReg hUnit hLev S N B.coefficients hsemiC' f).2.2 t).2.1 V hV hf).2
    have hpart := ((hDisc B N hIn).2.2.1 V hV).1
    have heq : (fun ν : Shell N t => ∑' c, S.trace (S.part d V ν.val c) f) =
        fun ν : Shell N t => ∑' c, S.trace (S.part B.coefficients V ν.val c) f := by
      funext ν
      congr 1
      funext c
      rw [hpair ν.val c, hpart ν.val c]
    rw [heq] at hd'
    rw [hd'.unique hc', two]
  · -- The stable coefficients are the difference with `B.coefficients`.
    show piece S N (d - B.coefficients) t f = _
    rw [((hReg hUnit hLev S N d hd f).2.2 t).2.2 B.coefficients hsemiC', two]

end Langlands.Stabilization.Global
