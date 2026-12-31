import Langlands.Stabilization.Local.WeightedPadic.CuspidalTestStability
import Langlands.Representation.Smooth.FiniteLengthGrothendieckTwist

noncomputable section

open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (M : SourceSpace F)

/-- Each imaginary twist defining the trace span still has finite length. -/
theorem traceSpan_le_finiteTraces {B : Type} [AddCommGroup B] [Module ℝ B]
    {Γ : AddSubgroup B} (e : Weighted.HeightImage M.α ≃+ Γ) :
    traceSpan.{u} M e ≤ finiteTraces.{u} M := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨τ, s⟩, rfl⟩
  let D := heightCoordinates (Weighted.twistedHeight M.α) e 0
  let χ := heightCharacter D.linear s
  have hχ : IsOpen (χ.ker : Set (rationalPoints M.G)) :=
    D.loc {x | Units.mk0 (phase x s) (Complex.exp_ne_zero _) = 1}
  have ha (g : rationalPoints M.G) : (χ (rationalPoints.mapEquiv M.α g) : ℂ) = (χ g : ℂ) := by
    have hh := Weighted.twistedHeight_auto M.α g
    unfold HeightChart.height at hh
    change phase (e ((Weighted.twistedHeight M.α).linear
        (Additive.ofMul (rationalPoints.map M.α.hom g)))) s =
      phase (e ((Weighted.twistedHeight M.α).linear (Additive.ofMul g))) s
    rw [add_left_cancel hh]
  apply Submodule.subset_span
  refine ⟨τ.π.twist χ hχ, (SmoothRep.isAdmissible_twist_iff χ hχ τ.π).mpr τ.admissible,
    phase D.origin s • τ.A.toLinearMap,
    (finiteLength_twist_iff χ τ.π.representation).mpr τ.length, ?_, rfl⟩
  intro g v
  change (χ (rationalPoints.mapEquiv M.α g) : ℂ) •
      τ.π.representation (rationalPoints.mapEquiv M.α g) (phase D.origin s • τ.A v) =
    (M.D.ω g : ℂ) • phase D.origin s • τ.A ((χ g : ℂ) • τ.π.representation g v)
  rw [ha, map_smul, τ.intertwines, map_smul]
  simp only [smul_smul]
  congr 1
  ring

variable [CharZero F]

/-- Descend the annihilator one dimension at a time, keeping the residual
functional in the space of finite-length traces. -/
theorem mem_finiteProper (hl : FiniteLifts.{u}) (hr : InductionRestrictionStatement.{u})
    (hi : FiniteInduction.{u}) (hM : AdmissibleCharacter M) (n : ℕ) (hn : n ≤ Lie.dimension M.G)
    (x : Dist M) (hx : x ∈ finiteTraces.{u} M)
    (hz : ∀ f, Kills f (below.{u} M n) → x f = 0) : x ∈ finiteProper.{u} M := by
  induction n generalizing x with
  | zero =>
    have he : x = 0 := by
      apply LinearMap.ext
      intro f
      apply hz
      change below.{u} M 0 ≤ LinearMap.ker (Module.Dual.eval ℂ (Tests M) f)
      apply Submodule.span_le.mpr
      rintro _ ⟨N, _, h, _⟩
      exact (Nat.not_lt_zero _ h).elim
    rw [he]
    exact Submodule.zero_mem _
  | succ n ih =>
    obtain ⟨k, N, Q, L, hdata, hgrade⟩ := hl M hM n hn
    let C := fun i => (Q i).L.chart.constantTest M.D.ω M.D.continuous
    let I := fun i => (C i).dualMap
    have hdim (i : Fin k) : Lie.dimension (N i).G < Lie.dimension M.G :=
      (hdata i).2.1.trans_lt hn
    let d := ∑ i, (x.comp (L i)).comp (C i)
    have hd : d ∈ finiteProper.{u} M := by
      apply Submodule.sum_mem
      intro i _
      exact Submodule.subset_span ⟨N i, Q i, hdim i, (hdata i).1, _, (hdata i).2.2.2 x hx, rfl⟩
    have hres : x - d ∈ finiteProper.{u} M := by
      apply ih (Nat.le_of_succ_le hn) _ ((finiteTraces M).sub_mem hx (hi M hM hd))
      intro f hf
      have hk (i : Fin k) : Kills (C i f) (proper.{u} (N i)) := by
        intro y hy
        have hy' := (hr hM (hdata i).1 (hdim i) (Q i) (I i) (hdata i).2.2.1).1 y hy
        rw [(hdata i).2.1] at hy'
        exact hf (I i y) hy'
      have hkill : Kills (f - ∑ i, L i (C i f)) (below.{u} M (n + 1)) := by
        intro t ht
        obtain ⟨y, _, hy, hty⟩ := hgrade t ht
        have h := hf _ hy
        rw [map_sub, map_sum]
        simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.dualMap_apply] at h
        simp only [fun i => hty i (C i f) (hk i)]
        exact h
      have h := hz _ hkill
      rw [map_sub, map_sum] at h
      simpa only [d, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply] using h
    simpa only [sub_add_cancel] using (finiteProper.{u} M).add_mem hres hd

/-- The full annihilator of proper induction works under the four descent hypotheses. -/
theorem reduction : Reduction.{u} := by
  intro hl hr hi ht F _ _ _ _ _ M hM B _ _ Γ e he
  let W : Submodule ℂ (Tests M) :=
    { carrier := {f | Kills f (proper.{u} M)}
      zero_mem' := fun t _ => map_zero t
      add_mem' := fun {f g} hf hg t h => by rw [map_add, hf t h, hg t h, add_zero]
      smul_mem' := fun c f hf t h => by rw [map_smul, hf t h, smul_zero] }
  refine ⟨W, fun _ h => h, fun f hf => (stability.{u} M hM _ f hf).1 e he,
    fun f hf => (stability.{u} M hM _ f hf).2, ?_⟩
  intro x hx hz
  exact ht M hM e he ⟨hx, mem_finiteProper M hl hr hi hM _ le_rfl x
    (traceSpan_le_finiteTraces M e hx) hz⟩

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
