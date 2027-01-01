import Langlands.Stabilization.Local.WeightedPadic.OpposedJacquet
import Langlands.Stabilization.Local.WeightedPadic.CuspidalTestStability
import Langlands.Stabilization.Local.WeightedPadic.GradedJacquetReduction
import Langlands.Stabilization.Local.WeightedPadic.GradedJacquetRealization
import Langlands.Stabilization.Local.WeightedPadic.InductionGenerationSpan
import Langlands.Stabilization.Local.WeightedPadic.FiniteChartsProof
import Langlands.Stabilization.Local.WeightedPadic.TemperedOmegaTwist
import Langlands.Stabilization.Local.WeightedPadic.InductionRestrictionProof
import Langlands.Stabilization.Local.WeightedPadic.TemperedTraceInductionProof

/-! # Separating tempered traces by comparing two Jacquet restrictions -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open Generation TraceImage.Graded
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
open private Graded.induce_mem_proper Graded.seriesTransfer from
  Langlands.Stabilization.Local.WeightedPadic.GradedJacquetReduction

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M N : SourceSpace F}

private def cuspidal (N : SourceSpace F) : Submodule ℂ (Tests N) where
  carrier := {f | Kills f (proper.{u} N)}
  zero_mem' := fun t _ => map_zero t
  add_mem' := fun {f g} hf hg t h => by rw [map_add, hf t h, hg t h, add_zero]
  smul_mem' := fun c f hf t h => by rw [map_smul, hf t h, smul_zero]

variable [CharZero F]

private theorem on_irreducibles (hN : AdmissibleCharacter N) {U : Submodule ℂ (Dist N)}
    (h : ∀ τ : TemperedOmega.{u} N, τ.π.IsIrreducible → τ.trace ∈ U) :
    tempered.{u} N ≤ U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨τ, rfl⟩
  refine (Submodule.span_le.mpr ?_) (irreducibleSpan hN τ)
  rintro _ ⟨σ, hi, rfl⟩
  exact h σ hi

set_option maxHeartbeats 600000 in
private theorem noncontracting (hN : AdmissibleCharacter N)
    (z : Subgroup.center (rationalPoints N.G)) :
    tempered.{u} N ≤ centralSpectrum N z {c | 1 ≤ ‖c‖} := by
  apply on_irreducibles hN
  intro τ hi
  let j := Representation.IntertwiningMap.id τ.π.representation
  obtain ⟨χ, _⟩ := (τ.tempered τ.π τ.π j j Function.injective_id Function.surjective_id hi).2
  refine Submodule.mem_iSup_of_mem (χ.character z : ℂ) (Submodule.mem_iSup_of_mem
    (show 1 ≤ ‖(χ.character z : ℂ)‖ from (χ.norm_eq_one z).ge) ?_)
  apply Module.End.eigenspace_le_maxGenEigenspace
  apply Module.End.mem_eigenspace_iff.mpr
  apply LinearMap.ext
  intro f
  exact BaseChange.twistedDistribution_leftTranslate_of_smul N.D.dg
    τ.π.representation τ.admissible τ.A.toLinearMap (χ.acts z) f

/-- Restriction to cuspidal tests preserves the separation of the two spectra. -/
private theorem discard_contracting (hN : AdmissibleCharacter N)
    (z : Subgroup.center (rationalPoints N.G)) {x y : Dist N}
    (hx : x ∈ tempered.{u} N ⊔ centralSpectrum N z {c | ‖c‖ < 1})
    (hy : y ∈ centralSpectrum N z {c | 1 ≤ ‖c‖})
    (he : ∀ g ∈ cuspidal.{u} N, x g = y g) :
    ∃ t ∈ tempered.{u} N, ∀ g ∈ cuspidal.{u} N, x g = t g := by
  obtain ⟨t, ht, d, hd, rfl⟩ := Submodule.mem_sup.mp hx
  let W := cuspidal.{u} N
  let T : Module.End ℂ (Tests N) := GroupAction.leftTests z.val
  have hT : ∀ g ∈ W, T g ∈ W := fun g hg =>
    (stability.{u} N hN _ g hg).2 z.val z.property
  let A : Module.End ℂ (Module.Dual ℂ W) := (T.restrict hT).dualMap
  let φ := W.subtype.dualMap
  have hφ : A.comp φ = φ.comp T.dualMap := rfl
  have hm (s : Set ℂ) : (centralSpectrum N z s).map φ ≤ ⨆ c ∈ s, A.maxGenEigenspace c := by
    simp only [centralSpectrum, Submodule.map_iSup]
    exact iSup_mono fun c => iSup_mono fun _ => Module.End.map_genEigenspace_le φ hφ c ⊤
  have hdis : Disjoint {c : ℂ | ‖c‖ < 1} {c | 1 ≤ ‖c‖} :=
    Set.disjoint_left.mpr fun c h₁ h₂ => (not_lt_of_ge (show 1 ≤ ‖c‖ from h₂)) h₁
  have hde : φ d = φ (y - t) := by
    apply LinearMap.ext
    intro g
    change d g.val = y g.val - t g.val
    rw [← he g.val g.property, LinearMap.add_apply, add_sub_cancel_left]
  have hz : φ d = 0 := by
    apply Submodule.disjoint_def.mp
      ((Module.End.independent_maxGenEigenspace A).disjoint_biSup_biSup hdis)
    · exact hm _ (Submodule.mem_map_of_mem hd)
    · rw [hde]
      exact hm _ (Submodule.mem_map_of_mem ((centralSpectrum N z {c | 1 ≤ ‖c‖}).sub_mem hy
        (noncontracting hN z ht)))
  refine ⟨t, ht, fun g hg => ?_⟩
  have hdg : d g = 0 := DFunLike.congr_fun hz (⟨g, hg⟩ : W)
  rw [LinearMap.add_apply, hdg, add_zero]

private theorem trace_formula : CentreInduction.NormalizedTrace.{u} :=
  InductionTrace.inductionTrace TwistedIwasawa.twistedIwasawa
    InductionEntries.inductionEntries InductionKernel.inductionKernel

private theorem induced_mem (hM : AdmissibleCharacter M) (hN : AdmissibleCharacter N)
    (Q : SourceLevi M N) (hd : Lie.dimension N.G < Lie.dimension M.G) :
    tempered.{u} N ≤ (tempered.{u} M ⊓ proper.{u} M).comap (induce Q) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨τ, rfl⟩
  refine ⟨?_, Graded.induce_mem_proper trace_formula irreducibleSpan hM hN Q hd τ⟩
  obtain ⟨σ, hσ⟩ := TraceCriterion.induction Q hM hN τ
  exact Submodule.subset_span ⟨σ, LinearMap.ext fun f => hσ f
    (Q.L.chart.constantTest M.D.ω M.D.continuous f) (fun _ => rfl)⟩

variable {Q R : SourceLevi M N} {L K : Tests N →ₗ[ℂ] Tests M} {c : ℂ}

private theorem transfer_mem (hM : AdmissibleCharacter M) (hL : Transfers.{u} Q L c)
    (U : Submodule ℂ (Dist N))
    (h : ∀ τ : TemperedOmega.{u} M, τ.π.IsIrreducible →
      ∃ t, IsJacquetTrace Q τ.π.representation τ.A.toLinearMap t ∧ t ∈ U) :
    tempered.{u} M ≤ U.comap L.dualMap := by
  apply on_irreducibles hM
  intro τ hi
  obtain ⟨t, ht, htU⟩ := h τ hi
  change τ.trace.comp L ∈ U
  rw [TemperedOmega.trace, hL _ τ.admissible τ.A.toLinearMap τ.intertwines t ht]
  exact U.smul_mem c htU

/-- The difference of lifts is invisible to the entire layer and all lower layers. -/
private theorem compare_lifts (kernel : TemperedTraceStatement.{u,0})
    (density : TwistedDensityStatement) (compare : LeadingComparison.{u})
    (hM : AdmissibleCharacter M) (hN : AdmissibleCharacter N)
    (hQR : SameLevi Q R) (hL : Transfers.{u} Q L c) (hK : Transfers.{u} R K c)
    {g : Tests N} (hg : g ∈ cuspidal.{u} N) :
    Kills (L g - K g) (below.{u} M (Lie.dimension N.G + 1)) := by
  change below.{u} M (Lie.dimension N.G + 1) ≤
    LinearMap.ker (Module.Dual.eval ℂ (Tests M) (L g - K g))
  apply Submodule.span_le.mpr
  rintro _ ⟨P, X, hdim, hP, E, hE, mE, Λ, d, hd, τ, hi, A, B, hA, hB, s, rfl⟩
  let D : Chart M :=
    { N := P, character := hP, Q := X, space := E, lattice := Λ, full := hd, d := d }
  let S : Series.{u} D := ⟨τ, hi, B, A, hA, hB⟩
  obtain ⟨t, v, ht, hv, htv⟩ := compare hM hN Q R hQR D (Nat.le_of_lt_succ hdim) S s
  have he := kills_lower trace_formula irreducibleSpan kernel density hN hg _ htv
  have heq : t g = v g := sub_eq_zero.mp he
  change inducingTrace (M := M) S.action s (L g - K g) = 0
  rw [map_sub]
  change (inducingTrace (M := M) S.action s).comp L g -
    (inducingTrace (M := M) S.action s).comp K g = 0
  rw [Graded.seriesTransfer hL hM S s ht, Graded.seriesTransfer hK hM S s hv,
    LinearMap.smul_apply, LinearMap.smul_apply, heq, sub_self]

private theorem tempered_lift (kernel : TemperedTraceStatement.{u,0})
    (density : TwistedDensityStatement) (compare : LeadingComparison.{u})
    (opposed : OpposedExponents.{u}) (hM : AdmissibleCharacter M) (hN : AdmissibleCharacter N)
    (hd : Lie.dimension N.G < Lie.dimension M.G) (hL : Transfers.{u} Q L c)
    {x : Dist M} (hx : x ∈ tempered.{u} M)
    (hz : ∀ f, Kills f (below.{u} M (Lie.dimension N.G + 1)) → x f = 0) :
    ∃ t ∈ tempered.{u} N, ∀ g ∈ cuspidal.{u} N, x (L g) = t g := by
  obtain ⟨R, z, hQR, h⟩ := opposed hM hN Q hd
  obtain ⟨K, hK⟩ := linearRealization realization hM hN R c
  apply discard_contracting (x := x.comp L) (y := x.comp K) hN z
  · exact transfer_mem hM hL _ (fun τ hi => (h τ hi).1) hx
  · exact transfer_mem hM hK _ (fun τ hi => (h τ hi).2) hx
  intro g hg
  have he := hz _ (compare_lifts kernel density compare hM hN hQR hL hK hg)
  rw [map_sub] at he
  exact sub_eq_zero.mp he

/-- Subtract a sum of induced tempered traces and continue one dimension lower. -/
private theorem descend (kernel : TemperedTraceStatement.{u,0})
    (density : TwistedDensityStatement) (mackey : Mackey.{u})
    (compare : LeadingComparison.{u}) (opposed : OpposedExponents.{u})
    (hM : AdmissibleCharacter M) (n : ℕ) (hn : n ≤ Lie.dimension M.G)
    (x : Dist M) (hx : x ∈ tempered.{u} M)
    (hz : ∀ f, Kills f (below.{u} M n) → x f = 0) : x ∈ proper.{u} M := by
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
    obtain ⟨k, N, Q, I, L, hdata, hgrade⟩ := withRealization trace_formula finiteCharts
      irreducibleSpan kernel density realization mackey M hM n hn
    let C := fun i => (Q i).L.chart.constantTest M.D.ω M.D.continuous
    have hdim (i : Fin k) : Lie.dimension (N i).G < Lie.dimension M.G :=
      (hdata i).2.1.trans_lt hn
    have he (i : Fin k) : I i = (C i).dualMap := (hdata i).2.2.2.1
    have hl (i : Fin k) : ∃ y ∈ tempered.{u} (N i),
        ∀ g ∈ cuspidal.{u} (N i), x (L i g) = y g := by
      obtain ⟨_, _, hL⟩ := (hdata i).2.2.2.2
      apply tempered_lift kernel density compare opposed hM (hdata i).1 (hdim i) hL hx
      rw [(hdata i).2.1]
      exact hz
    choose y hy hxy using hl
    let d := ∑ i, I i (y i)
    have hd : d ∈ tempered.{u} M ⊓ proper.{u} M := by
      apply Submodule.sum_mem
      intro i _
      rw [he]
      exact induced_mem hM (hdata i).1 (Q i) (hdim i) (hy i)
    have hres : x - d ∈ proper.{u} M := by
      apply ih (Nat.le_of_succ_le hn) _ ((tempered M).sub_mem hx hd.1)
      intro f hf
      have hk (i : Fin k) : Kills (C i f) (proper.{u} (N i)) := by
        intro t ht
        have ht' := (inductionRestriction hM (hdata i).1 (hdim i) (Q i) (I i)
          (hdata i).2.2.1).1 t ht
        rw [(hdata i).2.1, he] at ht'
        exact hf _ ht'
      have hkill : Kills (f - ∑ i, L i (C i f)) (below.{u} M (n + 1)) := by
        intro t ht
        obtain ⟨v, _, hv, htv⟩ := hgrade t ht
        have h := hf _ hv
        rw [map_sub, map_sum]
        simp only [LinearMap.sub_apply, LinearMap.sum_apply, he, LinearMap.dualMap_apply] at h
        simp only [fun i => htv i (C i f) (hk i)]
        exact h
      have h := hz _ hkill
      rw [map_sub, map_sum] at h
      simpa only [d, LinearMap.sub_apply, LinearMap.sum_apply, he, LinearMap.dualMap_apply,
        fun i => hxy i (C i f) (hk i)] using h
    simpa only [sub_add_cancel] using (proper.{u} M).add_mem hres hd.2

/-- The full annihilator of proper induction separates the tempered quotient
under graded Mackey, the trace and density criteria, and the two comparisons. -/
theorem opposedReduction : OpposedReduction.{u} := by
  intro kernel density mackey compare opposed F _ _ _ _ _ M hM B _ _ Γ e he
  refine ⟨cuspidal.{u} M, fun _ h => h, fun f hf => (stability.{u} M hM _ f hf).1 e he,
    fun f hf => (stability.{u} M hM _ f hf).2, ?_⟩
  intro x hx hz
  apply descend kernel density mackey compare opposed hM _ le_rfl x _ hz
  refine (Submodule.span_le.mpr ?_) hx
  rintro _ ⟨⟨τ, s⟩, rfl⟩
  exact Submodule.subset_span ⟨τ.imaginaryTwist e s, τ.trace_imaginaryTwist e s⟩

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
