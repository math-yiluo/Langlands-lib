import Langlands.Stabilization.Local.WeightedPadic.TwistIdentity
import Langlands.Stabilization.Local.WeightedPadic.BlockComparison
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Representation.Hecke.CommonInvarianceProof

/-! # Comparison of standard integrals on nested fixed spaces -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances ComplexTwist
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {P Q : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ}
  {τ : TemperedOmega.{u} M}
  {H K G L : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup L] [NormedSpace ℂ L]
  {N N' : OpenSubgroup (rationalPoints X.G)}

namespace FixedBlock

private theorem liftMap {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ H] (p : H →ₗ[ℂ] V) (q : G →ₗ[ℂ] V) (hq : Function.Injective q)
    (h : ∀ x, p x ∈ LinearMap.range q) : ∃ i : H →L[ℂ] G, ∀ x, q (i x) = p x := by
  choose f hf using (show ∀ x, ∃ y, q y = p x from h)
  let i : H →ₗ[ℂ] G :=
    { toFun := f
      map_add' := fun x y => hq (by rw [hf, map_add, map_add, hf, hf])
      map_smul' := fun c x => hq (by simp only [RingHom.id_apply, hf, map_smul]) }
  exact ⟨i.toContinuousLinearMap, hf⟩

/-- A refinement of the level realizes the old vectors in the new coordinates. -/
theorem inclusion [FiniteDimensional ℂ H] {p : H →ₗ[ℂ] sections P e τ 0}
    {p' : G →ₗ[ℂ] sections P e τ 0} (hp : FixedBlock P e τ N p)
    (hp' : FixedBlock P e τ N' p') (hn : N' ≤ N) :
    ∃ i : H →L[ℂ] G, ∀ x, p' (i x) = p x := by
  apply liftMap p p' hp'.1
  intro x
  refine (hp'.2 _).mpr fun y n => ?_
  exact (hp.2 _).mp ⟨x, rfl⟩ y ⟨n.val, hn n.prop⟩

end FixedBlock

namespace StandardIntegral

/-- The Iwasawa factorization used to recover a section from its compact values. -/
def Factors (P : SourceLevi X M) : Prop :=
  ∀ g, ∃ (m : rationalPoints M.G) (n : P.L.chart.U) (k : P.L.chart.K),
    g = P.L.chart.i m * n.val * k.val

/-- Quotient measures for the same radical pair differ by a nonzero scalar. -/
theorem measure_eq (m m' : RadicalMeasure P Q) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ m.ν = c • m'.ν := by
  let : LocallyCompactSpace Q.L.chart.U := Q.L.chart.closed.locallyCompactSpace
  let : LocallyCompactSpace (P.L.chart.U.subgroupOf Q.L.chart.U) := m.closed.locallyCompactSpace
  let : SecondCountableTopology Q.L.chart.U :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology (P.L.chart.U.subgroupOf Q.L.chart.U) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨c, hc, he⟩ := exists_eq_smul_of_isMulRightInvariant m.dh m'.dh
  have hm := IsCompatible.smul_eq_smul m.closed m.compat m'.compat (a := 1)
    (one_smul _ _).symm he
  rw [one_smul] at hm
  exact ⟨c, hc, hm.symm⟩

open HarmonicAnalysis.SmoothWeakIntegral

theorem uniqueWeak {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {f : Y → τ.π}
    {v w : τ.π} (h : HasIntegral τ.π.representation ν f v)
    (h' : HasIntegral τ.π.representation ν f w) : v = w := by
  refine HasIntegral.unique ?_ τ.π.isSmooth h h'
  intro U
  obtain ⟨V, hV, hVc, _⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance
    (rationalPoints M.G) ∅ U
  exact ⟨V, hVc, hV⟩

variable {p : H →ₗ[ℂ] sections P e τ 0} {p' : G →ₗ[ℂ] sections P e τ 0}
  {q : K →ₗ[ℂ] sections Q e τ 0} {q' : L →ₗ[ℂ] sections Q e τ 0}
  {m m' : RadicalMeasure P Q} {z : ComplexTwist Λ} {A : H →L[ℂ] K} {B : G →L[ℂ] L}

private theorem unique (hP : Factors P) (hQ : Factors Q) (hq : Function.Injective q)
    {A' : H →L[ℂ] K} (ha : StandardIntegral P Q e τ m p q z A)
    (ha' : StandardIntegral P Q e τ m p q z A') : A = A' := by
  ext x
  apply hq
  apply Subtype.ext
  funext y
  obtain ⟨b, u, k, rfl⟩ := hQ y
  rw [(q (A x)).prop.2, (q (A' x)).prop.2]
  obtain ⟨f, hf, h⟩ := ha x k
  obtain ⟨f', hf', h'⟩ := ha' x k
  have he : f = f' := by
    funext t
    obtain ⟨a, rfl⟩ := (leftQuotient_isOpenQuotientMap _).surjective t
    obtain ⟨b', u', k', hy⟩ := hP (a.val * k.val)
    rw [hf a b' u' k' hy, hf' a b' u' k' hy]
  subst f'
  rw [uniqueWeak h h']

private theorem fixed (hP : Factors P) (hQ : Factors Q) (hp : FixedBlock P e τ N p)
    (hnP : N.toSubgroup ≤ P.L.chart.K) (hnQ : N.toSubgroup ≤ Q.L.chart.K)
    {i : H →L[ℂ] G} (hi : ∀ x, p' (i x) = p x)
    (hb : StandardIntegral P Q e τ m' p' q' z B) (x : H) (y : rationalPoints X.G) (n : N) :
    (q' (B (i x))).val (y * n.val) = (q' (B (i x))).val y := by
  obtain ⟨b, u, k, rfl⟩ := hQ y
  rw [mul_assoc, (q' (B (i x))).prop.2, (q' (B (i x))).prop.2]
  let kn : Q.L.chart.K := ⟨k.val * n.val, Q.L.chart.K.mul_mem k.prop (hnQ n.prop)⟩
  obtain ⟨f, hf, h⟩ := hb (i x) k
  obtain ⟨f', hf', h'⟩ := hb (i x) kn
  have he : f' = f := by
    funext t
    obtain ⟨a, rfl⟩ := (leftQuotient_isOpenQuotientMap _).surjective t
    obtain ⟨b', u', k', hy⟩ := hP (a.val * k.val)
    let k'n : P.L.chart.K := ⟨k'.val * n.val, P.L.chart.K.mul_mem k'.prop (hnP n.prop)⟩
    have hy' : a.val * kn.val = P.L.chart.i b' * u'.val * k'n.val := by
      change a.val * (k.val * n.val) = _ * (k'.val * n.val)
      rw [← mul_assoc, hy, mul_assoc _ k'.val n.val]
    rw [hf' a b' u' k'n hy', hf a b' u' k' hy, hi]
    change _ • (p x).val (a.val * (k.val * n.val)) = _
    rw [← mul_assoc, (hp.2 (p x)).mp ⟨x, rfl⟩ _ n]
  subst f'
  exact congrArg (fun v => inducingFactor Q e 0 b • τ.π.representation b v) (uniqueWeak h' h)

private theorem restrict [FiniteDimensional ℂ H]
    (hP : Factors P) (hQ : Factors Q) (hp : FixedBlock P e τ N p) (hq : FixedBlock Q e τ N q)
    (hnP : N.toSubgroup ≤ P.L.chart.K) (hnQ : N.toSubgroup ≤ Q.L.chart.K)
    {i : H →L[ℂ] G} (hi : ∀ x, p' (i x) = p x)
    {c : ℝ≥0} (hc : m.ν = c • m'.ν)
    (hb : StandardIntegral P Q e τ m' p' q' z B) :
    ∃ T, StandardIntegral P Q e τ m p q z T ∧
      ∀ x, q (T x) = (c : ℂ) • q' (B (i x)) := by
  let r := (c : ℂ) • (q'.comp (B.comp i).toLinearMap)
  have hr : ∀ x, r x ∈ LinearMap.range q := by
    intro x
    apply (LinearMap.range q).smul_mem
    exact (hq.2 _).mpr (fixed hP hQ hp hnP hnQ hi hb x)
  obtain ⟨T, hT⟩ := FixedBlock.liftMap r q hq.1 hr
  refine ⟨T, ?_, hT⟩
  intro x k
  obtain ⟨f, hf, h⟩ := hb (i x) k
  refine ⟨f, by simpa only [hi] using hf, ?_⟩
  rw [hc, hT]
  intro ℓ
  refine ⟨(h ℓ).1.smul_measure_nnreal, ?_⟩
  change _ = ℓ.val ((c : ℂ) • (q' (B (i x))).val k.val)
  rw [integral_smul_nnreal_measure, (h ℓ).2, map_smul, NNReal.smul_def, Complex.real_smul]
  rfl

/-- The continued operators on two nested fixed spaces agree on the smaller
space up to a single nonzero scalar, independent of the unramified twist. -/
theorem compare [FiniteDimensional ℂ H] [FiniteDimensional ℂ L]
    (hl : FullLattice Λ) (hP : Factors P) (hQ : Factors Q)
    (hp : FixedBlock P e τ N p) (hq : FixedBlock Q e τ N q)
    (hq' : Function.Injective q') (hnP : N.toSubgroup ≤ P.L.chart.K)
    (hnQ : N.toSubgroup ≤ Q.L.chart.K) {i : H →L[ℂ] G} {j : K →L[ℂ] L}
    (hi : ∀ x, p' (i x) = p x) (hj : ∀ x, q' (j x) = q x)
    {J : IntertwinerFraction Λ H K} {J' : IntertwinerFraction Λ G L}
    (ha : J.Continues P Q e τ m p q) (hb : J'.Continues P Q e τ m' p' q') :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ s ∈ J.regular, s ∈ J'.regular →
      ∀ x, j (J.imaginary s x) = c • J'.imaginary s (i x) := by
  obtain ⟨c, hc, hcc⟩ := measure_eq m m'
  let D := {z | ∃ T, StandardIntegral P Q e τ m p q z T}
  let D' := {z | ∃ T, StandardIntegral P Q e τ m' p' q' z T}
  have hsub : interior D' ⊆ interior D := by
    apply interior_mono
    rintro z ⟨T, hT⟩
    obtain ⟨U, hU, _⟩ := restrict hP hQ hp hq hnP hnQ hi hcc hT
    exact ⟨U, hU⟩
  obtain ⟨⟨a, _, ha₀⟩, hJa⟩ := ha
  obtain ⟨⟨b, hb₀, hb₁⟩, hJb⟩ := hb
  have hb₂ : {z | laurent J'.den (twistValues z) ≠ 0} ∈ 𝓝 b :=
    (ComplexTwist.continuous_laurent J'.den).continuousAt.eventually_ne hb₁
  obtain ⟨w, ⟨hw, hw'⟩, hwa⟩ := ComplexTwist.exists_nearby hl J.den ha₀
    (inter_mem (isOpen_interior.mem_nhds (show b ∈ interior D' from hb₀)) hb₂)
  have he : ∀ᶠ z in 𝓝 w, laurent J.den (twistValues z) ≠ 0 ∧
      laurent J'.den (twistValues z) ≠ 0 ∧
      ∀ x, j (J.value (twistValues z) x) = (c : ℂ) • J'.value (twistValues z) (i x) := by
    filter_upwards [isOpen_interior.mem_nhds (show w ∈ interior D' from hw),
      (ComplexTwist.continuous_laurent J.den).continuousAt.eventually_ne hwa,
      (ComplexTwist.continuous_laurent J'.den).continuousAt.eventually_ne hw'] with z hz haz hbz
    obtain ⟨T, hT, hTx⟩ := restrict hP hQ hp hq hnP hnQ hi hcc (hJb z hz hbz)
    have heq := unique hP hQ hq.1 (hJa z (hsub hz) haz) hT
    refine ⟨haz, hbz, fun x => hq' ?_⟩
    rw [hj, heq, hTx, map_smul]
  refine ⟨c, by exact_mod_cast hc, ?_⟩
  intro s hs hs' x
  exact J.compare_values hl J' i j (c : ℂ) he (ComplexTwist.unitary s) hs.1 hs'.1 x

end StandardIntegral
end Langlands.Stabilization.Local.WeightedPadic
