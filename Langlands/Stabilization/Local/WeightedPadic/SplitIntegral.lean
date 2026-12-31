import Langlands.Stabilization.Local.WeightedPadic.SplitWeight
import Langlands.Stabilization.Local.WeightedPadic.ShiftedFraction
import Langlands.Stabilization.Local.WeightedPadic.IntegralComparison

/-! # Restricting standard intertwiners to split imaginary twists -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral QuotientIntegration
open HarmonicAnalysis HarishChandraSchwartz HeightChart
open scoped Endoscopy.SimultaneousTransfer.PointInstances ComplexTwist
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {P Q : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ}
  {τ σ : TemperedOmega.{u} M} {t : RealTorus Λ}
  {H K G L : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup L] [NormedSpace ℂ L]
  {N : OpenSubgroup (rationalPoints X.G)}
  {R : ∀ s, sections P e σ 0 ≃ₗ[ℂ] sections P e σ s}
  {S : ∀ s, sections Q e σ 0 ≃ₗ[ℂ] sections Q e σ s}
  {f : (σ.atParameter e t).IntertwiningMap τ.π.representation}
  {d : τ.π.representation.IntertwiningMap (σ.atParameter e t)}

/-- Compact restriction of the untwisted section determines the extension
with any imaginary twist throughout the Iwasawa image. -/
theorem SameRestriction.phase_eval (hr : SameRestriction P e σ R)
    (v : sections P e σ 0) (t : RealTorus Λ) (b : rationalPoints M.G) (u : P.L.chart.U)
    (k : P.L.chart.K) {y} (hy : y = P.L.chart.i b * u.val * k.val) :
    (R t v).val y = phase (e ((Weighted.twistedHeight M.α).height b)) t • v.val y := by
  have hz (x : Λ) : phase x 0 = 1 := by
    change phase x (QuotientAddGroup.mk (0 : E →ₗ[ℝ] ℝ)) = _
    simp only [phase_mk, LinearMap.zero_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  rw [hy, (R t v).property.2, v.property.2, hr t v k.val k.property,
    inducingFactor, inducingFactor, hz, mul_one, mul_smul, smul_comm]

namespace FixedBlock

/-- Transfer a map given on the compact model to fixed coordinates. -/
theorem transfer [FiniteDimensional ℂ H] {p : H →ₗ[ℂ] sections P e σ 0}
    {p' : G →ₗ[ℂ] sections P e τ 0} (hp : FixedBlock P e σ N p)
    (hp' : FixedBlock P e τ N p') (hn : N.toSubgroup ≤ P.L.chart.K)
    (hP : StandardIntegral.Factors P) (T : sections P e σ 0 →ₗ[ℂ] sections P e τ 0)
    (a : σ.π →ₗ[ℂ] τ.π) (ha : ∀ v k, k ∈ P.L.chart.K → (T v).val k = a (v.val k)) :
    ∃ i : H →L[ℂ] G, ∀ x, p' (i x) = T (p x) := by
  have he (x : H) : T (p x) ∈ LinearMap.range p' := by
    apply (hp'.2 _).mpr
    intro y n
    obtain ⟨b, u, k, rfl⟩ := hP y
    rw [mul_assoc, (T (p x)).property.2, (T (p x)).property.2,
      ha _ _ (P.L.chart.K.mul_mem k.property (hn n.property)), ha _ _ k.property,
      (hp.2 _).mp ⟨x, rfl⟩ k.val n]
  let i := p'.leftInverse.comp (T.comp p)
  refine ⟨i.toContinuousLinearMap, fun x => ?_⟩
  change p' (p'.leftInverse (T (p x))) = _
  obtain ⟨y, hy⟩ := he x
  rw [← hy, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hp'.1)]

theorem transfer_up [FiniteDimensional ℂ H] {p : H →ₗ[ℂ] sections P e σ 0}
    {p' : G →ₗ[ℂ] sections P e τ 0} (hp : FixedBlock P e σ N p)
    (hp' : FixedBlock P e τ N p') (hn : N.toSubgroup ≤ P.L.chart.K)
    (hP : StandardIntegral.Factors P) (hr : SameRestriction P e σ R)
    (f : (σ.atParameter e t).IntertwiningMap τ.π.representation) :
    ∃ i : H →L[ℂ] G, ∀ x, p' (i x) = sectionUp (R t) f (p x) := by
  apply hp.transfer hp' hn hP _ f.toLinearMap
  intro v k hk
  rw [sectionUp_eval, hr t v k hk]
  rfl

theorem transfer_down [FiniteDimensional ℂ G] {p : H →ₗ[ℂ] sections P e σ 0}
    {p' : G →ₗ[ℂ] sections P e τ 0} (hp : FixedBlock P e σ N p)
    (hp' : FixedBlock P e τ N p') (hn : N.toSubgroup ≤ P.L.chart.K)
    (hP : StandardIntegral.Factors P) (hr : SameRestriction P e σ R)
    (d : τ.π.representation.IntertwiningMap (σ.atParameter e t)) :
    ∃ i : G →L[ℂ] H, ∀ x, p (i x) = sectionDown (R t) d (p' x) := by
  apply hp'.transfer hp hn hP _ d.toLinearMap
  intro v k hk
  rw [← hr t _ k hk, sectionDown_eval]
  rfl

end FixedBlock

namespace StandardIntegral
open SmoothWeakIntegral

private theorem weak_iff {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {a : Y → σ.π}
    {v : σ.π} (e : Weighted.HeightImage M.α ≃+ Λ) (t : RealTorus Λ) :
    HasIntegral σ.π.representation ν a v ↔ HasIntegral (σ.atParameter e t) ν a v := by
  let D := heightCoordinates (Weighted.twistedHeight M.α) e 0
  let χ := heightCharacter D.linear t
  have ho : IsOpen (χ.ker : Set (rationalPoints M.G)) :=
    D.loc {x | Units.mk0 (phase x t) (Complex.exp_ne_zero _) = 1}
  let U := smoothContragredientTwistEquiv χ σ.π.representation ho
  exact ⟨fun h ℓ => h (U ℓ), fun h ℓ => h (U.symm ℓ)⟩

private theorem weak_scale {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {a : Y → τ.π} {v : τ.π} (h : HasIntegral τ.π.representation ν a v) (c : ℝ≥0) :
    HasIntegral τ.π.representation (c • ν) a ((c : ℂ) • v) := by
  intro ℓ
  refine ⟨(h ℓ).1.smul_measure_nnreal, ?_⟩
  rw [integral_smul_nnreal_measure, (h ℓ).2, map_smul, NNReal.smul_def, Complex.real_smul]
  rfl

variable {p : H →ₗ[ℂ] sections P e σ 0} {p' : G →ₗ[ℂ] sections P e τ 0}
  {q : K →ₗ[ℂ] sections Q e σ 0} {q' : L →ₗ[ℂ] sections Q e τ 0}
  {m m' : RadicalMeasure P Q} {z : ComplexTwist Λ} {A : H →L[ℂ] K} {B : G →L[ℂ] L}
  {i : H →L[ℂ] G} {j : K →L[ℂ] L} {c : ℝ≥0}

private theorem phase_term (hr : SameRestriction P e σ R)
    (hi : ∀ x, p' (i x) = sectionUp (R t) f (p x))
    (x : H) (z : ComplexTwist Λ) (b : rationalPoints M.G) (u : P.L.chart.U)
    (k : P.L.chart.K) {y} (hy : y = P.L.chart.i b * u.val * k.val) :
    twistValues z (e ((Weighted.twistedHeight M.α).height b)) • (p' (i x)).val y =
      f (twistValues (z * ComplexTwist.unitary t) (e ((Weighted.twistedHeight M.α).height b)) •
        (p x).val y) := by
  rw [hi, sectionUp_eval, hr.phase_eval _ _ b u k hy, map_smul, map_smul, smul_smul]
  rfl

private theorem project (hr : SameRestriction P e σ R) (hs : SameRestriction Q e σ S)
    (hd : Function.LeftInverse d f) (hi : ∀ x, p' (i x) = sectionUp (R t) f (p x))
    {r : L →L[ℂ] K} (hrq : ∀ x, q (r x) = sectionDown (S t) d (q' x))
    (hc : m.ν = c • m'.ν) (hb : StandardIntegral P Q e τ m' p' q' z B) :
    ∃ T, StandardIntegral P Q e σ m p q (z * ComplexTwist.unitary t) T := by
  refine ⟨(c : ℂ) • r.comp (B.comp i), fun x k => ?_⟩
  obtain ⟨a, ha, h⟩ := hb (i x) k
  refine ⟨fun u => d (a u), ?_, ?_⟩
  · intro u' b u k' hy
    dsimp only
    rw [ha u' b u k' hy, phase_term hr hi x z b u k' hy, hd _]
  · rw [hc, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, map_smul, hrq]
    change HasIntegral _ _ _ ((c : ℂ) • (sectionDown (S t) d _).val k.val)
    rw [← hs t _ k.val k.property, sectionDown_eval]
    rw [← map_smul d]
    exact (weak_iff e t).mpr ((weak_scale h c).map d)

private theorem compare_on_domain (hP : Factors P) (hr : SameRestriction P e σ R)
    (hs : SameRestriction Q e σ S) (hi : ∀ x, p' (i x) = sectionUp (R t) f (p x))
    (hj : ∀ x, q' (j x) = sectionUp (S t) f (q x)) (hq' : Function.Injective q')
    (hc : m.ν = c • m'.ν)
    (ha : StandardIntegral P Q e σ m p q (z * ComplexTwist.unitary t) A)
    (hb : StandardIntegral P Q e τ m' p' q' z B) (x : H) :
    j (A x) = (c : ℂ) • B (i x) := by
  apply hq'
  rw [map_smul, hj]
  apply sub_eq_zero.mp
  apply section_eq_zero_of_compact Q e
  intro k hk
  obtain ⟨a, ha', h⟩ := ha x ⟨k, hk⟩
  obtain ⟨b, hb', h'⟩ := hb (i x) ⟨k, hk⟩
  have he : b = fun y => f (a y) := by
    funext y
    obtain ⟨u', rfl⟩ := (leftQuotient_isOpenQuotientMap _).surjective y
    obtain ⟨m₀, u, k', hy⟩ := hP (u'.val * k)
    rw [hb' _ _ _ _ hy, ha' _ _ _ _ hy, phase_term hr hi x z m₀ u k' hy]
  subst b
  rw [hc] at h
  change (sectionUp (S t) f (q (A x))).val k - (c : ℂ) • (q' (B (i x))).val k = 0
  apply sub_eq_zero.mpr
  rw [sectionUp_eval, hs t _ k hk]
  exact uniqueWeak (((weak_iff e t).mp h).map f) (weak_scale h' c)

/-- The continued standard intertwiner restricts to the translated summand,
up to the ratio of the two radical measures. -/
theorem compare_split [FiniteDimensional ℂ L]
    (hl : FullLattice Λ) (hP : Factors P) (hQ : Factors Q)
    (hr : SameRestriction P e σ R) (hs : SameRestriction Q e σ S)
    (hd : Function.LeftInverse d f) (hq : FixedBlock Q e σ N q)
    (hq' : FixedBlock Q e τ N q') (hnQ : N.toSubgroup ≤ Q.L.chart.K)
    (hi : ∀ x, p' (i x) = sectionUp (R t) f (p x))
    (hj : ∀ x, q' (j x) = sectionUp (S t) f (q x))
    {J : IntertwinerFraction Λ H K} {J' : IntertwinerFraction Λ G L}
    (ha : J.Continues P Q e σ m p q) (hb : J'.Continues P Q e τ m' p' q') :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ s, s + t ∈ J.regular → s ∈ J'.regular →
      ∀ x, j (J.imaginary (s + t) x) = c • J'.imaginary s (i x) := by
  obtain ⟨c, hc, hcc⟩ := measure_eq m m'
  obtain ⟨r, hrq⟩ := hq.transfer_down hq' hnQ hQ hs d
  let D := {z | ∃ T, StandardIntegral P Q e σ m p q z T}
  let D' := {z | ∃ T, StandardIntegral P Q e τ m' p' q' z T}
  have hsub : ∀ z ∈ D', z * ComplexTwist.unitary t ∈ D := by
    rintro z ⟨T, hT⟩
    exact project hr hs hd hi hrq hcc hT
  obtain ⟨⟨a, _, ha₀⟩, hJa⟩ := ha
  obtain ⟨⟨b, hb₀, hb₁⟩, hJb⟩ := hb
  refine ⟨c, by exact_mod_cast hc, J.compare_translated hl J' t i j c ha₀ hb₁ ?_⟩
  filter_upwards [isOpen_interior.mem_nhds (show b ∈ interior D' from hb₀)] with z hz haz hbz x
  exact compare_on_domain hP hr hs hi hj hq'.1 hcc
    (hJa _ (ComplexTwist.interior_translate hsub hz) haz) (hJb _ hz hbz) x

end StandardIntegral
end Langlands.Stabilization.Local.WeightedPadic
