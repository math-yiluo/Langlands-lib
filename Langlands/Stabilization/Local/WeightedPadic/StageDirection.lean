import Langlands.Stabilization.Local.WeightedPadic.StageCoefficient

/-! # Comparison of a directed pair of standard operators -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral StandardChart StageCoefficient
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

open private StageNormalization.evaluation_mem StageNormalization.points StageNormalization.zero_phase from
  Langlands.Stabilization.Local.WeightedPadic.TwistedStagesProof
open private StandardChart.countable from
  Langlands.Stabilization.Local.WeightedPadic.IntertwiningFourier

universe u v w

namespace StageDirection

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M N : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
  {L L' : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ}
  {Q : SourceLevi M N} {d : Weighted.HeightImage N.α ≃+ Γ}
  {P P' : SourceLevi X N} {τ : TemperedOmega.{u} N} {π : TemperedOmega.{u} M}
  {ν : RealTorus Γ}

omit [Module ℝ E] [Module ℝ D] in
private theorem project (hc : SameComposite P L Q) (hr : RadicalProduct P L Q)
    (hk : P.L.chart.K = L.L.chart.K) (x : rationalPoints X.G) :
    projectLinear Q d e (parHeight P d x) = parHeight L e x := by
  obtain ⟨n,a,k,hk',rfl⟩ := decompose P x
  obtain ⟨c,he,_⟩ := (compositeRadical hc hr).1
  obtain ⟨⟨v,u⟩,rfl⟩ := c.surjective a
  rw [parHeight_eq P d _ _ _ hk', he, StageNormalization.points hc, ← mul_assoc,
    ← map_mul, parHeight_eq L e _ _ _ (hk ▸ hk' : k ∈ L.L.chart.K),
    Weighted.twistedHeight_mul, Weighted.twistedHeight_radical Q.L v, add_zero]
  simp [projectLinear, Weighted.leviHeightLinear_point]

private theorem extend_eval (B : InnerModel Q d τ ν π)
    (hc : SameComposite P L Q) (hr : RadicalProduct P L Q) (hk : P.L.chart.K = L.L.chart.K)
    {f : sections L e π 0} {g : sections P d τ 0}
    (h : ∀ k ∈ L.L.chart.K, g.val k = (B.T (f.val k)).val 1) (x : rationalPoints X.G) :
    phase (parHeight P d x) ν • g.val x = (B.T (f.val x)).val 1 := by
  obtain ⟨hu,hp⟩ := (compositeRadical hc hr).2
  have hn := StageNormalization.of_roots e d ν hu hp
  let w : sections P d τ ν := ⟨_, StageNormalization.evaluation_mem B hc hr hn f⟩
  change phase (parHeight P d x) ν • g.val x = w.val x
  obtain ⟨n,u,k,hk',rfl⟩ := decompose P x
  have he : g.val k = w.val k := h _ (hk ▸ hk')
  rw [parHeight_eq P d n u k hk', g.property.2 n u, w.property.2 n u, he, smul_smul]
  rw [inducingFactor, inducingFactor, StageNormalization.zero_phase, mul_one, mul_comm]

private theorem cancel {a b x y : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : b * (a * x) = a * (b * y)) : x = y := by
  rw [mul_left_comm] at h
  exact mul_left_cancel₀ hb (mul_left_cancel₀ ha h)

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open QuotientIntegration in
omit [Module ℝ E] [Module ℝ D] in
theorem project_qHeight (hc : SameComposite P L Q) (hr : RadicalProduct P L Q)
    (hk : P.L.chart.K = L.L.chart.K)
    {J : RadQuotient L L' ≃ₜ RadQuotient P P'}
    (hJ : ∀ u : L'.L.chart.U, ∃ v : P'.L.chart.U, v.val = u.val ∧
      J (leftQuotientMap _ u) = leftQuotientMap _ v)
    (k : rationalPoints X.G) (x : RadQuotient L L') :
    projectLinear Q d e (qHeight P d P' k (J x)) = qHeight L e L' k x := by
  induction x using Quotient.inductionOn with
  | _ u =>
    obtain ⟨u',hu,he⟩ := hJ u
    change J (Quotient.mk _ u) = _ at he
    rw [he]
    change projectLinear Q d e (parHeight P d (u'.val * k)) = parHeight L e (u.val * k)
    rw [hu]
    exact project hc hr hk _

/-- Compare the two fractions wherever their denominators are nonzero.
Invertibility of the operators can then be transferred along the comparison. -/
theorem compare_of_den_ne [CharZero F] (B : InnerModel Q d τ ν π)
    (hΛ : FullLattice Λ) (hΓ : FullLattice Γ)
    (hL : CommonLevi L L') (hP : CommonLevi P P')
    (hc : SameComposite P L Q) (hc' : SameComposite P' L' Q)
    (hr : RadicalProduct P L Q) (hr' : RadicalProduct P' L' Q)
    (hk : P.L.chart.K = L.L.chart.K)
    {H H' V V' : Type}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup H'] [NormedSpace ℂ H'] [FiniteDimensional ℂ H']
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V']
    {K : OpenSubgroup (rationalPoints X.G)} (hK : K.toSubgroup ≤ L.L.chart.K)
    {p : H →ₗ[ℂ] sections L e π 0} {p' : H' →ₗ[ℂ] sections L' e π 0}
    {q : V →ₗ[ℂ] sections P d τ 0} {q' : V' →ₗ[ℂ] sections P' d τ 0}
    (hp : FixedBlock L e π K p) (hp' : FixedBlock L' e π K p')
    (hq : FixedBlock P d τ K q) (hq' : FixedBlock P' d τ K q')
    {m : RadicalMeasure L L'} {n : RadicalMeasure P P'}
    {A : IntertwinerFraction Λ H H'} {A' : IntertwinerFraction Γ V V'}
    (hA : A.Continues L L' e π m p p') (hA' : A'.Continues P P' d τ n q q')
    {i : H ≃ₗ[ℂ] V} {j : H' ≃ₗ[ℂ] V'}
    (hi : ∀ x k, k ∈ L.L.chart.K → (q (i x)).val k = (B.T ((p x).val k)).val 1)
    (hj : ∀ x k, k ∈ L'.L.chart.K → (q' (j x)).val k = (B.T ((p' x).val k)).val 1) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ s, laurent A.den (fun x => phase x s) ≠ 0 →
      ∀ t, laurent A'.den (fun x => phase x t) ≠ 0 →
      (∀ y, phase y t = phase y ν * phase (projectLinear Q d e y) s) →
      ∀ v, j (A.imaginary s v) = c • A'.imaginary t (i v) := by
  obtain ⟨J,hJ,c,hc₀,hmap⟩ := stageRadicalQuotient hL hP hc hc' hr hr' m n
  refine ⟨c,by exact_mod_cast hc₀.ne',?_⟩
  intro s hs t ht hst v
  apply hq'.1
  apply extK
  intro k hk'
  have kl : k ∈ L'.L.chart.K := by rw [← hL.2.2, ← hk, hP.2.2]; exact hk'
  rw [map_smul, hj _ k kl, ← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  rw [map_sub, sub_eq_zero]
  let r : Module.Dual ℂ π.π :=
    { toFun := fun z => l ((B.T z).val 1)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  let a := qHeight L e L' k
  let b := qHeight P d P' k
  let f := fun x => phase (a x) s * r (qSection L e π L' (p v) k x)
  let g := fun y => phase (b y) t * l (qSection P d τ P' (q (i v)) k y)
  let ρ := projectLinear Q d e
  have ha : ∀ x, ρ (b (J x)) = a x := project_qHeight hc hr hk hJ k
  have hg : ∀ x, g (J x) = f x := by
    intro x
    unfold g f
    rw [hst, ha, mul_comm _ (phase _ s), mul_assoc]
    congr 1
    rw [← smul_eq_mul, ← map_smul]
    induction x using Quotient.inductionOn with
    | _ u =>
      obtain ⟨u',hu,he⟩ := hJ u
      change J (Quotient.mk _ u) = _ at he
      rw [he]
      change l (phase (parHeight P d (u'.val * k)) ν • (q (i v)).val (u'.val * k)) =
        l ((B.T ((p v).val (u.val * k))).val 1)
      rw [hu,extend_eval B hc hr hk (hi v)]
  have := n.compat.regular
  let := StandardChart.countable hΓ
  have hsum := transfer ρ a b f g J hc₀ hmap ha hg
    (intertwiningHeightFiber L L' e hL ⟨k,kl⟩) (qHeight_lc P P' d k)
    ((qHeight_lc P P' d k).comp₂ (qSection_lc (Q := P') (q (i v)) k)
      (fun y z => phase y t * l z))
  have hK' : K.toSubgroup ≤ P.L.chart.K := by rw [hk]; exact hK
  obtain ⟨u,hu,eu,vu⟩ := evaluated_of_den_ne hL hΛ hK hp hp' hA s hs v ⟨k,kl⟩ r
  obtain ⟨w,hw,ew,vw⟩ := evaluated_of_den_ne hP hΓ hK' hq hq' hA' t ht (i v) ⟨k,hk'⟩ ((c : ℂ) • l)
  simp only [LinearMap.smul_apply, smul_eq_mul, mul_left_comm (phase _ t) (c : ℂ)] at ew
  have hx := cross_sum ρ A.num.support A.den.support A'.num.support A'.den.support u
    (fun x => phase x s * A.den x) w (fun y => phase y t * A'.den y) _ _ hu hw eu ew hsum
  rw [vu,vw] at hx
  have hz := cancel hs ht hx
  simpa only [Submodule.coe_smul_of_tower, Pi.smul_apply, map_smul, LinearMap.smul_apply] using! hz

theorem compare [CharZero F] (B : InnerModel Q d τ ν π)
    (hΛ : FullLattice Λ) (hΓ : FullLattice Γ)
    (hL : CommonLevi L L') (hP : CommonLevi P P')
    (hc : SameComposite P L Q) (hc' : SameComposite P' L' Q)
    (hr : RadicalProduct P L Q) (hr' : RadicalProduct P' L' Q)
    (hk : P.L.chart.K = L.L.chart.K)
    {H H' V V' : Type}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup H'] [NormedSpace ℂ H'] [FiniteDimensional ℂ H']
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V']
    {K : OpenSubgroup (rationalPoints X.G)} (hK : K.toSubgroup ≤ L.L.chart.K)
    {p : H →ₗ[ℂ] sections L e π 0} {p' : H' →ₗ[ℂ] sections L' e π 0}
    {q : V →ₗ[ℂ] sections P d τ 0} {q' : V' →ₗ[ℂ] sections P' d τ 0}
    (hp : FixedBlock L e π K p) (hp' : FixedBlock L' e π K p')
    (hq : FixedBlock P d τ K q) (hq' : FixedBlock P' d τ K q')
    {m : RadicalMeasure L L'} {n : RadicalMeasure P P'}
    {A : IntertwinerFraction Λ H H'} {A' : IntertwinerFraction Γ V V'}
    (hA : A.Continues L L' e π m p p') (hA' : A'.Continues P P' d τ n q q')
    {i : H ≃ₗ[ℂ] V} {j : H' ≃ₗ[ℂ] V'}
    (hi : ∀ x k, k ∈ L.L.chart.K → (q (i x)).val k = (B.T ((p x).val k)).val 1)
    (hj : ∀ x k, k ∈ L'.L.chart.K → (q' (j x)).val k = (B.T ((p' x).val k)).val 1) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ s ∈ A.regular, ∀ t ∈ A'.regular,
      (∀ y, phase y t = phase y ν * phase (projectLinear Q d e y) s) →
      ∀ v, j (A.imaginary s v) = c • A'.imaginary t (i v) := by
  obtain ⟨c,hc₀,h⟩ := compare_of_den_ne B hΛ hΓ hL hP hc hc' hr hr' hk hK hp hp' hq hq'
    hA hA' hi hj
  exact ⟨c,hc₀,fun s hs t ht => h s hs.1 t ht.1⟩

end StageDirection

end Langlands.Stabilization.Local.WeightedPadic
