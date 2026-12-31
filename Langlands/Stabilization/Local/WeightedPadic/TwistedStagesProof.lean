import Langlands.Stabilization.Local.WeightedPadic.TwistedStages
import Langlands.Endoscopy.TwistedSpaceChart
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicJacobian
import Langlands.Stabilization.Local.SpectralMeasureProof

/-! # Transitivity in the twisted section model -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v w

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M N : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
  {P : SourceLevi X N} {L : SourceLevi X M} {Q : SourceLevi M N}
  {e : Weighted.HeightImage M.α ≃+ Λ} {d : Weighted.HeightImage N.α ≃+ Γ}
  {s : RealTorus Λ} {ν «μ» : RealTorus Γ} {τ : TemperedOmega.{u} N} {π : TemperedOmega.{u} M}

/-- Realize the inner family on its actual space of sections, given preservation
of finite length, unitarity and temperedness. -/
theorem realizesWithModel [CharZero F] (hi : TwistedInductionStatement.{u,w,0})
    (hM : AdmissibleCharacter M) (hΓ : FullLattice Γ) {R₀ I}
    (hR : SameRestriction Q d τ R₀) (hI : Induces Q d τ R₀ I)
    (ht : ∀ ν, (SmoothRep.of (I.ρ ν) (I.admissible ν).1).HasFiniteLength ∧
      (∃ h : InvariantPositiveForm (I.ρ ν), ∀ v w, h.inner (I.origin ν v) (I.origin ν w) =
        h.inner v w) ∧ TemperedConstituents M (SmoothRep.of (I.ρ ν) (I.admissible ν).1)) :
    ∃ π, RealizesInduction τ I π ∧ ∀ ν, Nonempty (InnerModel Q d τ ν (π ν)) := by
  have hi' := ((hi Q d τ hM hΓ).2 R₀ hR).2 I hI
  let π : RealTorus Γ → TemperedOmega.{u} M := fun ν =>
    ⟨SmoothRep.of (I.ρ ν) (I.admissible ν).1, I.admissible ν, (ht ν).1,
      LinearEquiv.ofBijective (I.origin ν) (hi'.1 ν), hi'.2.1 ν, (ht ν).2.1, (ht ν).2.2⟩
  refine ⟨π, fun ν => rfl, fun ν => ⟨⟨R₀ ν, ?_, ?_⟩⟩⟩
  · exact fun m v y => hI.1 ν m v y
  · intro v
    have he := hI.2 ν (Q.L.chart.j 1) v 1 1 1 (by
      rw [one_mul, (rationalTwist M.α).right_one])
    simpa only [map_one, Units.val_one, one_mul, Module.End.one_apply, twistedFactor] using! he

namespace StageNormalization

open MeasureTheory
open scoped ENNReal NNReal

/-- The twisted modulus becomes multiplicative after dividing by its origin value. -/
theorem root_mul (L : SourceLevi X M) (m n : rationalPoints M.G) :
    L.L.chart.root (m * n) * L.L.chart.root 1 = L.L.chart.root m * L.L.chart.root n := by
  let C := L.L.chart
  let : LocallyCompactSpace C.U := C.closed.locallyCompactSpace
  let k := (C.adU 1).symm.trans (C.adU m)
  have hk (u : C.U) : (k u).val = C.i m * u.val * (C.i m)⁻¹ := by
    obtain ⟨v, rfl⟩ := (C.adU 1).surjective u
    change (C.adU m ((C.adU 1).symm (C.adU 1 v))).val = _
    have hj : C.j m = (rationalTwist X.α).left (C.i m) (C.j 1) := by
      exact (congrArg C.j (mul_one m).symm).trans (C.left m 1)
    rw [ContinuousMulEquiv.symm_apply_apply, C.restrict, hj, TwistedSpace.ad_left,
      MulEquiv.trans_apply, MulAut.conj_apply, C.restrict]
  let c (x : rationalPoints M.G) := ((C.root x : ℝ≥0∞) ^ 2)⁻¹
  have ht (x : rationalPoints M.G) : c (m * x) • C.du = c x • C.du.map k := by
    have he : ⇑(C.adU (m * x)) = k ∘ C.adU x := by
      funext u
      apply Subtype.ext
      have hj : C.j (m * x) = (rationalTwist X.α).left (C.i m) (C.j x) := C.left m x
      rw [Function.comp_apply, hk, C.restrict, hj, TwistedSpace.ad_left,
        MulEquiv.trans_apply, MulAut.conj_apply, C.restrict]
    unfold c
    have hkmeas : Measurable (⇑k) := k.continuous.measurable
    have hxmeas : Measurable (⇑(C.adU x)) := (C.adU x).continuous.measurable
    rw [← C.modulus, he, ← Measure.map_map hkmeas hxmeas,
      C.modulus, Measure.map_smul _ hkmeas.aemeasurable]
  have h1 := ht 1
  rw [mul_one] at h1
  have hs : (c (m * n) * c 1) • C.du = (c m * c n) • C.du := by
    rw [mul_comm _ (c 1), mul_comm (c m), mul_smul, mul_smul, ht, h1, smul_comm]
  apply (sq_eq_sq₀ zero_le zero_le).mp
  apply ParabolicChart.scale_unique C.du
  have hinv (x y : ℝ≥0) : ((x : ℝ≥0∞) * (y : ℝ≥0∞))⁻¹ =
      (x : ℝ≥0∞)⁻¹ * (y : ℝ≥0∞)⁻¹ :=
    ENNReal.mul_inv (Or.inr ENNReal.coe_ne_top) (Or.inl ENNReal.coe_ne_top)
  simp only [mul_pow, ENNReal.coe_mul, hinv]
  simpa only [ENNReal.coe_pow] using hs

private theorem zero_phase (x : Λ) : phase x 0 = 1 := by
  change phase x (QuotientAddGroup.mk (0 : E →ₗ[ℝ] ℝ)) = 1
  rw [phase_mk, LinearMap.zero_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

/-- For the unshifted outer induction, only the radical and product modulus
identities remain to be checked. -/
theorem of_roots (e : Weighted.HeightImage M.α ≃+ Λ) (d : Weighted.HeightImage N.α ≃+ Γ)
    (ν : RealTorus Γ)
    (hu : ∀ u : Q.L.chart.U, L.L.chart.root u.val = L.L.chart.root 1)
    (hp : ∀ n, P.L.chart.root n = L.L.chart.root (Q.L.chart.j n) * Q.L.chart.root n) :
    StageNormalization P L Q e d 0 ν ν := by
  have hr (m n) : (L.L.chart.root (m * n) : ℂ) * L.L.chart.root 1 =
      (L.L.chart.root m : ℂ) * L.L.chart.root n := by exact_mod_cast root_mul L m n
  have h₁ : (L.L.chart.root 1 : ℂ) ≠ 0 := by exact_mod_cast (L.L.chart.positive 1).ne'
  have hm (x y) : inducingFactor L e 0 (x * y) =
      inducingFactor L e 0 x * inducingFactor L e 0 y := by
    simp only [inducingFactor, zero_phase, mul_one]
    rw [div_mul_div_comm, div_eq_div_iff h₁ (mul_ne_zero h₁ h₁), ← mul_assoc, hr]
  refine ⟨by simp [inducingFactor, zero_phase, div_self h₁], hm, ?_, ?_⟩
  · intro n u
    have hq : (Q.L.chart.root 1 : ℂ) ≠ 0 := by exact_mod_cast (Q.L.chart.positive 1).ne'
    have hz : (L.L.chart.root Q.L.z : ℂ) ≠ 0 := by exact_mod_cast (L.L.chart.positive Q.L.z).ne'
    rw [hm]
    simp only [inducingFactor, zero_phase, mul_one, hu, div_self h₁, hp, Q.L.origin, map_one,
      one_mul, NNReal.coe_mul, Complex.ofReal_mul]
    rw [← mul_assoc, div_mul_div_comm]
    congr 1
    rw [div_eq_div_iff (mul_ne_zero h₁ hq) (mul_ne_zero hz hq)]
    calc
      _ = ((L.L.chart.root (Q.L.chart.i n) : ℂ) * L.L.chart.root Q.L.z) *
          ((Q.L.chart.root n : ℂ) * Q.L.chart.root 1) := by ring
      _ = _ := by rw [← hr]; ring
  · simp only [twistedFactor, zero_phase, mul_one, hp, NNReal.coe_mul, Complex.ofReal_mul,
      mul_assoc]

private theorem points (hc : SameComposite P L Q) (n : rationalPoints N.G) :
    P.L.chart.i n = L.L.chart.i (Q.L.chart.i n) := by
  rw [P.L.points, hc.1, L.L.points, Q.L.points]
  simp [rationalPoints.map_apply]

private theorem normalizes (L : SourceLevi X M) (m : rationalPoints M.G)
    (u : L.L.chart.U) : ∃ v : L.L.chart.U, L.L.chart.i m * u.val = v.val * L.L.chart.i m := by
  let a := (L.L.chart.adU 1).symm u
  have h : (rationalTwist X.α).ad (L.L.chart.j 1) a.val = u.val := by
    rw [← L.L.chart.restrict, show L.L.chart.adU 1 a = u from (L.L.chart.adU 1).apply_symm_apply u]
  have hj : L.L.chart.j m = (rationalTwist X.α).left (L.L.chart.i m) (L.L.chart.j 1) := by
    exact (congrArg L.L.chart.j (mul_one m).symm).trans (L.L.chart.left m 1)
  refine ⟨L.L.chart.adU m a, ?_⟩
  rw [L.L.chart.restrict, hj, TwistedSpace.ad_left, MulEquiv.trans_apply, h,
    MulAut.conj_apply, inv_mul_cancel_right]

variable (B : InnerModel Q d τ ν π) (hc : SameComposite P L Q) (hr : RadicalProduct P L Q)
  (h : StageNormalization P L Q e d s ν «μ»)

include h in
theorem nonzero (m : rationalPoints M.G) : inducingFactor L e s m ≠ 0 := by
  intro hz
  have hm := h.mul m m⁻¹
  rw [mul_inv_cancel, h.one, hz, zero_mul] at hm
  exact one_ne_zero hm

private theorem factor_lc : IsLocallyConstant (inducingFactor L e s) :=
  L.L.chart.smooth.comp₂ (Weighted.twistedHeight M.α).loc
    (fun r x => ((r : ℂ) / (L.L.chart.root 1 : ℂ)) *
      phase (e ((Weighted.twistedHeight M.α).origin + x)) s)

private theorem at_levi (f : sections L e π s) (x : rationalPoints X.G)
    (m y : rationalPoints M.G) :
    (B.T (f.val (L.L.chart.i m * x))).val y =
      inducingFactor L e s m • (B.T (f.val x)).val (y * m) := by
  have hf := f.property.2 m 1 x
  rw [Subgroup.coe_one, mul_one] at hf
  rw [hf, map_smul]
  change inducingFactor L e s m • (B.T (π.π.representation m (f.val x))).val y = _
  rw [B.translate]

include hc hr h in
private theorem evaluation_mem (f : sections L e π s) :
    (fun x => (B.T (f.val x)).val 1) ∈ sections P d τ «μ» := by
  refine ⟨f.property.1.comp (fun v => (B.T v).val 1), ?_⟩
  intro n a x
  obtain ⟨u, hu, v, hv, he⟩ := (hr a.val).mp a.property
  let b : Q.L.chart.U := ⟨v, hv⟩
  have harg : P.L.chart.i n * a.val * x =
      L.L.chart.i (Q.L.chart.i n) * u * (L.L.chart.i v * x) := by
    rw [points hc, he, mul_assoc, mul_assoc, mul_assoc]
  change (B.T (f.val (P.L.chart.i n * a.val * x))).val 1 = _
  rw [harg, f.property.2 (Q.L.chart.i n) ⟨u, hu⟩, map_smul]
  change inducingFactor L e s (Q.L.chart.i n) •
    (B.T (π.π.representation (Q.L.chart.i n) (f.val (L.L.chart.i v * x)))).val 1 = _
  have hq := (B.T (f.val x)).property.2 n b 1
  rw [mul_one] at hq
  rw [B.translate, one_mul, at_levi B, hq, smul_smul, ← h.mul, smul_smul, h.composite n b]

private def evaluate (B : InnerModel Q d τ ν π) (hc : SameComposite P L Q)
    (hr : RadicalProduct P L Q) (h : StageNormalization P L Q e d s ν «μ») :
    sections L e π s →ₗ[ℂ] sections P d τ «μ» where
  toFun f := ⟨_, evaluation_mem B hc hr h f⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    change (B.T (f.val x + g.val x)).val 1 = _
    rw [map_add]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change (B.T (c • f.val x)).val 1 = _
    rw [map_smul]
    rfl

private theorem injective : Function.Injective (evaluate B hc hr h) := by
  intro f g hfg
  apply Subtype.ext
  funext x
  apply B.T.injective
  apply Subtype.ext
  funext m
  have he := congrArg (fun v : sections P d τ «μ» => v.val (L.L.chart.i m * x)) hfg
  change (B.T (f.val (L.L.chart.i m * x))).val 1 = (B.T (g.val (L.L.chart.i m * x))).val 1 at he
  rw [at_levi B, at_levi B, one_mul] at he
  exact smul_right_injective _ (h.nonzero m) he

include hc hr h in
private theorem unpack_mem (f : sections P d τ «μ») (x : rationalPoints X.G) :
    (fun m => (inducingFactor L e s m)⁻¹ • f.val (L.L.chart.i m * x)) ∈ sections Q d τ ν := by
  refine ⟨(factor_lc (L := L) (e := e) (s := s)).comp₂
    (f.property.1.comp_continuous (L.L.chart.i.continuous.mul continuous_const))
    (fun c v => c⁻¹ • v), ?_⟩
  intro n u m
  have hv : L.L.chart.i u.val ∈ P.L.chart.U :=
    (hr _).mpr ⟨1, L.L.chart.U.one_mem, u.val, u.property, (one_mul _).symm⟩
  have he : L.L.chart.i (Q.L.chart.i n * u.val * m) * x =
      P.L.chart.i n * L.L.chart.i u.val * (L.L.chart.i m * x) := by
    rw [points hc, map_mul, map_mul, mul_assoc]
  change (inducingFactor L e s (Q.L.chart.i n * u.val * m))⁻¹ •
    f.val (L.L.chart.i (Q.L.chart.i n * u.val * m) * x) = _
  rw [he, f.property.2 n ⟨_, hv⟩, h.mul, ← h.composite n u, map_smul, smul_smul, smul_smul]
  congr 1
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ (h.nonzero _), mul_comm]

private def unpack (hc : SameComposite P L Q) (hr : RadicalProduct P L Q)
    (h : StageNormalization P L Q e d s ν «μ») (f : sections P d τ «μ») (x : rationalPoints X.G) :
    sections Q d τ ν := ⟨_, unpack_mem hc hr h f x⟩

private theorem outer_invariant (f : sections P d τ «μ») (u : L.L.chart.U)
    (x : rationalPoints X.G) (hr : RadicalProduct P L Q) :
    f.val (u.val * x) = f.val x := by
  have hv : u.val ∈ P.L.chart.U :=
    (hr _).mpr ⟨u.val, u.property, 1, Q.L.chart.U.one_mem, by rw [map_one, mul_one]⟩
  have hp := (f.property.2 1 ⟨_, hv⟩ x).trans (f.property.2 1 1 x).symm
  simpa only [map_one, Subgroup.coe_one, one_mul] using hp

private theorem unpack_covariant (f : sections P d τ «μ») (m : rationalPoints M.G)
    (u : L.L.chart.U) (x : rationalPoints X.G) :
    B.T.symm (unpack hc hr h f (L.L.chart.i m * u.val * x)) =
      inducingFactor L e s m • π.π.representation m (B.T.symm (unpack hc hr h f x)) := by
  apply B.T.injective
  rw [B.T.apply_symm_apply, map_smul]
  apply Subtype.ext
  funext y
  change _ = inducingFactor L e s m •
    (B.T (π.π.representation m (B.T.symm (unpack hc hr h f x)))).val y
  rw [B.translate, B.T.apply_symm_apply]
  change (inducingFactor L e s y)⁻¹ • f.val (L.L.chart.i y * (L.L.chart.i m * u.val * x)) =
    inducingFactor L e s m • (inducingFactor L e s (y * m))⁻¹ • f.val (L.L.chart.i (y * m) * x)
  obtain ⟨v, hv⟩ := normalizes L (y * m) u
  have he : L.L.chart.i y * (L.L.chart.i m * u.val * x) = v.val * (L.L.chart.i (y * m) * x) := by
    rw [← mul_assoc, ← mul_assoc, ← map_mul, hv, mul_assoc]
  rw [he, outer_invariant f v _ hr, h.mul, mul_inv_rev, smul_smul,
    mul_inv_cancel_left₀ (h.nonzero _)]

private theorem surjective {R₂ I₂} (hi : Induces P d τ R₂ I₂) :
    Function.Surjective (evaluate B hc hr h) := by
  intro f
  obtain ⟨K, hK⟩ := (I₂.admissible «μ»).1 ((R₂ «μ»).symm f)
  have hfix (x : rationalPoints X.G) (k : K) : f.val (x * k.val) = f.val x := by
    have he : I₂.ρ «μ» k.val ((R₂ «μ»).symm f) = (R₂ «μ»).symm f := hK k
    have ht := hi.1 «μ» k.val ((R₂ «μ»).symm f) x
    rw [he, LinearEquiv.apply_symm_apply] at ht
    exact ht.symm
  have hl : IsLocallyConstant (fun x => B.T.symm (unpack hc hr h f x)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have hmem : ∀ᶠ y in 𝓝 x, x⁻¹ * y ∈ K :=
      (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
        (K.isOpen.mem_nhds (show x⁻¹ * x ∈ K by rw [inv_mul_cancel]; exact K.one_mem))
    filter_upwards [hmem] with y hy
    apply congrArg B.T.symm
    apply Subtype.ext
    funext m
    change (inducingFactor L e s m)⁻¹ • f.val (L.L.chart.i m * y) =
      (inducingFactor L e s m)⁻¹ • f.val (L.L.chart.i m * x)
    rw [← hfix (L.L.chart.i m * x) ⟨_, hy⟩, mul_assoc, mul_inv_cancel_left]
  let g : sections L e π s := ⟨_, hl, unpack_covariant B hc hr h f⟩
  refine ⟨g, ?_⟩
  apply Subtype.ext
  funext x
  change (B.T (B.T.symm (unpack hc hr h f x))).val 1 = f.val x
  rw [LinearEquiv.apply_symm_apply]
  change (inducingFactor L e s 1)⁻¹ • f.val (L.L.chart.i 1 * x) = _
  rw [h.one, inv_one, one_smul, map_one, one_mul]

end StageNormalization

set_option maxHeartbeats 800000 in
open StageNormalization in
theorem twistedStages : TwistedStagesStatement.{u,v,w} := by
  intro F _ _ _ _ X M N E _ _ Λ D _ _ Γ P L Q e d s ν «μ» τ π B hc hr h R₁ I₁ R₂ I₂ h₁ h₂
  let A := (R₁ s).trans ((LinearEquiv.ofBijective (evaluate B hc hr h)
    ⟨injective B hc hr h, surjective B hc hr h h₂⟩).trans (R₂ «μ»).symm)
  have ha (f : sections L e π 0) (x) :
      (R₂ «μ» (A f)).val x = (B.T ((R₁ s f).val x)).val 1 := by
    change (R₂ «μ» ((R₂ «μ»).symm (evaluate B hc hr h (R₁ s f)))).val x = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hρ (g) (f) : A (I₁.ρ s g f) = I₂.ρ «μ» g (A f) := by
    apply (R₂ «μ»).injective
    apply Subtype.ext
    funext x
    rw [ha, h₁.1, h₂.1, ha]
  have ho (f) : A (I₁.origin s f) = I₂.origin «μ» (A f) := by
    apply (R₂ «μ»).injective
    apply Subtype.ext
    funext x
    obtain ⟨y, hy⟩ := ((rationalTwist X.α).right_bijective (P.L.chart.j 1)).2 (x * 1)
    have hw := h₂.2 «μ» 1 (A f) x 1 y hy.symm
    rw [hc.2] at hy
    have hv := h₁.2 s 1 f x (Q.L.chart.j 1) y hy.symm
    simp only [map_one, Module.End.one_apply] at hv hw
    rw [ha, hv, map_smul, hw, ha]
    change ((X.D.ω y : ℂ) * _ * _) •
        (B.T (π.π.representation (Q.L.chart.j 1) (π.A ((R₁ s f).val y)))).val 1 =
      ((X.D.ω y : ℂ) * _ * _) • τ.A ((B.T ((R₁ s f).val y)).val 1)
    rw [B.twisted, smul_smul, mul_assoc (X.D.ω y : ℂ), mul_assoc (X.D.ω y : ℂ)]
    change ((X.D.ω y : ℂ) * (twistedFactor L e s (Q.L.chart.j 1) * twistedFactor Q d ν 1)) • _ =
      ((X.D.ω y : ℂ) * _ * _) • _
    rw [h.origin, mul_assoc]
    rfl
  refine ⟨A, ha, hρ, ho, fun f => ?_⟩
  apply LinearMap.ext
  intro v
  obtain ⟨w, rfl⟩ := A.surjective v
  change (Character.finiteRankIntegratedAction X.D.dg (I₂.ρ «μ») (I₂.admissible «μ») f).val
      (I₂.origin «μ» (A w)) =
    A ((I₁.integrated X.D.dg s f).val (A.symm (A w)))
  rw [← ho, Character.finiteRankIntegratedAction_equivariant X.D.dg (I₁.ρ s)
    (I₁.admissible s) (I₂.ρ «μ») (I₂.admissible «μ») A hρ, FiniteRankEnd.conjugate_apply,
    A.symm_apply_apply, A.symm_apply_apply]
  rfl

end Langlands.Stabilization.Local.WeightedPadic
