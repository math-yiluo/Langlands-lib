import Langlands.Stabilization.Local.WeightedPadic.TraceImageInterpolation
import Langlands.Stabilization.Local.WeightedPadic.TwistedInductionProof
import Langlands.Stabilization.Local.WeightedPadic.IntegratedPolynomialProof
import Langlands.BaseChange.TwistedCharacter.HeckeCornerRestriction
import Langlands.Representation.Hecke.CommonInvarianceProof
import Langlands.Representation.Twist.UnitaryModCenterProof
import Langlands.Representation.Category.Twist
import Langlands.Representation.Unitary.Twist
import Langlands.Representation.Smooth.IrreducibleRealization

/-! # The uniform trace image by induction on the inducing dimension -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open HarishChandraSchwartz
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M N : SourceSpace F}

/-- The uniform trace image for a single source, with linearity on the
invisible and tempered spans incorporated. -/
def Realizes (M : SourceSpace F) : Prop :=
  ∀ H : Level M, ∃ U : Level M, ∀ a : Dist M →ₗ[ℂ] ℂ,
    (∀ x ∈ blind.{u} M H, a x = 0) → Good.{u} M a →
    ∃ f : Tests M, IsBiInvariant U.toSubgroup f ∧ ∀ x ∈ tempered.{u} M, x f = a x

#check Realizes

private def eval (f : Tests M) : Dist M →ₗ[ℂ] ℂ :=
  Module.Dual.eval ℂ (Tests M) f

private theorem on_blind (H : Level M) (a : Dist M →ₗ[ℂ] ℂ)
    (ha : ∀ τ : TemperedOmega.{u} M, NoFixed M H τ → a τ.trace = 0) :
    ∀ x ∈ blind.{u} M H, a x = 0 := by
  have h : blind.{u} M H ≤ LinearMap.ker a := by
    apply Submodule.span_le.mpr
    rintro x ⟨τ, hτ, rfl⟩
    exact ha τ hτ
  exact fun _ hx => h hx

private theorem on_tempered (f : Tests M) (a : Dist M →ₗ[ℂ] ℂ)
    (h : ∀ τ : TemperedOmega.{u} M, τ.trace f = a τ.trace) :
    ∀ x ∈ tempered.{u} M, x f = a x := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨τ, rfl⟩ := hx; exact h τ
  | zero => rw [map_zero]; rfl
  | add x y _ _ hx hy => rw [LinearMap.add_apply, map_add, hx, hy]
  | smul c x _ hx => rw [LinearMap.smul_apply, map_smul, hx]

private theorem eval_level (f : Tests M) : ∃ K : Level M,
    ∀ τ : TemperedOmega.{u} M, NoFixed M K τ → τ.trace f = 0 := by
  obtain ⟨K, _, hK, hKf⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance
    (rationalPoints M.G) {f} ⊤
  refine ⟨⟨K, hK⟩, fun τ hτ => ?_⟩
  have hfix : fixedVectors τ.π.representation K.toSubgroup = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    rw [Submodule.mem_bot]
    exact hτ v hv
  exact BaseChange.twistedDistribution_eq_zero_on_biInvariant_of_fixedVectors_eq_bot
    M.D.dg K τ.π.representation τ.admissible hfix τ.A.toLinearMap ⟨f, hKf f (by simp)⟩

private theorem residual_level (H : Level M) (a : Dist M →ₗ[ℂ] ℂ)
    (ha : ∀ x ∈ blind.{u} M H, a x = 0) (f : Tests M) :
    ∃ K : Level M, ∀ x ∈ blind.{u} M K, (a - eval f) x = 0 := by
  obtain ⟨K, hK⟩ := eval_level.{u} f
  refine ⟨H.inf K, on_blind _ _ ?_⟩
  intro τ hτ
  have hmono (J : Level M) (h : (H.inf K).toSubgroup ≤ J.toSubgroup) : NoFixed M J τ :=
    fun v hv => hτ v (fun g => hv ⟨g.val, h g.property⟩)
  have hH := ha τ.trace (Submodule.subset_span ⟨τ, hmono H (H.inf_le_left K), rfl⟩)
  change a τ.trace - τ.trace f = 0
  rw [hH, hK τ (hmono K (H.inf_le_right K)), sub_zero]

private theorem eval_family {B : Type} [AddCommGroup B] [Module ℝ B] {Γ : AddSubgroup B}
    {V : Type u} [AddCommGroup V] [Module ℂ V]
    (P : InducedAction Γ (rationalPoints M.G) V) (hP : P.CompactPolynomial) (f : Tests M) :
    (fun s => inducingTrace (M := M) P s f) ∈ phaseSpan Γ := by
  obtain ⟨A, hA⟩ := PolynomialIntegration.polynomial P M.D.dg hP
    (tsupport (f : rationalPoints M.G → ℂ)) (SchwartzBruhat.hasCompactSupport f)
  obtain ⟨T, hT⟩ := hA f (subset_tsupport _)
  have he : (fun s => inducingTrace (M := M) P s f) =
      ∑ y ∈ A, FiniteRankEnd.trace (T y) • phase y := by
    funext s
    change FiniteRankEnd.trace (P.integrated M.D.dg s f) = _
    rw [hT, map_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro y _
    rw [map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [he]
  exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self y))

private theorem twist_tempered (τ : TemperedOmega.{u} M) (χ : rationalPoints M.G →* ℂˣ)
    (hχ : IsOpen (χ.ker : Set (rationalPoints M.G))) (hu : ∀ g, ‖(χ g : ℂ)‖ = 1) :
    TemperedConstituents M (τ.π.twist χ hχ) := by
  let : MeasurableSpace (rationalPoints M.G ⧸ Subgroup.center _) := borel _
  let : BorelSpace (rationalPoints M.G ⧸ Subgroup.center _) := ⟨rfl⟩
  intro B σ i p hi hp hσ
  have hv : IsOpen ((χ⁻¹).ker : Set (rationalPoints M.G)) := by
    have hk : (χ⁻¹).ker = χ.ker := by ext g; simp
    simpa only [hk] using hχ
  have hinv : ∀ g, ‖(χ⁻¹ g : ℂ)‖ = 1 := by intro g; simpa using hu g
  let j : (B.twist χ⁻¹ hv).representation.IntertwiningMap τ.π.representation :=
    { toLinearMap := i.toLinearMap
      isIntertwining' := fun g => by
        have he := (twistIntertwining χ⁻¹ i).isIntertwining' g
        change i.toLinearMap.comp (twist χ⁻¹ B.representation g) =
          (twist χ⁻¹ (twist χ τ.π.representation) g).comp i.toLinearMap at he
        rw [twist_inv_twist] at he
        exact he }
  apply (unitaryTwistModCenter _ _ Measure.haar σ.representation χ⁻¹ hv hinv).2.mp
  exact τ.tempered (B.twist χ⁻¹ hv) (σ.twist χ⁻¹ hv) j (twistIntertwining χ⁻¹ p)
    hi hp ((SmoothRep.isIrreducible_twist_iff _ _ _).mpr hσ)

/-- Unitary unramified twisting preserves the tempered trace generators. -/
theorem traceAt_mem_tempered {B : Type} [AddCommGroup B] [Module ℝ B] {Γ : AddSubgroup B}
    (e : Weighted.HeightImage M.α ≃+ Γ) (τ : TemperedOmega.{u} M) (hτ : τ.π.IsIrreducible)
    (s : RealTorus Γ) : τ.traceAt e s ∈ tempered.{u} M := by
  let D := heightCoordinates (Weighted.twistedHeight M.α) e 0
  let χ := heightCharacter D.linear s
  have hχ : IsOpen (χ.ker : Set (rationalPoints M.G)) :=
    D.loc {x | Units.mk0 (phase x s) (Complex.exp_ne_zero _) = 1}
  have hu (g) : ‖(χ g : ℂ)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hinv (g) : χ (rationalPoints.mapEquiv M.α g) = χ g := by
    have he := Weighted.twistedHeight_auto M.α g
    simp only [HeightChart.height, show (Weighted.twistedHeight M.α).origin = 0 from rfl,
      zero_add] at he
    apply Units.ext
    change phase (e ((Weighted.twistedHeight M.α).linear
      (Additive.ofMul (rationalPoints.map M.α.hom g)))) s = _
    rw [he]
    rfl
  let σ : TemperedOmega.{u} M :=
    { π := τ.π.twist χ hχ
      admissible := (SmoothRep.isAdmissible_twist_iff _ _ _).mpr τ.admissible
      length := SmoothRep.hasFiniteLength_of_isIrreducible
        ((SmoothRep.isIrreducible_twist_iff _ _ _).mpr hτ)
      A := τ.A
      intertwines := fun g v => by
        change (χ (rationalPoints.mapEquiv M.α g) : ℂ) •
            τ.π.representation (rationalPoints.mapEquiv M.α g) (τ.A v) =
          (M.D.ω g : ℂ) • τ.A ((χ g : ℂ) • τ.π.representation g v)
        rw [hinv, τ.intertwines, map_smul, smul_comm]
      unitary := by
        obtain ⟨b,hb⟩ := τ.unitary
        exact ⟨b.twist χ hu, hb⟩
      tempered := twist_tempered τ χ hχ hu }
  apply Submodule.subset_span
  refine ⟨σ, ?_⟩
  have ho : phase D.origin s = 1 := by
    have hz : D.origin = 0 := by
      change (0 : Γ) + e 0 = 0
      simp
    rw [hz]
    simp [phase]
  change σ.trace = imaginaryTrace D.linear D.loc D.origin M.D.dg τ.π.representation
    τ.admissible τ.A.toLinearMap s
  unfold imaginaryTrace
  rw [ho, one_smul]
  rfl

variable [CharZero F]

private theorem residual_good (hM : AdmissibleCharacter M) (a : Dist M →ₗ[ℂ] ℂ)
    (ha : Good.{u} M a) (f : Tests M) : Good.{u} M (a - eval f) := by
  intro N Q hN B _ _ Γ d hd τ hτ R P hR hP
  have hp : P.CompactPolynomial :=
    (((twistedInduction.{u,0,0} Q d τ hM hd).2 R hR).2 P hP).2.2.2.1
  exact Submodule.sub_mem _ (ha Q hN d hd τ hτ R P hR hP) (eval_family P hp f)

private theorem pull_lift (hr : InductionRestrictionStatement.{u})
    (hM : AdmissibleCharacter M) (hN : AdmissibleCharacter N) (hn : Lie.dimension N.G < Lie.dimension M.G)
    (ih : Realizes.{u} N) (Q : SourceLevi M N) (I : Dist N →ₗ[ℂ] Dist M) (hI : IsInduction.{u} Q I)
    (a : Dist M →ₗ[ℂ] ℂ) (ha : Good.{u} M a) (H : Level M)
    (hH : ∀ x ∈ blind.{u} M H, a x = 0) (hz : ∀ x ∈ below.{u} M (Lie.dimension N.G), a x = 0) :
    ∃ g : Tests N, Kills g (proper.{u} N) ∧ ∀ y ∈ tempered.{u} N, y g = a (I y) := by
  by_cases hzero : ∀ x, a x = 0
  · exact ⟨0, fun x _ => map_zero x, fun y _ => by rw [map_zero, hzero]⟩
  push Not at hzero
  obtain ⟨w, hw⟩ := hzero
  obtain ⟨hp, hb, hg⟩ := hr hM hN hn Q I hI
  obtain ⟨K, hK⟩ := hb H
  obtain ⟨_, hu⟩ := ih K
  obtain ⟨g, _, hmatch⟩ := hu (a.comp I) (fun x hx => hH _ (hK x hx)) (hg a ha)
  refine ⟨g, ?_, hmatch⟩
  let b := eval g - a.comp I
  let J := I + b.smulRight w
  have hJ : IsInduction.{u} Q J := by
    intro B _ _ Γ d hd τ hτ R P hR hP s
    have he : b (τ.traceAt d s) = 0 := sub_eq_zero.mpr (hmatch _ (traceAt_mem_tempered d τ hτ s))
    change I (τ.traceAt d s) + b (τ.traceAt d s) • w = _
    rw [he, zero_smul, add_zero, hI d hd τ hτ R P hR hP s]
  intro y hy
  have h1 := hz _ (hp y hy)
  have h2 := hz _ ((hr hM hN hn Q J hJ).1 y hy)
  change a (I y + (y g - a (I y)) • w) = 0 at h2
  rw [map_add, map_smul, h1, sub_zero, zero_add, smul_eq_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_right hw

private theorem next_layer (hj : GradedJacquetStatement.{u}) (hr : InductionRestrictionStatement.{u})
    (hM : AdmissibleCharacter M)
    (ih : ∀ N : SourceSpace F, Lie.dimension N.G < Lie.dimension M.G →
      AdmissibleCharacter N → Realizes.{u} N)
    (n : ℕ) (hn : n < Lie.dimension M.G) (a : Dist M →ₗ[ℂ] ℂ) (ha : Good.{u} M a)
    (H : Level M) (hH : ∀ x ∈ blind.{u} M H, a x = 0) (hz : ∀ x ∈ below.{u} M n, a x = 0) :
    ∃ g : Tests M, ∀ x ∈ below.{u} M (n + 1), x g = a x := by
  obtain ⟨k, N, Q, I, L, hN, hL⟩ := hj M hM n hn
  have htest (i : Fin k) : ∃ g : Tests (N i), Kills g (proper.{u} (N i)) ∧
      ∀ y ∈ tempered.{u} (N i), y g = a (I i y) := by
    obtain ⟨hc, hd, hi⟩ := hN i
    have hdim := hd.trans_lt hn
    apply pull_lift hr hM hc hdim (ih _ hdim hc) (Q i) _ hi a ha H hH
    exact hd.symm ▸ hz
  choose g hg hmatch using htest
  refine ⟨∑ i, L i (g i), fun x hx => ?_⟩
  obtain ⟨y, hy, hz', he⟩ := hL x hx
  have ha' := hz _ hz'
  rw [map_sub, sub_eq_zero, map_sum] at ha'
  rw [map_sum, ha']
  exact Finset.sum_congr rfl fun i _ => (he i _ (hg i)).trans (hmatch i _ (hy i))

private theorem realize_proper (hj : GradedJacquetStatement.{u}) (hr : InductionRestrictionStatement.{u})
    (hM : AdmissibleCharacter M)
    (ih : ∀ N : SourceSpace F, Lie.dimension N.G < Lie.dimension M.G →
      AdmissibleCharacter N → Realizes.{u} N)
    (a : Dist M →ₗ[ℂ] ℂ) (ha : Good.{u} M a) (H : Level M)
    (hH : ∀ x ∈ blind.{u} M H, a x = 0) (n : ℕ) (hn : n ≤ Lie.dimension M.G) :
    ∃ f : Tests M, ∀ x ∈ below.{u} M n, x f = a x := by
  induction n with
  | zero =>
    have he : below.{u} M 0 ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨N, _, h, _⟩
      exact (Nat.not_lt_zero _ h).elim
    refine ⟨0, fun x hx => ?_⟩
    have h : x = 0 := he hx
    rw [h, map_zero, map_zero]
  | succ n ih' =>
    obtain ⟨f, hf⟩ := ih' (Nat.le_of_succ_le hn)
    obtain ⟨K, hk⟩ := residual_level H a hH f
    have hz : ∀ x ∈ below.{u} M n, (a - eval f) x = 0 :=
      fun x hx => sub_eq_zero.mpr (hf x hx).symm
    obtain ⟨g, hg⟩ := next_layer hj hr hM ih n hn _ (residual_good hM a ha f) K hk hz
    refine ⟨g + f, fun x hx => ?_⟩
    rw [map_add, hg x hx]
    exact sub_add_cancel (a x) (x f)

private theorem step (hc : CornerStatement.{u}) (hj : GradedJacquetStatement.{u})
    (hr : InductionRestrictionStatement.{u}) (hid : IdentityInductionStatement.{u})
    (hs : CuspidalSeparationStatement.{u}) (he : EllipticFinitenessStatement.{u})
    (hM : AdmissibleCharacter M)
    (ih : ∀ N : SourceSpace F, Lie.dimension N.G < Lie.dimension M.G →
      AdmissibleCharacter N → Realizes.{u} N) : Realizes.{u} M := by
  intro H
  obtain ⟨K, U, hU⟩ := hc M hM H
  refine ⟨U, fun a hH ha => ?_⟩
  obtain ⟨f, hf⟩ := realize_proper hj hr hM ih a ha H hH _ le_rfl
  have hz : ∀ x ∈ proper.{u} M, (a - eval f) x = 0 :=
    fun x hx => sub_eq_zero.mpr (hf x hx).symm
  obtain ⟨g, _, hg⟩ := interpolate hid hs he hM K _ hz (residual_good hM a ha f)
  obtain ⟨t, ht, hmatch⟩ := hU (g + f)
  refine ⟨t, ht, on_tempered t a ?_⟩
  intro τ
  obtain ⟨x, hx, hb, ht'⟩ := hmatch τ
  have h := hH _ hb
  rw [map_sub, sub_eq_zero] at h
  rw [ht', map_add, hg x hx, h]
  exact sub_add_cancel (a x) (x f)

/-- Dimension induction and elliptic interpolation reduce uniform realization
to the six spectral assertions in `TraceImageDescent`. -/
theorem of_descent (hc : CornerStatement.{u}) (hj : GradedJacquetStatement.{u})
    (hr : InductionRestrictionStatement.{u}) (hid : IdentityInductionStatement.{u})
    (hs : CuspidalSeparationStatement.{u}) (he : EllipticFinitenessStatement.{u}) :
    UniformTraceImageStatement.{u} := by
  intro F _ _ _ _ _ M hM H
  have hrz (n : ℕ) : ∀ N : SourceSpace F, Lie.dimension N.G = n →
      AdmissibleCharacter N → Realizes.{u} N := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro N hn had
      exact step hc hj hr hid hs he had fun L hl => ih _ (hl.trans_eq hn) L rfl
  obtain ⟨U, hU⟩ := hrz _ M rfl hM H
  refine ⟨U, fun a ha hp => ?_⟩
  obtain ⟨f, hf, hmatch⟩ := hU a (on_blind H a ha) hp
  exact ⟨f, hf, fun τ => hmatch τ.trace (Submodule.subset_span (Set.mem_range_self τ))⟩

end Langlands.Stabilization.Local.WeightedPadic.TraceImage
