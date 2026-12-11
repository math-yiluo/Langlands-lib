import Langlands.Representation.RealReductive.IwasawaHeight
import Langlands.Representation.RealReductive.MinimalIwasawaCurve
import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive

/-!
# The `𝔞`-height along the flow `t ↦ exp(t H) g exp(-t H)`

Let `P` be a minimal parabolic pair, `μ` a real linear form on `𝔞` with trace dual
`H_μ ∈ 𝔞` (`B(H_μ, H) = μ(H)` for the trace form `B`), and `b_t = exp(t H_μ)`. For `g ∈ G` with
`b_t g b_t⁻¹ = κ_t s_t` (`κ_t ∈ K`, `s_t ∈ Z_G(A) N`), the function
`γ(t) = μ(H(b_t g b_t⁻¹))` has derivative
`B(H_μ, Ad(κ_t⁻¹) H_μ) - B(H_μ, H_μ) = -½ B(X_t - H_μ, X_t - H_μ)`, `X_t = Ad(κ_t⁻¹) H_μ`,
which is `≤ 0` because the trace form is positive on `†`-symmetric elements.
-/

set_option autoImplicit false

noncomputable section

open Topology Filter

namespace Langlands.RealReductive

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup

variable (R : RealReductiveGroup 𝔸 G)

/-- The regular trace is invariant under the positive involution `†`. -/
theorem regularTrace_dagger (a : 𝔸) : regularTrace 𝔸 (R.dagger a) = regularTrace 𝔸 a := by
  let B := involutionTraceForm R.dagger
  have hB : B.Nondegenerate := by
    constructor
    · intro x hx
      by_contra hn
      exact (involutionTraceForm_self_pos R.dagger_isPositive hn).ne' (hx x)
    · intro x hx
      by_contra hn
      exact (involutionTraceForm_self_pos R.dagger_isPositive hn).ne' (hx x)
  let e := B.toDual hB
  have he : e.conj (LinearMap.mulLeft ℝ (R.dagger a)) =
      Module.Dual.transpose (R := ℝ) (LinearMap.mulLeft ℝ a) := by
    ext φ y
    change B (R.dagger a * e.symm φ) y = φ (a * y)
    rw [involutionTraceForm_mul_left, R.dagger.apply_apply]
    exact LinearMap.congr_fun (e.apply_symm_apply φ) (a * y)
  simp only [regularTrace_apply]
  rw [← LinearMap.trace_conj' (LinearMap.mulLeft ℝ (R.dagger a)) e, he,
    LinearMap.trace_transpose']

/-- The trace form pairs `†`-symmetric with `†`-antisymmetric elements to zero. -/
theorem traceForm_eq_zero_of_dagger {H Z : 𝔸} (hH : R.dagger H = H) (hZ : R.dagger Z = -Z) :
    traceForm H Z = 0 := by
  have ht := R.regularTrace_dagger (H * Z)
  rw [R.dagger.apply_mul, hZ, hH, neg_mul, map_neg] at ht
  change -traceForm Z H = traceForm H Z at ht
  rw [traceForm_comm Z H] at ht
  linarith

/-- The trace form is invariant under `Ad(g)`. -/
theorem traceForm_adjoint_adjoint (g : G) (X Y : R.lieAlgebra) :
    traceForm (R.adjoint g X : 𝔸) (R.adjoint g Y : 𝔸) = traceForm (X : 𝔸) (Y : 𝔸) := by
  simp only [R.coe_adjoint_apply]
  set u := R.toUnits g
  have e : (u : 𝔸) * X * (↑u⁻¹ : 𝔸) * ((u : 𝔸) * Y * (↑u⁻¹ : 𝔸)) =
      (u : 𝔸) * ((X : 𝔸) * Y * (↑u⁻¹ : 𝔸)) := by
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  change regularTrace 𝔸 _ = regularTrace 𝔸 _
  rw [e]
  change traceForm (u : 𝔸) ((X : 𝔸) * Y * (↑u⁻¹ : 𝔸)) = traceForm (X : 𝔸) (Y : 𝔸)
  rw [traceForm_comm]
  change regularTrace 𝔸 ((X : 𝔸) * Y * (↑u⁻¹ : 𝔸) * u) = regularTrace 𝔸 ((X : 𝔸) * Y)
  rw [mul_assoc, Units.inv_mul, mul_one]

/-- `Ad(k)` preserves `𝔭` for `k ∈ K`. -/
theorem adjoint_mem_pSpace' (k : R.maximalCompact) {X : R.lieAlgebra}
    (hX : X ∈ R.pSpace) : R.adjoint (k : G) X ∈ R.pSpace := by
  let := moduleNormedRing 𝔸
  rw [R.mem_pSpace] at hX ⊢
  let u := R.toUnits (k : G)
  have hk : R.dagger (u : 𝔸) * (u : 𝔸) = 1 :=
    (R.mem_maximalCompact_iff_dagger_mul_self (k : G)).mp k.property
  have hu : R.dagger (u : 𝔸) = (↑u⁻¹ : 𝔸) := by
    calc
      R.dagger (u : 𝔸) = R.dagger (u : 𝔸) * ((u : 𝔸) * (↑u⁻¹ : 𝔸)) := by
        rw [u.mul_inv, mul_one]
      _ = (↑u⁻¹ : 𝔸) := by rw [← mul_assoc, hk, one_mul]
  have hu' : R.dagger (↑u⁻¹ : 𝔸) = (u : 𝔸) := by rw [← hu, R.dagger.apply_apply]
  simp only [R.coe_adjoint_apply]
  change R.dagger ((u : 𝔸) * (X : 𝔸) * (↑u⁻¹ : 𝔸)) = _
  rw [R.dagger.apply_mul, R.dagger.apply_mul, hu, hu', hX, mul_assoc]

/-- The trace form is nonnegative on `†`-symmetric elements. -/
theorem traceForm_self_nonneg_of_dagger {Y : 𝔸} (hY : R.dagger Y = Y) : 0 ≤ traceForm Y Y := by
  by_cases h0 : Y = 0
  · rw [h0]
    simp [traceForm]
  · have h := R.dagger_isPositive Y h0
    rw [hY] at h
    exact h.le

/-- The trace form is positive on nonzero `†`-symmetric elements. -/
theorem traceForm_self_pos_of_dagger {Y : 𝔸} (hY : R.dagger Y = Y) (h0 : Y ≠ 0) :
    0 < traceForm Y Y := by
  have h := R.dagger_isPositive Y h0
  rwa [hY] at h

end RealReductiveGroup

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- The trace form pairs a root space of a nonzero root with `𝔞` to zero. -/
theorem traceForm_eq_zero_of_mem_rootSpace' {α : Module.Dual ℝ P.splitPart}
    (hα : α ≠ 0) {X : 𝔸} (hX : X ∈ P.rootSpace α) (H : P.splitPart) :
    traceForm X H = 0 := by
  obtain ⟨T, hT⟩ : ∃ T : P.splitPart, α T ≠ 0 := by
    by_contra! h
    exact hα (LinearMap.ext h)
  have htrace : α T * traceForm X H = 0 := calc
    _ = traceForm (α T • X) H := (traceForm_smul_left _ _ _).symm
    _ = traceForm ((H : 𝔸) * T - T * H) X := by
      rw [← (P.mem_rootSpace.mp hX).2 T, traceForm_comm,
        ← traceForm_commutator_left]
    _ = 0 := by
      rw [P.commute H H.property T T.property, sub_self]
      simp [traceForm]
  exact (mul_eq_zero.mp htrace).resolve_left hT

/-- The trace form pairs `𝔞` with the nilradical `𝔫` to zero. -/
theorem traceForm_splitPart_nilradical {H : 𝔸} (hH : H ∈ P.splitPart) {N : 𝔸}
    (hN : N ∈ P.nilradical) : traceForm H N = 0 := by
  let f : 𝔸 →ₗ[ℝ] ℝ := (regularTrace 𝔸).comp (LinearMap.mulLeft ℝ H)
  have hle : P.nilradical ≤ LinearMap.ker f := by
    refine iSup₂_le fun α hα X hX => ?_
    rw [LinearMap.mem_ker]
    change traceForm H X = 0
    rw [traceForm_comm]
    exact P.traceForm_eq_zero_of_mem_rootSpace' hα.1.1 hX ⟨H, hH⟩
  exact hle hN

/-- `𝔞` as a subset of the Lie algebra of `G`. -/
def splitLie (H : P.splitPart) : R.lieAlgebra :=
  ⟨H, P.splitPart_le H.2⟩

theorem splitLie_smul (c : ℝ) (H : P.splitPart) : P.splitLie (c • H) = c • P.splitLie H :=
  rfl

theorem coe_splitPartExp_eq_exp (H : P.splitPart) :
    (P.splitPartExp H : G) = R.exp (P.splitLie H) :=
  rfl

/-- **The derivative of the `𝔞`-height along a one-parameter subgroup.** For a minimal pair,
`μ` with trace dual `H_μ` and `X ∈ 𝔤`, `d/dh μ(H(exp(h X)))` at `h = 0` is `B(H_μ, X)`. -/
theorem hasDerivAt_iwasawaHeight_exp (hP : P.IsMinimal) {μ : Module.Dual ℝ P.splitPart}
    {Hμ : P.splitPart} (hμ : P.IsTraceDual μ Hμ) (X : R.lieAlgebra) :
    HasDerivAt (fun h : ℝ => μ (P.iwasawaHeight (R.exp (h • X))))
      (traceForm (Hμ : 𝔸) (X : 𝔸)) 0 := by
  obtain ⟨Z, A, N, hZ, hN, hX, κ, Ht, η, -, -, hHd, hη, hev⟩ := P.exists_iwasawaCurve hP X
  have hval : traceForm (Hμ : 𝔸) (X : 𝔸) = μ A := by
    rw [hX, traceForm_add_right, traceForm_add_right,
      R.traceForm_eq_zero_of_dagger (P.dagger_eq _ Hμ.2) (R.mem_realKAlgebra.mp hZ),
      P.traceForm_splitPart_nilradical Hμ.2 hN, hμ A]
    ring
  have hd : HasDerivAt (fun h => μ (Ht h)) (μ A) 0 := by
    have h1 := hHd (Complex.ofRealCLM.toLinearMap ∘ₗ μ)
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    simp only [Function.comp_def, Complex.reCLM_apply, LinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_coe, Complex.ofRealCLM_apply, Complex.ofReal_re] at h2
    exact h2
  rw [hval]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hev] with h hh
  have hs : R.exp ⟨(Ht h : 𝔸), P.splitPart_le (Ht h).2⟩ * η h ∈ P.inducingSubgroup :=
    P.inducingSubgroup.mul_mem (P.leviSubgroup_le_inducingSubgroup (P.splitPartExp (Ht h)).2)
      (P.nilradicalSubgroup_le_inducingSubgroup (hη h))
  show μ (P.iwasawaHeight (R.exp (h • X))) = μ (Ht h)
  rw [hh, mul_assoc, P.iwasawaHeight_eq (k := κ h) (s := ⟨_, hs⟩) rfl,
    P.splitCoord_inducingLevi_splitPartExp_mul (hη h) _ rfl]

/-- The flow `b_t g b_t⁻¹` with `b_t = exp(t H)`. -/
def splitFlow (H : P.splitPart) (g : G) (t : ℝ) : G :=
  P.splitPartExp (t • H) * g * (P.splitPartExp (t • H) : G)⁻¹

theorem splitFlow_add (H : P.splitPart) (g : G) (h t : ℝ) :
    P.splitFlow H g (h + t) = P.splitFlow H (P.splitFlow H g t) h := by
  simp only [splitFlow, add_smul, P.splitPartExp_add, Subgroup.coe_mul, mul_inv_rev, mul_assoc]

theorem splitFlow_zero (H : P.splitPart) (g : G) : P.splitFlow H g 0 = g := by
  simp [splitFlow, P.splitPartExp_zero]

/-- The vector `X_t = Ad(κ⁻¹) H` for the chosen `K`-component `κ` of `g`. -/
def flowVector (H : P.splitPart) (g : G) : R.lieAlgebra :=
  R.adjoint ((P.compactPart g : G)⁻¹) (P.splitLie H)

/-- **The height increment along the flow**:
`μ(H(b_h g b_h⁻¹)) = μ(H(exp(h X))) + μ(H(g)) - h μ(H_μ)` with `X = Ad(κ⁻¹) H_μ`. -/
theorem iwasawaHeight_splitFlow (μ : Module.Dual ℝ P.splitPart) (H : P.splitPart) (g : G)
    (h : ℝ) :
    μ (P.iwasawaHeight (P.splitFlow H g h)) =
      μ (P.iwasawaHeight (R.exp (h • P.flowVector H g))) + μ (P.iwasawaHeight g) - h * μ H := by
  set κ := P.compactPart g
  set s := P.inducingPart g
  have hg : (κ : G) * s = g := P.compactPart_mul_inducingPart g
  have hexp : R.exp (h • P.flowVector H g) =
      (κ : G)⁻¹ * P.splitPartExp (h • H) * (κ : G) := by
    rw [flowVector, ← map_smul, R.exp_adjoint_eq, inv_inv, ← P.splitLie_smul,
      ← P.coe_splitPartExp_eq_exp]
  have e : (P.splitPartExp (h • H) : G) * g =
      κ * ((R.exp (h • P.flowVector H g)) * s) := by
    rw [hexp, ← hg]
    group
  have h1 : P.iwasawaHeight (P.splitFlow H g h) =
      P.iwasawaHeight (R.exp (h • P.flowVector H g)) + P.iwasawaHeight g - h • H := by
    rw [splitFlow, P.iwasawaHeight_conj_splitPartExp, e, P.iwasawaHeight_compact_mul,
      P.iwasawaHeight_mul_inducing, ← P.iwasawaHeight_eq hg]
  rw [h1, map_sub, map_add, map_smul, smul_eq_mul]

/-- **The derivative of the height along the flow**: for a minimal pair and `μ` with trace dual
`H_μ`, `t ↦ μ(H(b_t g b_t⁻¹))` has derivative `B(H_μ, X_t) - B(H_μ, H_μ)` at `t`, where
`X_t = Ad(κ_t⁻¹) H_μ` for the `K`-component `κ_t` of `b_t g b_t⁻¹`. -/
theorem hasDerivAt_iwasawaHeight_splitFlow (hP : P.IsMinimal) {μ : Module.Dual ℝ P.splitPart}
    {Hμ : P.splitPart} (hμ : P.IsTraceDual μ Hμ) (g : G) (t : ℝ) :
    HasDerivAt (fun t => μ (P.iwasawaHeight (P.splitFlow Hμ g t)))
      (traceForm (Hμ : 𝔸) (P.flowVector Hμ (P.splitFlow Hμ g t) : 𝔸) -
        traceForm (Hμ : 𝔸) (Hμ : 𝔸)) t := by
  set g' := P.splitFlow Hμ g t
  have hd := ((P.hasDerivAt_iwasawaHeight_exp hP hμ (P.flowVector Hμ g')).add_const
    (μ (P.iwasawaHeight g'))).sub ((hasDerivAt_id (0 : ℝ)).mul_const (μ Hμ))
  simp only [id, one_mul] at hd
  have hd' : HasDerivAt (fun x => μ (P.iwasawaHeight (R.exp (x • P.flowVector Hμ g'))) +
      μ (P.iwasawaHeight g') - x * μ Hμ)
      (traceForm (Hμ : 𝔸) (P.flowVector Hμ g' : 𝔸) - μ Hμ) (t - t) := by
    rw [sub_self]
    exact hd
  have hshift := hd'.comp_sub_const t t
  have hfun : (fun y => μ (P.iwasawaHeight (P.splitFlow Hμ g y))) =
      fun y => μ (P.iwasawaHeight (R.exp ((y - t) • P.flowVector Hμ g'))) +
        μ (P.iwasawaHeight g') - (y - t) * μ Hμ := by
    funext y
    rw [← P.iwasawaHeight_splitFlow, ← P.splitFlow_add, sub_add_cancel]
  rw [hfun, hμ Hμ]
  exact hshift

/-- The derivative along the flow is `-½ B(X_t - H_μ, X_t - H_μ)`. -/
theorem traceForm_flowVector_sub (H : P.splitPart) (g : G) :
    traceForm (H : 𝔸) (P.flowVector H g : 𝔸) - traceForm (H : 𝔸) (H : 𝔸) =
      -(1 / 2 : ℝ) * traceForm ((P.flowVector H g : 𝔸) - H) ((P.flowVector H g : 𝔸) - H) := by
  have hinv : traceForm (P.flowVector H g : 𝔸) (P.flowVector H g : 𝔸) =
      traceForm (H : 𝔸) (H : 𝔸) :=
    R.traceForm_adjoint_adjoint _ (P.splitLie H) (P.splitLie H)
  rw [traceForm_sub_left, traceForm_sub_right, traceForm_sub_right, hinv,
    traceForm_comm (H : 𝔸) (P.flowVector H g : 𝔸)]
  ring

/-- `X_t - H_μ` is `†`-symmetric. -/
theorem dagger_flowVector_sub (H : P.splitPart) (g : G) :
    R.dagger ((P.flowVector H g : 𝔸) - H) = (P.flowVector H g : 𝔸) - H := by
  have h1 : P.flowVector H g ∈ R.pSpace :=
    R.adjoint_mem_pSpace' (P.compactPart g)⁻¹ (R.mem_pSpace.mpr (P.dagger_eq _ H.2))
  change R.dagger.linear _ = _
  rw [map_sub]
  exact congrArg₂ (· - ·) (R.mem_pSpace.mp h1) (P.dagger_eq _ H.2)

/-- **Monotonicity**: the height derivative along the flow is `≤ 0`. -/
theorem traceForm_flowVector_sub_nonpos (H : P.splitPart) (g : G) :
    traceForm (H : 𝔸) (P.flowVector H g : 𝔸) - traceForm (H : 𝔸) (H : 𝔸) ≤ 0 := by
  rw [P.traceForm_flowVector_sub]
  have := R.traceForm_self_nonneg_of_dagger (P.dagger_flowVector_sub H g)
  nlinarith

/-- **The height decreases along the flow**: `t ↦ μ(H(b_t g b_t⁻¹))` is antitone. -/
theorem antitone_iwasawaHeight_splitFlow (hP : P.IsMinimal) {μ : Module.Dual ℝ P.splitPart}
    {Hμ : P.splitPart} (hμ : P.IsTraceDual μ Hμ) (g : G) :
    Antitone (fun t => μ (P.iwasawaHeight (P.splitFlow Hμ g t))) :=
  antitone_of_hasDerivAt_nonpos (fun t => P.hasDerivAt_iwasawaHeight_splitFlow hP hμ g t)
    (fun _ => P.traceForm_flowVector_sub_nonpos Hμ _)

/-- For `k ∈ K` the height `μ(H(b_t k b_t⁻¹))` is `≤ 0` for `t ≥ 0`. -/
theorem iwasawaHeight_splitFlow_compact_nonpos (hP : P.IsMinimal)
    {μ : Module.Dual ℝ P.splitPart} {Hμ : P.splitPart} (hμ : P.IsTraceDual μ Hμ)
    (k : R.maximalCompact) {t : ℝ} (ht : 0 ≤ t) :
    μ (P.iwasawaHeight (P.splitFlow Hμ k t)) ≤ 0 := by
  have h := P.antitone_iwasawaHeight_splitFlow hP hμ k ht
  simp only [P.splitFlow_zero, P.iwasawaHeight_compact, map_zero] at h
  exact h

/-- **Uniform decrease**: if `½ B(X_s - H_μ, X_s - H_μ) ≥ c` along the whole flow, then
`μ(H(b_t g b_t⁻¹)) ≤ μ(H(g)) - c t` for `t ≥ 0`. -/
theorem iwasawaHeight_splitFlow_le (hP : P.IsMinimal) {μ : Module.Dual ℝ P.splitPart}
    {Hμ : P.splitPart} (hμ : P.IsTraceDual μ Hμ) (g : G) {c : ℝ}
    (hc : ∀ s : ℝ, c ≤ (1 / 2 : ℝ) *
      traceForm ((P.flowVector Hμ (P.splitFlow Hμ g s) : 𝔸) - Hμ)
        ((P.flowVector Hμ (P.splitFlow Hμ g s) : 𝔸) - Hμ))
    {t : ℝ} (ht : 0 ≤ t) :
    μ (P.iwasawaHeight (P.splitFlow Hμ g t)) ≤ μ (P.iwasawaHeight g) - c * t := by
  have hd : ∀ s : ℝ, HasDerivAt (fun t => μ (P.iwasawaHeight (P.splitFlow Hμ g t)) + c * t)
      (traceForm (Hμ : 𝔸) (P.flowVector Hμ (P.splitFlow Hμ g s) : 𝔸) -
        traceForm (Hμ : 𝔸) (Hμ : 𝔸) + c) s := fun s => by
    have h := (P.hasDerivAt_iwasawaHeight_splitFlow hP hμ g s).add
      ((hasDerivAt_id' s).const_mul c)
    rw [mul_one] at h
    exact h
  have hanti : Antitone (fun t => μ (P.iwasawaHeight (P.splitFlow Hμ g t)) + c * t) := by
    refine antitone_of_hasDerivAt_nonpos hd (fun s => ?_)
    rw [Pi.zero_apply, P.traceForm_flowVector_sub]
    have := hc s
    linarith
  have h := hanti ht
  simp only [P.splitFlow_zero, mul_zero, add_zero] at h
  linarith

end ParabolicPair

end Langlands.RealReductive
