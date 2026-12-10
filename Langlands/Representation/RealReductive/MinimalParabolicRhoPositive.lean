import Langlands.Representation.RealReductive.SplitTracePositivity
import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationStatement
import Langlands.Representation.RealReductive.HarishChandraParameter
import Langlands.Representation.RealReductive.Levi
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.LinearAlgebra.Eigenspace.Pi

/-!
# Positivity of `ρ` on the coroots of a minimal parabolic pair

For a parabolic pair `P` of a linear real reductive group whose split part `𝔞` is maximal
(`ParabolicPair.IsMinimal`), every restricted root `α` has a trace dual `H_α ∈ 𝔞`
(`ParabolicPair.exists_isTraceDual`, unique by `ParabolicPair.IsTraceDual.unique`), and
`ρ(H_α) > 0` for every positive root `α` (`ParabolicPair.rho_pos_of_isTraceDual`). For a simple
root the proof takes the trace of `ad [X, X†]`, `X ∈ 𝔤_α`, on the sum of the positive root spaces
not proportional to `α`, which is zero since this sum is stable under `ad X` and `ad X†`
(`ParabolicPair.rho_pos_of_isSimpleRoot`); a positive root that is not simple is a sum of two
positive roots, and induction concludes.
-/

noncomputable section

open Module

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

section AdOp

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸]

/-! ### The commutator operators -/

/-- The commutator operator `ad X = L_X - R_X` of `X ∈ 𝔸`. -/
def adOp (X : 𝔸) : Module.End ℝ 𝔸 :=
  LinearMap.mulLeft ℝ X - LinearMap.mulRight ℝ X

theorem adOp_apply (X Y : 𝔸) : adOp X Y = X * Y - Y * X := rfl

theorem adOp_commutator (X Y : 𝔸) :
    adOp (X * Y - Y * X) = adOp X * adOp Y - adOp Y * adOp X := by
  ext Z
  simp only [adOp_apply, LinearMap.sub_apply, Module.End.mul_apply]
  noncomm_ring

theorem adOp_smul (c : ℝ) (X : 𝔸) : adOp (c • X) = c • adOp X := by
  ext Z
  simp only [adOp_apply, LinearMap.smul_apply, smul_sub, smul_mul_assoc, mul_smul_comm]

/-! ### The trace form -/

theorem traceForm_mul_left (X Y Z : 𝔸) : traceForm (X * Y) Z = traceForm X (Y * Z) := by
  simp only [traceForm, mul_assoc]

variable [FiniteDimensional ℝ 𝔸]

theorem traceForm_add_right (X Y H : 𝔸) :
    traceForm H (X + Y) = traceForm H X + traceForm H Y := by
  rw [traceForm_comm, traceForm_add_left, traceForm_comm X, traceForm_comm Y]

theorem traceForm_sub_right (X Y H : 𝔸) :
    traceForm H (X - Y) = traceForm H X - traceForm H Y := by
  rw [traceForm_comm, traceForm_sub_left, traceForm_comm X, traceForm_comm Y]

theorem traceForm_smul_right (c : ℝ) (X H : 𝔸) : traceForm H (c • X) = c * traceForm H X := by
  rw [traceForm_comm, traceForm_smul_left, traceForm_comm X]

/-- Invariance of the trace form: `B([X, Y], Z) = B(X, [Y, Z])`. -/
theorem traceForm_commutator_left (X Y Z : 𝔸) :
    traceForm (X * Y - Y * X) Z = traceForm X (Y * Z - Z * Y) := by
  rw [traceForm_sub_left, traceForm_sub_right, traceForm_mul_left, traceForm_mul_left,
    traceForm_comm Y (X * Z), traceForm_mul_left]

end AdOp

namespace ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-! ### The root spaces -/

theorem commute_adOp_split (H H' : P.splitPart) :
    Commute (adOp (H : 𝔸)) (adOp (H' : 𝔸)) := by
  have h : (H : 𝔸) * H' = H' * H := P.commute _ H.2 _ H'.2
  have h2 := adOp_commutator (H : 𝔸) (H' : 𝔸)
  rw [h, sub_self] at h2
  have h3 : adOp (0 : 𝔸) = 0 := by ext; simp [adOp_apply]
  rw [h3, eq_comm, sub_eq_zero] at h2
  exact h2

theorem mem_rootSpace {α : Module.Dual ℝ P.splitPart} {X : 𝔸} :
    X ∈ P.rootSpace α ↔
      X ∈ R.lieAlgebra ∧ ∀ H : P.splitPart, (H : 𝔸) * X - X * H = α H • X := by
  simp only [rootSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero, LieSubalgebra.mem_toSubmodule]

/-- The root spaces of distinct linear forms are independent. -/
theorem iSupIndep_rootSpace :
    iSupIndep fun α : Module.Dual ℝ P.splitPart => P.rootSpace α := by
  have h := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo
    (fun H : P.splitPart => adOp (H : 𝔸))
    (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (P.commute_adOp_split j i) φ)
  refine (h.comp (DFunLike.coe_injective (F := Module.Dual ℝ P.splitPart))).mono fun α => ?_
  intro X hX
  rw [P.mem_rootSpace] at hX
  simp only [Function.comp_apply, Submodule.mem_iInf]
  intro H
  apply Module.End.eigenspace_le_maxGenEigenspace
  rw [Module.End.mem_eigenspace_iff]
  exact hX.2 H

/-- Only finitely many linear forms have a nonzero root space. -/
theorem finite_rootSpace_ne_bot : {α : Module.Dual ℝ P.splitPart | P.rootSpace α ≠ ⊥}.Finite :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep P.iSupIndep_rootSpace

theorem positiveRoots_finite : P.positiveRoots.Finite :=
  P.finite_rootSpace_ne_bot.subset fun _ hα => hα.1.2

/-- `†` carries `𝔤_α` into `𝔤_{-α}`. -/
theorem dagger_mem_rootSpace {α : Module.Dual ℝ P.splitPart} {X : 𝔸}
    (hX : X ∈ P.rootSpace α) : R.dagger X ∈ P.rootSpace (-α) := by
  rw [P.mem_rootSpace] at hX ⊢
  refine ⟨R.dagger_mem_lieAlgebra hX.1, fun H => ?_⟩
  have hH : R.dagger (H : 𝔸) = H := P.dagger_eq _ H.2
  have h := congrArg R.dagger.linear (hX.2 H)
  rw [map_sub, map_smul] at h
  change R.dagger ((H : 𝔸) * X) - R.dagger (X * H) = α H • R.dagger X at h
  rw [Langlands.Shimura.AlgebraInvolution.apply_mul,
    Langlands.Shimura.AlgebraInvolution.apply_mul, hH] at h
  rw [LinearMap.neg_apply, neg_smul, ← h]
  abel

/-- `[𝔤_α, 𝔤_β] ⊆ 𝔤_{α + β}`. -/
theorem lie_mem_rootSpace {α β : Module.Dual ℝ P.splitPart} {X Y : 𝔸}
    (hX : X ∈ P.rootSpace α) (hY : Y ∈ P.rootSpace β) :
    X * Y - Y * X ∈ P.rootSpace (α + β) := by
  rw [P.mem_rootSpace] at hX hY ⊢
  refine ⟨?_, fun H => ?_⟩
  · have h := R.lieAlgebra.lie_mem hX.1 hY.1
    rwa [Ring.lie_def] at h
  · have e : (H : 𝔸) * (X * Y - Y * X) - (X * Y - Y * X) * H =
        ((H : 𝔸) * X - X * H) * Y + X * ((H : 𝔸) * Y - Y * H) - ((H : 𝔸) * Y - Y * H) * X -
          Y * ((H : 𝔸) * X - X * H) := by noncomm_ring
    rw [e, hX.2 H, hY.2 H]
    simp only [LinearMap.add_apply, smul_mul_assoc, mul_smul_comm, add_smul, smul_sub]
    abel

theorem rootSpace_neg_ne_bot {α : Module.Dual ℝ P.splitPart} (h : P.rootSpace α ≠ ⊥) :
    P.rootSpace (-α) ≠ ⊥ := by
  obtain ⟨X, hX, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine fun h' => hX0 ?_
  have h1 : R.dagger X = 0 := by
    have := P.dagger_mem_rootSpace hX
    rw [h'] at this
    exact (Submodule.mem_bot ℝ).1 this
  have := congrArg R.dagger h1
  rwa [Langlands.Shimura.AlgebraInvolution.apply_apply,
    Langlands.Shimura.AlgebraInvolution.apply_zero] at this

theorem isRoot_neg {α : Module.Dual ℝ P.splitPart} (h : P.IsRoot α) : P.IsRoot (-α) :=
  ⟨neg_ne_zero.2 h.1, P.rootSpace_neg_ne_bot h.2⟩

/-- A root does not vanish at the regular element. -/
theorem isRoot_apply_regularElement_ne_zero {α : Module.Dual ℝ P.splitPart} (h : P.IsRoot α) :
    α P.regularElement ≠ 0 := by
  intro h0
  obtain ⟨X, hX, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.2
  rw [P.mem_rootSpace] at hX
  have hc : P.regular * X = X * P.regular := by
    have := hX.2 P.regularElement
    rw [h0, zero_smul, sub_eq_zero] at this
    exact this
  apply h.1
  refine LinearMap.ext fun H => ?_
  have h2 := hX.2 H
  rw [P.regular_spec X hX.1 hc H H.2, sub_self] at h2
  rw [LinearMap.zero_apply]
  exact (smul_eq_zero.1 h2.symm).resolve_right hX0

/-! ### Trace duals of roots -/

theorem traceForm_dagger_self_pos {X : 𝔸} (hX : X ≠ 0) : 0 < traceForm (R.dagger X) X :=
  R.dagger_isPositive X hX

/-- For `X ∈ 𝔤_α`, the commutator `X X† - X† X` lies in `𝔞` when `𝔞` is maximal. -/
theorem commutator_dagger_mem_splitPart (hP : P.IsMinimal) {α : Module.Dual ℝ P.splitPart}
    {X : 𝔸} (hX : X ∈ P.rootSpace α) : X * R.dagger X - R.dagger X * X ∈ P.splitPart := by
  have hZ : X * R.dagger X - R.dagger X * X ∈ P.rootSpace (α + -α) :=
    P.lie_mem_rootSpace hX (P.dagger_mem_rootSpace hX)
  rw [add_neg_cancel, P.mem_rootSpace] at hZ
  refine hP _ hZ.1 ?_ fun H hH => ?_
  · have e : R.dagger (X * R.dagger X - R.dagger X * X) =
        R.dagger (X * R.dagger X) - R.dagger (R.dagger X * X) :=
      R.dagger.linear.map_sub _ _
    rw [e]
    simp only [Langlands.Shimura.AlgebraInvolution.apply_mul,
      Langlands.Shimura.AlgebraInvolution.apply_apply]
  · have := hZ.2 ⟨H, hH⟩
    rw [LinearMap.zero_apply, zero_smul, sub_eq_zero] at this
    exact this

theorem traceForm_commutator_dagger {α : Module.Dual ℝ P.splitPart} {X : 𝔸}
    (hX : X ∈ P.rootSpace α) (H : P.splitPart) :
    traceForm (X * R.dagger X - R.dagger X * X) H = α H * traceForm X (R.dagger X) := by
  rw [traceForm_commutator_left]
  have h := (P.mem_rootSpace.1 (P.dagger_mem_rootSpace hX)).2 H
  have h' : R.dagger X * H - H * R.dagger X = α H • R.dagger X := by
    rw [← neg_sub, h, LinearMap.neg_apply, neg_smul, neg_neg]
  rw [h', traceForm_smul_right]

/-- Every root has a trace dual in `𝔞`, when `𝔞` is maximal. -/
theorem exists_isTraceDual (hP : P.IsMinimal) {α : Module.Dual ℝ P.splitPart}
    (hα : P.IsRoot α) : ∃ H, P.IsTraceDual α H := by
  obtain ⟨X, hX, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
  have hc : 0 < traceForm X (R.dagger X) := by
    rw [traceForm_comm]; exact traceForm_dagger_self_pos hX0
  refine ⟨(traceForm X (R.dagger X))⁻¹ • ⟨_, P.commutator_dagger_mem_splitPart hP hX⟩,
    fun H' => ?_⟩
  rw [Submodule.coe_smul, traceForm_smul_left, Submodule.coe_mk,
    P.traceForm_commutator_dagger hX, mul_comm, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]

variable {P} in
theorem IsTraceDual.unique {α : Module.Dual ℝ P.splitPart} {H H' : P.splitPart}
    (h : P.IsTraceDual α H) (h' : P.IsTraceDual α H') : H = H' := by
  by_contra hne
  have hD : ((H - H' : P.splitPart) : 𝔸) ≠ 0 := by
    rw [Submodule.coe_sub, sub_ne_zero]
    exact fun e => hne (Subtype.ext e)
  have h0 := P.traceForm_self_pos_of_mem (H - H').2 hD
  have e1 := h (H - H')
  have e2 := h' (H - H')
  simp only [Submodule.coe_sub, traceForm_sub_left] at h0 e1 e2
  linarith

variable {P} in
theorem IsTraceDual.add {α β : Module.Dual ℝ P.splitPart} {H H' : P.splitPart}
    (h : P.IsTraceDual α H) (h' : P.IsTraceDual β H') : P.IsTraceDual (α + β) (H + H') :=
  fun H'' => by rw [Submodule.coe_add, traceForm_add_left, h, h', LinearMap.add_apply]

/-! ### `ρ` and traces of commutators -/

theorem rho_apply (H : P.splitPart) :
    P.rho H = (1 / 2 : ℝ) * ∑ β ∈ P.positiveRoots_finite.toFinset,
      (finrank ℝ (P.rootSpace β) : ℝ) * β H := by
  rw [rho, finsum_mem_eq_finite_toFinset_sum _ P.positiveRoots_finite]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]

theorem adOp_mem_rootSpace_self {β : Module.Dual ℝ P.splitPart} (Z : P.splitPart) :
    ∀ Y ∈ P.rootSpace β, adOp (Z : 𝔸) Y ∈ P.rootSpace β := fun Y hY => by
  rw [adOp_apply, (P.mem_rootSpace.1 hY).2 Z]
  exact Submodule.smul_mem _ _ hY

theorem trace_adOp_restrict_rootSpace (β : Module.Dual ℝ P.splitPart) (Z : P.splitPart) :
    LinearMap.trace ℝ (P.rootSpace β) ((adOp (Z : 𝔸)).restrict (P.adOp_mem_rootSpace_self Z)) =
      (finrank ℝ (P.rootSpace β) : ℝ) * β Z := by
  have : (adOp (Z : 𝔸)).restrict (P.adOp_mem_rootSpace_self (β := β) Z) =
      β Z • LinearMap.id := by
    refine LinearMap.ext fun Y => Subtype.ext ?_
    simp only [LinearMap.coe_restrict_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
      Submodule.coe_smul, adOp_apply]
    exact (P.mem_rootSpace.1 Y.2).2 Z
  rw [this, map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm]

/-- If `X ∈ 𝔤_γ` and `s` is closed under adding `γ` (as far as root spaces are nonzero), then
`ad X` preserves `⨆_{β ∈ s} 𝔤_β`. -/
theorem adOp_mapsTo_biSup_rootSpace {γ : Module.Dual ℝ P.splitPart} {X : 𝔸}
    (hX : X ∈ P.rootSpace γ) (s : Finset (Module.Dual ℝ P.splitPart))
    (hs : ∀ β ∈ s, P.rootSpace (γ + β) ≠ ⊥ → γ + β ∈ s) :
    ∀ v ∈ (⨆ β ∈ s, P.rootSpace β : Submodule ℝ 𝔸),
      adOp X v ∈ (⨆ β ∈ s, P.rootSpace β : Submodule ℝ 𝔸) := by
  intro v hv
  have hle : (⨆ β ∈ s, P.rootSpace β) ≤ (⨆ β ∈ s, P.rootSpace β).comap (adOp X) := by
    refine iSup₂_le fun β hβ Y hY => ?_
    rw [Submodule.mem_comap, adOp_apply]
    have h := P.lie_mem_rootSpace hX hY
    by_cases h0 : P.rootSpace (γ + β) = ⊥
    · rw [h0, Submodule.mem_bot] at h
      rw [h]
      exact Submodule.zero_mem _
    · exact (le_iSup₂ (f := fun β (_ : β ∈ s) => P.rootSpace β) (γ + β) (hs β hβ h0)) h
  exact hle hv

/-- **`ρ` is positive on the trace dual of a simple root** of a minimal parabolic pair: the
trace of `ad (X X† - X† X)` on the sum of the positive root spaces not proportional to `α`
vanishes. -/
theorem rho_pos_of_isSimpleRoot (hP : P.IsMinimal) {α : Module.Dual ℝ P.splitPart}
    (hα : RealReductiveGroup.IsSimpleRoot P.positiveRoots α) {H : P.splitPart} (hH : P.IsTraceDual α H) :
    0 < P.rho H := by
  classical
  obtain ⟨X, hX, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.1.1.2
  obtain ⟨c, hc_def⟩ : ∃ c, c = traceForm X (R.dagger X) := ⟨_, rfl⟩
  have hc : 0 < c := by
    rw [hc_def, traceForm_comm]; exact traceForm_dagger_self_pos hX0
  obtain ⟨Z, hZeq⟩ : ∃ Z : P.splitPart, (Z : 𝔸) = X * R.dagger X - R.dagger X * X :=
    ⟨⟨_, P.commutator_dagger_mem_splitPart hP hX⟩, rfl⟩
  have hBZ : ∀ H' : P.splitPart, traceForm (Z : 𝔸) H' = α H' * c := fun H' => by
    rw [hZeq, hc_def]; exact P.traceForm_commutator_dagger hX H'
  have hHZ : H = c⁻¹ • Z := hH.unique fun H' => by
    rw [Submodule.coe_smul, traceForm_smul_left, hBZ, mul_comm, mul_assoc,
      mul_inv_cancel₀ hc.ne', mul_one]
  have hZ0 : (Z : 𝔸) ≠ 0 := by
    intro h0
    apply hα.1.1.1
    refine LinearMap.ext fun H' => ?_
    have := hBZ H'
    rw [h0, traceForm_zero_left] at this
    rw [LinearMap.zero_apply]
    exact (mul_eq_zero.1 this.symm).resolve_right hc.ne'
  have hαZ : 0 < α Z := by
    have h1 := P.traceForm_self_pos_of_mem Z.2 hZ0
    rw [hBZ Z] at h1
    nlinarith
  -- the positive roots not proportional to `α`
  obtain ⟨S, hS⟩ : ∃ S, S = P.positiveRoots_finite.toFinset := ⟨_, rfl⟩
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = S.filter (fun β => ¬ ∃ t : ℝ, β = t • α) := ⟨_, rfl⟩
  have hmem : ∀ β, β ∈ S₁ ↔ β ∈ P.positiveRoots ∧ ¬ ∃ t : ℝ, β = t • α := fun β => by
    rw [hS₁, Finset.mem_filter, hS, Set.Finite.mem_toFinset]
  have hplus : ∀ β ∈ S₁, P.rootSpace (α + β) ≠ ⊥ → α + β ∈ S₁ := by
    intro β hβ hne
    rw [hmem] at hβ ⊢
    have hpos : 0 < (α + β) P.regularElement := by
      rw [LinearMap.add_apply]; exact add_pos hα.1.2 hβ.1.2
    refine ⟨⟨⟨fun h0 => ?_, hne⟩, hpos⟩, fun hprop => ?_⟩
    · rw [h0, LinearMap.zero_apply] at hpos; exact lt_irrefl _ hpos
    · obtain ⟨t, ht⟩ := hprop
      refine hβ.2 ⟨t - 1, LinearMap.ext fun H' => ?_⟩
      have := LinearMap.congr_fun ht H'
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this ⊢
      linarith
  have hminus : ∀ β ∈ S₁, P.rootSpace (-α + β) ≠ ⊥ → -α + β ∈ S₁ := by
    intro β hβ hne
    rw [hmem] at hβ ⊢
    have hne0 : -α + β ≠ 0 := fun h0 =>
      hβ.2 ⟨1, by rw [one_smul]; exact (neg_add_eq_zero.1 h0).symm⟩
    have hroot : P.IsRoot (-α + β) := ⟨hne0, hne⟩
    refine ⟨⟨hroot, ?_⟩, fun hprop => ?_⟩
    · rcases lt_or_gt_of_ne (P.isRoot_apply_regularElement_ne_zero hroot) with hlt | hgt
      · exfalso
        have hneg : -(-α + β) ∈ P.positiveRoots := by
          refine ⟨P.isRoot_neg hroot, ?_⟩
          rw [LinearMap.neg_apply]; linarith
        exact hα.2 β hβ.1 _ hneg (by abel)
      · exact hgt
    · obtain ⟨t, ht⟩ := hprop
      refine hβ.2 ⟨t + 1, LinearMap.ext fun H' => ?_⟩
      have := LinearMap.congr_fun ht H'
      simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
        smul_eq_mul] at this ⊢
      linarith
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℝ 𝔸, V = ⨆ β ∈ S₁, P.rootSpace β := ⟨_, rfl⟩
  have hXV : ∀ v ∈ V, adOp X v ∈ V := hV ▸ P.adOp_mapsTo_biSup_rootSpace hX S₁ hplus
  have hYV : ∀ v ∈ V, adOp (R.dagger X) v ∈ V :=
    hV ▸ P.adOp_mapsTo_biSup_rootSpace (P.dagger_mem_rootSpace hX) S₁ hminus
  have hZV : ∀ v ∈ V, adOp (Z : 𝔸) v ∈ V := fun v hv => by
    rw [hZeq, adOp_commutator, LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.mul_apply]
    exact V.sub_mem (hXV _ (hYV _ hv)) (hYV _ (hXV _ hv))
  have htr0 : LinearMap.trace ℝ V ((adOp (Z : 𝔸)).restrict hZV) = 0 := by
    have : (adOp (Z : 𝔸)).restrict hZV =
        (adOp X).restrict hXV * (adOp (R.dagger X)).restrict hYV -
          (adOp (R.dagger X)).restrict hYV * (adOp X).restrict hXV := by
      refine LinearMap.ext fun v => Subtype.ext ?_
      simp only [LinearMap.coe_restrict_apply, LinearMap.sub_apply, Module.End.mul_apply,
        Submodule.coe_sub]
      rw [hZeq, adOp_commutator]
      rfl
    rw [this, map_sub, LinearMap.trace_mul_comm, sub_self]
  have hindep : iSupIndep fun β : S₁ => P.rootSpace β :=
    P.iSupIndep_rootSpace.comp Subtype.val_injective
  have htr := LinearMap.trace_eq_sum_trace_restrict_of_eq_biSup S₁ hindep
    (fun β => P.adOp_mem_rootSpace_self (β := β) Z) V hV hZV
  simp only [trace_adOp_restrict_rootSpace] at htr
  rw [htr0] at htr
  -- the sum over the multiples of `α`
  have hpos : 0 < ∑ β ∈ S.filter (fun β => ¬¬∃ t : ℝ, β = t • α),
      (finrank ℝ (P.rootSpace β) : ℝ) * β Z := by
    apply Finset.sum_pos'
    · intro β hβ
      rw [Finset.mem_filter, hS, Set.Finite.mem_toFinset, not_not] at hβ
      obtain ⟨hβ, t, rfl⟩ := hβ
      have ht : 0 < t := by
        have h1 := hβ.2
        rw [LinearMap.smul_apply, smul_eq_mul] at h1
        nlinarith [hα.1.2]
      refine mul_nonneg (Nat.cast_nonneg _) ?_
      rw [LinearMap.smul_apply, smul_eq_mul]
      exact mul_nonneg ht.le hαZ.le
    · refine ⟨α, ?_, mul_pos (Nat.cast_pos.2 (Submodule.one_le_finrank_iff.2 hα.1.1.2)) hαZ⟩
      rw [Finset.mem_filter, hS, Set.Finite.mem_toFinset, not_not]
      exact ⟨hα.1, 1, (one_smul ℝ α).symm⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun β => ¬∃ t : ℝ, β = t • α)
    (fun β => (finrank ℝ (P.rootSpace β) : ℝ) * β Z)
  rw [← hS₁, ← htr, zero_add] at hsplit
  rw [hHZ, map_smul, smul_eq_mul, P.rho_apply, ← hS, ← hsplit]
  exact mul_pos (inv_pos.2 hc) (mul_pos (by norm_num) hpos)

/-- **`ρ` is positive on the trace duals of the positive roots** of a minimal parabolic pair:
`ρ(H_α) > 0` for every positive restricted root `α`. -/
theorem rho_pos_of_isTraceDual (hP : P.IsMinimal) {α : Module.Dual ℝ P.splitPart}
    (hα : α ∈ P.positiveRoots) {H : P.splitPart} (hH : P.IsTraceDual α H) :
    0 < P.rho H := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = P.positiveRoots_finite.toFinset := ⟨_, rfl⟩
  have hlt : ∀ δ ∈ P.positiveRoots, ∀ ζ : Module.Dual ℝ P.splitPart,
      δ P.regularElement < ζ P.regularElement →
        (S.filter fun x => x P.regularElement < δ P.regularElement).card <
          (S.filter fun x => x P.regularElement < ζ P.regularElement).card := by
    intro δ hδ ζ hδζ
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx => ?_).2
      ⟨δ, ?_, fun h => lt_irrefl _ (Finset.mem_filter.1 h).2⟩)
    · rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.trans hδζ⟩
    · rw [Finset.mem_filter, hS, Set.Finite.mem_toFinset]
      exact ⟨hδ, hδζ⟩
  suffices h : ∀ n : ℕ, ∀ α ∈ P.positiveRoots,
      (S.filter fun x => x P.regularElement < α P.regularElement).card = n →
        ∀ H, P.IsTraceDual α H → 0 < P.rho H from h _ α hα rfl H hH
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih α hα hn H hH
  by_cases hs : RealReductiveGroup.IsSimpleRoot P.positiveRoots α
  · exact P.rho_pos_of_isSimpleRoot hP hs hH
  · have hdec : ∃ β ∈ P.positiveRoots, ∃ γ ∈ P.positiveRoots, α = β + γ := by
      by_contra hne
      push Not at hne
      exact hs ⟨hα, hne⟩
    obtain ⟨β, hβ, γ, hγ, rfl⟩ := hdec
    obtain ⟨Hβ, hHβ⟩ := P.exists_isTraceDual hP hβ.1
    obtain ⟨Hγ, hHγ⟩ := P.exists_isTraceDual hP hγ.1
    rw [hH.unique (hHβ.add hHγ), map_add]
    have hβlt : β P.regularElement < (β + γ) P.regularElement := by
      rw [LinearMap.add_apply]; linarith [hγ.2]
    have hγlt : γ P.regularElement < (β + γ) P.regularElement := by
      rw [LinearMap.add_apply]; linarith [hβ.2]
    exact add_pos (ih _ (hn ▸ hlt β hβ _ hβlt) β hβ rfl Hβ hHβ)
      (ih _ (hn ▸ hlt γ hγ _ hγlt) γ hγ rfl Hγ hHγ)

end ParabolicPair

end Langlands.RealReductive
