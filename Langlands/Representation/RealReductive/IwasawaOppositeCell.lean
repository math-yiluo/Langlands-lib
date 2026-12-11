import Langlands.Representation.RealReductive.IwasawaHeightFlow
import Langlands.Representation.RealReductive.ParabolicCompactLevi
import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicOpenChamber
import Langlands.Representation.RealReductive.AdjointTorusCentralizerProof
import Langlands.Representation.RealReductive.MinimalParabolicPairExistence
import Langlands.Representation.Archimedean.CoverOppositeCell

/-!
# The opposite cell `N̄ S` and the flow `b_t g b_t⁻¹`

For a parabolic pair `P` with inducing subgroup `S = Z_G(A) N` and opposite nilradical subgroup
`N̄`, and for `H` in the open positive chamber of `𝔞`, this module proves:

* an element of `K` fixing `H` under `Ad` lies in `Z_G(A)` (inner type);
* the opposite cell `N̄ S` is open for a minimal pair, stable under right multiplication by `S`
  and under conjugation by `Z_G(A)`;
* conjugation by `exp(m H)`, `m ∈ ℕ`, contracts every element of `N̄` to `1`.
-/

set_option autoImplicit false

noncomputable section

open Topology Filter Langlands.LinearLieGroup Langlands.Archimedean

namespace Langlands.RealReductive

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup

variable (R : RealReductiveGroup 𝔸 G)

/-! ## Centralizers of open-chamber elements -/

/-- `Ad(g)` intertwines the commutator operators: `Ad(g)[X, Y] = [Ad(g) X, Ad(g) Y]`. -/
theorem ad_adOp (g : G) (X Y : 𝔸) : R.ad g (adOp X Y) = adOp (R.ad g X) (R.ad g Y) := by
  simp only [R.ad_apply, adOp_apply, mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left]

/-- If `Ad(g)` fixes `H`, it preserves `𝔤 ∩ ker(ad H - μ)`. -/
theorem ad_mem_lieAdEigenspace {H : 𝔸} {g : G} (hg : R.ad g H = H) {μ : ℝ} {X : 𝔸}
    (hX : X ∈ R.lieAlgebra.toSubmodule ⊓ (adOp H).eigenspace μ) :
    R.ad g X ∈ R.lieAlgebra.toSubmodule ⊓ (adOp H).eigenspace μ := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hX
  refine Submodule.mem_inf.mpr ⟨R.ad_mem_lieAlgebra_of_mem g h1, ?_⟩
  rw [Module.End.mem_eigenspace_iff] at h2 ⊢
  calc adOp H (R.ad g X) = adOp (R.ad g H) (R.ad g X) := by rw [hg]
    _ = R.ad g (adOp H X) := (R.ad_adOp g H X).symm
    _ = μ • R.ad g X := by rw [h2, map_smul]

end RealReductiveGroup

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- If `Ad(g)` fixes an element `H` of the open chamber, it maps `𝔭` into `𝔭`. -/
theorem map_ad_parabolicSubalgebra_le {H : P.splitPart}
    (hH : ∀ α ∈ P.positiveRoots, 0 < α H) {g : G} (hg : R.ad g (H : 𝔸) = H) :
    P.parabolicSubalgebra.map (R.ad g) ≤ P.parabolicSubalgebra := by
  have key : ∀ μ : ℝ, (R.lieAlgebra.toSubmodule ⊓ (adOp (H : 𝔸)).eigenspace μ).map (R.ad g) ≤
      R.lieAlgebra.toSubmodule ⊓ (adOp (H : 𝔸)).eigenspace μ := fun μ =>
    Submodule.map_le_iff_le_comap.mpr fun X hX => R.ad_mem_lieAdEigenspace hg hX
  rw [parabolicSubalgebra, P.zeroRootSpace_eq_lieAdEigenspace_of_openChamber hH,
    P.nilradical_eq_positiveLieAdEigenspaces_of_openChamber hH, Submodule.map_sup,
    Submodule.map_iSup]
  refine sup_le_sup (key 0) (iSup_mono fun μ => ?_)
  rw [Submodule.map_iSup]
  exact iSup_mono fun _ => key μ

/-- An element `g` with `Ad(g) H = H` for `H` in the open chamber normalizes `𝔭`. -/
theorem mem_parabolicSubgroup_of_ad_eq {H : P.splitPart}
    (hH : ∀ α ∈ P.positiveRoots, 0 < α H) {g : G} (hg : R.ad g (H : 𝔸) = H) :
    g ∈ P.parabolicSubgroup := by
  have hg' : R.ad g⁻¹ (H : 𝔸) = H := by
    conv_lhs => rw [← hg]
    rw [← R.ad_mul, inv_mul_cancel, R.ad_one]
  refine le_antisymm (P.map_ad_parabolicSubalgebra_le hH hg) fun X hX => ?_
  refine ⟨R.ad g⁻¹ X, P.map_ad_parabolicSubalgebra_le hH hg' ⟨X, hX, rfl⟩, ?_⟩
  rw [← R.ad_mul, mul_inv_cancel, R.ad_one]

/-- **An element of `K` fixing an open-chamber element of `𝔞` lies in `Z_G(A)`** (inner
type). -/
theorem mem_leviSubgroup_of_ad_eq (hR : R.IsInnerType) {H : P.splitPart}
    (hH : ∀ α ∈ P.positiveRoots, 0 < α H) {k : G} (hk : k ∈ R.maximalCompact)
    (hkH : R.ad k (H : 𝔸) = H) : k ∈ P.leviSubgroup :=
  P.mem_leviSubgroup_of_mem_maximalCompact adjointTorusCentralizerStatement hR hk
    (P.mem_parabolicSubgroup_of_ad_eq hH hkH)

/-! ## The opposite cell -/

/-- The opposite cell `N̄ S = {n s | n ∈ N̄, s ∈ S}`. -/
def oppositeCell : Set G :=
  {g | ∃ n ∈ P.oppositePair.nilradicalSubgroup, ∃ s ∈ P.inducingSubgroup, n * s = g}

theorem mul_mem_oppositeCell {g : G} (hg : g ∈ P.oppositeCell) {s : G}
    (hs : s ∈ P.inducingSubgroup) : g * s ∈ P.oppositeCell := by
  obtain ⟨n, hn, s', hs', rfl⟩ := hg
  exact ⟨n, hn, s' * s, P.inducingSubgroup.mul_mem hs' hs, (mul_assoc _ _ _).symm⟩

theorem one_mem_oppositeCell : (1 : G) ∈ P.oppositeCell :=
  ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, mul_one 1⟩

/-- `Z_G(A)` normalizes `N̄`. -/
theorem conj_mem_oppositeNilradicalSubgroup {z : G} (hz : z ∈ P.leviSubgroup) {n : G}
    (hn : n ∈ P.oppositePair.nilradicalSubgroup) :
    z * n * z⁻¹ ∈ P.oppositePair.nilradicalSubgroup := by
  have hle : P.oppositePair.nilradicalSubgroup ≤
      P.oppositePair.nilradicalSubgroup.comap (MulAut.conj z).toMonoidHom := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨Y, hY, rfl⟩
    show z * R.exp Y * z⁻¹ ∈ P.oppositePair.nilradicalSubgroup
    rw [← R.exp_adjoint_eq]
    refine P.oppositePair.exp_mem_nilradicalSubgroup ?_
    rw [nilradical_oppositePair] at hY ⊢
    exact P.adjoint_mem_oppositeNilradical hz hY
  exact hle hn

/-- The opposite cell is stable under conjugation by `Z_G(A)`. -/
theorem conj_mem_oppositeCell {z : G} (hz : z ∈ P.leviSubgroup) {g : G}
    (hg : g ∈ P.oppositeCell) : z * g * z⁻¹ ∈ P.oppositeCell := by
  obtain ⟨n, hn, s, hs, rfl⟩ := hg
  have hzS := P.leviSubgroup_le_inducingSubgroup hz
  refine ⟨z * n * z⁻¹, P.conj_mem_oppositeNilradicalSubgroup hz hn, z * s * z⁻¹,
    P.inducingSubgroup.mul_mem (P.inducingSubgroup.mul_mem hzS hs)
      (P.inducingSubgroup.inv_mem hzS), by group⟩

/-- **The opposite cell is open** for a minimal parabolic pair. -/
theorem isOpen_oppositeCell (hP : P.IsMinimal) : IsOpen P.oppositeCell := by
  have hP' := (isMinimal_iff_isMinimalParabolicPair P).mp hP
  have he := P.isOpenEmbedding_coverOppositeCell (MonoidHom.id G) (isFiniteCentralCover_id G) hP'
  have hopen : IsOpen ((QuotientGroup.mk : G → G ⧸ P.coverContractingParabolic (MonoidHom.id G)) ⁻¹'
      Set.range (P.coverOppositeCell (MonoidHom.id G))) :=
    he.isOpen_range.preimage QuotientGroup.continuous_mk
  convert hopen using 1
  ext g
  constructor
  · rintro ⟨n, hn, s, hs, rfl⟩
    refine ⟨⟨n, ?_⟩, ?_⟩
    · rw [P.oppositePair.coverN_id]
      exact hn
    · refine QuotientGroup.eq.mpr ?_
      rw [inv_mul_cancel_left]
      exact hs
  · rintro ⟨⟨n, hn⟩, h⟩
    have hn' : n ∈ P.oppositePair.nilradicalSubgroup := by
      rwa [P.oppositePair.coverN_id] at hn
    exact ⟨n, hn', n⁻¹ * g, QuotientGroup.eq.mp h, mul_inv_cancel_left n g⟩

/-! ## Contraction of `N̄` along the flow -/

section Contraction

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

theorem splitPartExp_pow (H : P.splitPart) (m : ℕ) :
    P.splitPartExp H ^ m = P.splitPartExp ((m : ℝ) • H) := by
  induction m with
  | zero => simp [P.splitPartExp_zero]
  | succ m ih => rw [pow_succ, ih, ← P.splitPartExp_add, Nat.cast_succ, add_smul, one_smul]

theorem toUnits_splitPartExp (H : P.splitPart) :
    R.toUnits (P.splitPartExp H : G) = expUnit 𝔸 (H : 𝔸) := by
  rw [P.coe_splitPartExp, R.toUnits_exp]

/-- For `H` in the open chamber, `𝔫̄` is contracted by conjugation by `exp(mH)`, `m → ∞`. -/
theorem oppositeNilradical_le_contractionSpace {H : P.splitPart}
    (hH : ∀ α ∈ P.positiveRoots, 0 < α H) :
    P.oppositeNilradical ≤ contractionSpace (expUnit 𝔸 (-(H : 𝔸))) := by
  refine iSup_le fun α => iSup_le fun hα => ?_
  intro Y hY
  have h0 := (Submodule.mem_iInf _).mp (Submodule.mem_inf.mp hY).2 H
  rw [LinearMap.mem_ker] at h0
  simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    LinearMap.smul_apply, LinearMap.id_apply] at h0
  have h' : (H : 𝔸) * Y - Y * H = α H • Y := sub_eq_zero.mp h0
  have hneg : -α ∈ P.positiveRoots :=
    ⟨P.isRoot_neg hα.1, by simpa only [LinearMap.neg_apply, neg_pos] using hα.2⟩
  have hpos : 0 < -α H := by simpa only [LinearMap.neg_apply] using hH _ hneg
  refine mem_contractionSpace_expUnit_of_sub_eq_smul (μ := -α H) ?_ hpos
  calc -(H : 𝔸) * Y - Y * -(H : 𝔸) = -((H : 𝔸) * Y - Y * H) := by noncomm_ring
    _ = -α H • Y := by rw [h', neg_smul]

theorem toUnits_mem_contractionSubgroup {H : P.splitPart}
    (hH : ∀ α ∈ P.positiveRoots, 0 < α H) {n : G}
    (hn : n ∈ P.oppositePair.nilradicalSubgroup) :
    R.toUnits n ∈ contractionSubgroup R.toUnits.range (expUnit 𝔸 (-(H : 𝔸))) := by
  have hle : P.oppositePair.nilradicalSubgroup ≤
      (contractionSubgroup R.toUnits.range (expUnit 𝔸 (-(H : 𝔸)))).comap R.toUnits := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨Y, hY, rfl⟩
    show R.toUnits (R.exp Y) ∈ contractionSubgroup R.toUnits.range (expUnit 𝔸 (-(H : 𝔸)))
    rw [nilradical_oppositePair] at hY
    have h : (Y : 𝔸) ∈ lieSubmodule (contractionSubgroup R.toUnits.range
        (expUnit 𝔸 (-(H : 𝔸)))) (isClosed_contractionSubgroup R.isClosed_range _) := by
      rw [lieSubmodule_contractionSubgroup R.isClosed_range]
      exact Submodule.mem_inf.mpr ⟨Y.2, P.oppositeNilradical_le_contractionSpace hH hY⟩
    have h1 := (mem_lieSubmodule _).mp h 1
    rw [one_smul] at h1
    rw [R.toUnits_exp]
    exact h1
  exact hle hn

/-- **Contraction of `N̄`**: for `H` in the open chamber and `n ∈ N̄`,
`exp(mH) n exp(-mH) → 1` as `m → ∞` in `ℕ`. -/
theorem tendsto_splitFlow_of_mem_oppositeNilradicalSubgroup {H : P.splitPart}
    (hH : ∀ α ∈ P.positiveRoots, 0 < α H) {n : G}
    (hn : n ∈ P.oppositePair.nilradicalSubgroup) :
    Tendsto (fun m : ℕ => P.splitFlow H n m) atTop (𝓝 1) := by
  have h := (mem_contractionSubgroup.mp (P.toUnits_mem_contractionSubgroup hH hn)).2
  rw [R.isEmbedding.tendsto_nhds_iff, map_one]
  refine Tendsto.congr (fun m => ?_) h
  have e : expUnit 𝔸 (-(H : 𝔸)) = R.toUnits (P.splitPartExp (-H) : G) := by
    rw [P.toUnits_splitPartExp]
    rfl
  have hq : (expUnit 𝔸 (-(H : 𝔸)) ^ m)⁻¹ = R.toUnits (P.splitPartExp ((m : ℝ) • H) : G) := by
    rw [e, ← map_pow, ← map_inv, ← Subgroup.coe_pow, ← Subgroup.coe_inv, P.splitPartExp_pow,
      ← P.splitPartExp_neg, smul_neg, neg_neg]
  rw [hq]
  simp only [Function.comp_apply, splitFlow, map_mul, map_inv, MulAut.conj_apply]

end Contraction

/-! ## Uniform decrease of the height off the opposite cell -/

theorem coe_adjoint_splitLie (g : G) (H : P.splitPart) :
    ((R.adjoint g (P.splitLie H) : R.lieAlgebra) : 𝔸) = R.ad g (H : 𝔸) := by
  rw [R.coe_adjoint_apply, R.ad_apply]
  rfl

/-- The defect `δ(g) = B(Ad(g⁻¹) H - H, Ad(g⁻¹) H - H)`. -/
def compactDefect (H : P.splitPart) (g : G) : ℝ :=
  traceForm (R.ad g⁻¹ (H : 𝔸) - H) (R.ad g⁻¹ (H : 𝔸) - H)

theorem traceForm_flowVector_sub_eq_compactDefect (H : P.splitPart) (g : G) :
    traceForm ((P.flowVector H g : 𝔸) - H) ((P.flowVector H g : 𝔸) - H) =
      P.compactDefect H (P.compactPart g) := by
  rw [flowVector, P.coe_adjoint_splitLie]
  rfl

theorem dagger_ad_sub {k : G} (hk : k ∈ R.maximalCompact) (H : P.splitPart) :
    R.dagger (R.ad k⁻¹ (H : 𝔸) - H) = R.ad k⁻¹ (H : 𝔸) - H := by
  have h1 : R.adjoint ((⟨k, hk⟩⁻¹ : R.maximalCompact) : G) (P.splitLie H) ∈ R.pSpace :=
    R.adjoint_mem_pSpace' _ (R.mem_pSpace.mpr (P.dagger_eq _ H.2))
  have h2 := R.mem_pSpace.mp h1
  change R.dagger.linear _ = _
  rw [map_sub]
  refine congrArg₂ (· - ·) ?_ (P.dagger_eq _ H.2)
  have e := P.coe_adjoint_splitLie ((⟨k, hk⟩⁻¹ : R.maximalCompact) : G) H
  rw [e] at h2
  exact h2

/-- **The defect is positive on `K` off `Z_G(A)`** (inner type, `H` in the open chamber). -/
theorem compactDefect_pos (hR : R.IsInnerType) {H : P.splitPart}
    (hH : ∀ α ∈ P.positiveRoots, 0 < α H) {k : G} (hk : k ∈ R.maximalCompact)
    (hkl : k ∉ P.leviSubgroup) : 0 < P.compactDefect H k := by
  refine R.traceForm_self_pos_of_dagger (P.dagger_ad_sub hk H) fun h0 => hkl ?_
  have hfix : R.ad k⁻¹ (H : 𝔸) = H := sub_eq_zero.mp h0
  have h := P.mem_leviSubgroup_of_ad_eq hR hH (R.maximalCompact.inv_mem hk) hfix
  simpa using P.leviSubgroup.inv_mem h

theorem continuous_compactDefect (H : P.splitPart) : Continuous (P.compactDefect H) := by
  have := IsModuleTopology.isTopologicalRing ℝ 𝔸
  have hc := R.isEmbedding.continuous
  have hY : Continuous fun g : G => R.ad g⁻¹ (H : 𝔸) - H := by
    simp only [R.ad_apply]
    exact (((Units.continuous_val.comp (hc.comp continuous_inv)).mul continuous_const).mul
      (Units.continuous_coe_inv.comp (hc.comp continuous_inv))).sub continuous_const
  let T : 𝔸 →ₗ[ℝ] ℝ := (LinearMap.trace ℝ 𝔸).comp (LinearMap.mul ℝ 𝔸)
  have hT : Continuous T := IsModuleTopology.continuous_of_linearMap T
  have e : P.compactDefect H =
      fun g => T ((R.ad g⁻¹ (H : 𝔸) - H) * (R.ad g⁻¹ (H : 𝔸) - H)) := rfl
  rw [e]
  exact hT.comp (hY.mul hY)

/-- A uniform positive lower bound for the defect on `K \ N̄S`. -/
theorem exists_compactDefect_ge (hR : R.IsInnerType) (hP : P.IsMinimal) {H : P.splitPart}
    (hH : ∀ α ∈ P.positiveRoots, 0 < α H) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ k ∈ R.maximalCompact, k ∉ P.oppositeCell → δ₀ ≤ P.compactDefect H k := by
  set C : Set G := (R.maximalCompact : Set G) \ P.oppositeCell
  have hC : IsCompact C := R.isCompact_maximalCompact.diff (P.isOpen_oppositeCell hP)
  rcases C.eq_empty_or_nonempty with hE | hne
  · refine ⟨1, one_pos, fun k hk hkΩ => ?_⟩
    have hkC : k ∈ C := ⟨hk, hkΩ⟩
    rw [hE] at hkC
    exact hkC.elim
  · obtain ⟨k₀, hk₀, hmin⟩ := hC.exists_isMinOn hne (P.continuous_compactDefect H).continuousOn
    refine ⟨P.compactDefect H k₀, P.compactDefect_pos hR hH hk₀.1 fun hl => hk₀.2 ?_,
      fun k hk hkΩ => isMinOn_iff.mp hmin k ⟨hk, hkΩ⟩⟩
    exact ⟨1, Subgroup.one_mem _, k₀, P.leviSubgroup_le_inducingSubgroup hl, one_mul _⟩

/-- Off the opposite cell, the `K`-component of the flow stays off the cell. -/
theorem compactPart_splitFlow_not_mem (H : P.splitPart) {g : G} (hg : g ∉ P.oppositeCell)
    (t : ℝ) : (P.compactPart (P.splitFlow H g t) : G) ∉ P.oppositeCell := by
  intro hκ
  apply hg
  have h1 : P.splitFlow H g t ∈ P.oppositeCell := by
    rw [← P.compactPart_mul_inducingPart (P.splitFlow H g t)]
    exact P.mul_mem_oppositeCell hκ (P.inducingPart _).2
  have hb : ((P.splitPartExp (t • H) : G))⁻¹ ∈ P.leviSubgroup :=
    P.leviSubgroup.inv_mem (P.splitPartExp (t • H)).2
  have h2 := P.conj_mem_oppositeCell hb h1
  have e : ((P.splitPartExp (t • H) : G))⁻¹ * P.splitFlow H g t *
      ((P.splitPartExp (t • H) : G))⁻¹⁻¹ = g := by
    simp only [splitFlow]
    group
  rwa [e] at h2

/-- **Uniform decrease off the opposite cell**: for `μ` whose trace dual `H_μ` lies in the
open chamber, there is `δ₀ > 0` with `μ(H(b_t k b_t⁻¹)) ≤ -(δ₀ / 2) t` for all `k ∈ K \ N̄S`
and `t ≥ 0`. -/
theorem exists_iwasawaHeight_splitFlow_le (hR : R.IsInnerType) (hP : P.IsMinimal)
    {μ : Module.Dual ℝ P.splitPart} {Hμ : P.splitPart} (hμ : P.IsTraceDual μ Hμ)
    (hH : ∀ α ∈ P.positiveRoots, 0 < α Hμ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ k : R.maximalCompact, (k : G) ∉ P.oppositeCell → ∀ t : ℝ, 0 ≤ t →
      μ (P.iwasawaHeight (P.splitFlow Hμ k t)) ≤ -(δ₀ / 2) * t := by
  obtain ⟨δ₀, hδ₀, hge⟩ := P.exists_compactDefect_ge hR hP hH
  refine ⟨δ₀, hδ₀, fun k hk t ht => ?_⟩
  have hc : ∀ s : ℝ, δ₀ / 2 ≤ (1 / 2 : ℝ) *
      traceForm ((P.flowVector Hμ (P.splitFlow Hμ (k : G) s) : 𝔸) - Hμ)
        ((P.flowVector Hμ (P.splitFlow Hμ (k : G) s) : 𝔸) - Hμ) := fun s => by
    rw [P.traceForm_flowVector_sub_eq_compactDefect]
    have := hge _ (P.compactPart _).2 (P.compactPart_splitFlow_not_mem Hμ hk s)
    linarith
  have h := P.iwasawaHeight_splitFlow_le hP hμ (k : G) hc ht
  rw [P.iwasawaHeight_compact, map_zero, zero_sub, ← neg_mul] at h
  exact h

end ParabolicPair

end Langlands.RealReductive
