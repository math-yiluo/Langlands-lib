import Batteries.Tactic.OpenPrivate
import Langlands.Representation.RealReductive.ParabolicContraction
import Langlands.Representation.RealReductive.CartanPolar
import Langlands.Representation.RealReductive.IwasawaLieAlgebra
import Langlands.Representation.RealReductive.SplitComponent

/-!
# The decomposition `Z_G(A) = M A` of a parabolic pair

For a parabolic pair `P` of a linear real reductive group `R : RealReductiveGroup 𝔸 G`, with
split component `𝔞 = P.splitPart`, centralizer `Z_G(A) = P.leviSubgroup` and
`M = P.zeroLeviSubgroup` (the elements of `Z_G(A)` at which every continuous homomorphism
`Z_G(A) → ℝˣ` has square `1`), this module proves that every `z ∈ Z_G(A)` is uniquely
`z = m exp H` with `m ∈ M` and `H ∈ 𝔞`, that `exp 𝔞` is central in `Z_G(A)`, and that both
components depend continuously and homomorphically on `z`:

* `P.splitCoord : Z_G(A) → 𝔞`, continuous and additive (`splitCoord_mul`);
* `P.zeroLeviPart : Z_G(A) →* M`, continuous;
* `zeroLeviPart_mul_splitPartExp`: `z = zeroLeviPart z * exp (splitCoord z)`, and
  `splitCoord_mul_splitPartExp`, `zeroLeviPart_mul_splitPartExp_of_mem`: for `m ∈ M` and
  `H ∈ 𝔞`, the components of `m exp H` are `m` and `H`.

The coordinate is `H(z) = pr_𝔞 (½ log (z† z))`, with `pr_𝔞` the orthogonal projection onto `𝔞`
for the positive trace form `B = involutionTraceForm R.dagger`. Writing `Y = ½ log (z† z)`,
`k = z exp(-Y)` lies in `K`, so `χ(k)² = 1` for every continuous character `χ`; `Y - H(z)` is
`†`-fixed in `𝔩 = Z_𝔤(𝔞)` and orthogonal to `𝔞`, hence lies in the span of the brackets of `𝔩`,
on which `X ↦ log |χ(exp X)|` vanishes (it is linear by the Lie–Trotter formula and invariant
under conjugation). So `z exp(-H(z)) ∈ M`. Uniqueness rests on `exp 𝔞 ∩ M = 1`: for `H ≠ 0`
the determinant of left multiplication by `z` on a nonzero eigenspace of left multiplication by
`H` with eigenvalue `μ ≠ 0` is a continuous character with value `e^{μ dim V} ≠ ±1` at `exp H`.

Knapp, *Representation Theory of Semisimple Groups* (1986), §V.5, printed pp. 132–133,
writes a parabolic subgroup as `S = MAN` with `𝔪 ⊕ 𝔞 = Z_𝔤(𝔞)`; the decomposition proved here
is the factorization `Z_G(A) = M A` for the group `M` of the module `Parabolic`.
-/

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology Matrix.Norms.L2Operator MatrixOrder

universe u v

open private regularTrace_mul_comm from Langlands.Representation.RealReductive.IwasawaLieAlgebra

namespace Langlands.RealReductive

open Langlands.LinearLieGroup Langlands.Shimura Topology

section Eigenspaces

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸]

/-- Left multiplication by an element commuting with `H` preserves the eigenspaces of left
multiplication by `H`. -/
theorem mul_mem_eigenspace_mulLeft {H a v : 𝔸} {μ : ℝ} (ha : Commute a H)
    (hv : v ∈ Module.End.eigenspace (LinearMap.mulLeft ℝ H) μ) :
    a * v ∈ Module.End.eigenspace (LinearMap.mulLeft ℝ H) μ := by
  have hv' : H * v = μ • v := Module.End.mem_eigenspace_iff.mp hv
  refine Module.End.mem_eigenspace_iff.mpr ?_
  change H * (a * v) = μ • (a * v)
  rw [← mul_assoc, ← ha.eq, mul_assoc, hv', mul_smul_comm]

variable [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- For a `†`-fixed `H`, the real eigenspaces of left multiplication by `H` span `𝔸`: left
multiplication by `H` is symmetric for the positive definite form `involutionTraceForm R.dagger`. -/
theorem iSup_eigenspace_mulLeft_eq_top (R : RealReductiveGroup 𝔸 G) {H : 𝔸} (hH : R.dagger H = H) :
    (⨆ μ : ℝ, Module.End.eigenspace (LinearMap.mulLeft ℝ H) μ) = ⊤ := by
  let B := involutionTraceForm R.dagger
  have hpos (X : 𝔸) (hX : X ≠ 0) : 0 < B X X :=
    involutionTraceForm_self_pos R.dagger_isPositive hX
  let core : InnerProductSpace.Core ℝ 𝔸 :=
    { inner := fun X Y => B X Y
      conj_inner_symm := fun X Y => involutionTraceForm_comm R.dagger Y X
      re_inner_nonneg := fun X => by
        by_cases hX : X = 0
        · subst X
          change 0 ≤ B 0 0
          simp
        · exact (hpos X hX).le
      add_left := fun X Y Z => by
        change B (X + Y) Z = B X Z + B Y Z
        rw [map_add, LinearMap.add_apply]
      smul_left := fun X Y r => by
        change B (r • X) Y = r * B X Y
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      definite := fun X hX => by
        by_contra h
        exact (hpos X h).ne' hX }
  let := core.toNormedAddCommGroup
  let := InnerProductSpace.ofCore (show PreInnerProductSpace.Core ℝ 𝔸 from inferInstance)
  have hs : LinearMap.IsSymmetric (𝕜 := ℝ) (E := 𝔸) (LinearMap.mulLeft ℝ H) := by
    intro X Y
    change B (H * X) Y = B X (H * Y)
    simp only [B]
    rw [involutionTraceForm_mul_left R.dagger H X Y, hH]
  exact Submodule.orthogonal_eq_bot_iff.mp hs.orthogonalComplement_iSup_eigenspaces_eq_bot

end Eigenspaces

namespace ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-! ## Characters of `Z_G(A)` on compact elements -/

theorem isClosed_leviSubgroup : IsClosed (P.leviSubgroup : Set G) := by
  have h : (P.leviSubgroup : Set G) = R.toUnits ⁻¹' (P.leviUnits : Set 𝔸ˣ) := by
    ext g
    exact P.toUnits_mem_leviUnits_iff.symm
  rw [h]
  exact P.isClosed_leviUnits.preimage R.isEmbedding.continuous

/-- A continuous character `χ : Z_G(A) → ℝˣ` takes the values `±1` on `K ∩ Z_G(A)`, which is
compact. -/
theorem sq_eq_one_of_mem_maximalCompact (χ : P.leviSubgroup →* ℝˣ) (hχ : Continuous χ)
    (z : P.leviSubgroup) (hz : (z : G) ∈ R.maximalCompact) : χ z ^ 2 = 1 := by
  let C : Set P.leviSubgroup := Subtype.val ⁻¹' (R.maximalCompact : Set G)
  have hC : IsCompact C :=
    P.isClosed_leviSubgroup.isClosedEmbedding_subtypeVal.isCompact_preimage
      R.isCompact_maximalCompact
  let f : P.leviSubgroup → ℝ := fun w => |((χ w : ℝˣ) : ℝ)|
  have hf : Continuous f := (Units.continuous_val.comp hχ).abs
  obtain ⟨B, hB⟩ := hC.bddAbove_image hf.continuousOn
  let a : ℝ := |((χ z : ℝˣ) : ℝ)|
  have ha0 : 0 < a := abs_pos.mpr (χ z).ne_zero
  have hpow (n : ℤ) : a ^ n ≤ B := by
    have hmem : z ^ n ∈ C := by
      change ((z ^ n : P.leviSubgroup) : G) ∈ R.maximalCompact
      rw [SubgroupClass.coe_zpow]
      exact R.maximalCompact.zpow_mem hz n
    have h := hB ⟨z ^ n, hmem, rfl⟩
    simpa only [f, map_zpow, Units.val_zpow_eq_zpow_val, abs_zpow] using h
  have ha : a = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B (one_lt_inv₀ ha0 |>.mpr hlt)
      have h := hpow (-(n : ℤ))
      rw [zpow_neg, zpow_natCast, ← inv_pow] at h
      exact absurd h (not_le.mpr hn)
    · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B hgt
      have h := hpow (n : ℤ)
      rw [zpow_natCast] at h
      exact absurd h (not_le.mpr hn)
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, ← sq_abs]
  change a ^ 2 = 1
  rw [ha, one_pow]

/-! ## The centralizer `𝔩 = Z_𝔤(𝔞)` -/

/-- The centralizer `𝔩 = Z_𝔤(𝔞)`: the elements of `𝔤` commuting in `𝔸` with every element of `𝔞`.
Its exponentials lie in `Z_G(A)` (`leviExp`). -/
def leviLie : Submodule ℝ 𝔸 where
  carrier := {X | X ∈ R.lieAlgebra ∧ ∀ H ∈ P.splitPart, Commute X H}
  add_mem' {_ _} hX hY :=
    ⟨R.lieAlgebra.add_mem hX.1 hY.1, fun H hH => (hX.2 H hH).add_left (hY.2 H hH)⟩
  zero_mem' := ⟨R.lieAlgebra.zero_mem, fun H _ => Commute.zero_left H⟩
  smul_mem' c _ hX := ⟨R.lieAlgebra.smul_mem c hX.1, fun H hH => (hX.2 H hH).smul_left c⟩

theorem mem_leviLie {X : 𝔸} :
    X ∈ P.leviLie ↔ X ∈ R.lieAlgebra ∧ ∀ H ∈ P.splitPart, Commute X H :=
  Iff.rfl

theorem splitPart_le_leviLie : P.splitPart ≤ P.leviLie :=
  fun X hX => ⟨P.splitPart_le hX, fun H hH => P.commute X hX H hH⟩

theorem lie_mem_leviLie {V W : 𝔸} (hV : V ∈ P.leviLie) (hW : W ∈ P.leviLie) :
    V * W - W * V ∈ P.leviLie := by
  refine ⟨?_, fun H hH => ?_⟩
  · have h := R.lieAlgebra.lie_mem hV.1 hW.1
    rwa [LieRing.of_associative_ring_bracket] at h
  · exact (((hV.2 H hH).mul_left (hW.2 H hH))).sub_left ((hW.2 H hH).mul_left (hV.2 H hH))

theorem dagger_mem_leviLie {X : 𝔸} (hX : X ∈ P.leviLie) : R.dagger X ∈ P.leviLie := by
  refine ⟨R.dagger_mem_lieAlgebra hX.1, fun H hH => ?_⟩
  have h := congrArg R.dagger (hX.2 H hH).eq
  rw [R.dagger.apply_mul, R.dagger.apply_mul, P.dagger_eq H hH] at h
  exact h.symm

theorem unitConjugation_mem_lieAlgebra {u : 𝔸ˣ} (hu : u ∈ R.toUnits.range) {X : 𝔸}
    (hX : X ∈ R.lieAlgebra) : unitConjugation u X ∈ R.lieAlgebra := by
  change X ∈ lieSubmodule R.toUnits.range R.isClosed_range at hX
  change unitConjugation u X ∈ lieSubmodule R.toUnits.range R.isClosed_range
  refine (mem_lieSubmodule R.isClosed_range).mpr fun t => ?_
  rw [← map_smul, expUnit_unitConjugation, MulAut.conj_apply]
  exact R.toUnits.range.mul_mem (R.toUnits.range.mul_mem hu
    ((mem_lieSubmodule R.isClosed_range).mp hX t)) (R.toUnits.range.inv_mem hu)

theorem unitConjugation_mem_leviLie {u : 𝔸ˣ} (hu : u ∈ P.leviUnits) {X : 𝔸}
    (hX : X ∈ P.leviLie) : unitConjugation u X ∈ P.leviLie := by
  refine ⟨unitConjugation_mem_lieAlgebra hu.1 hX.1, fun H hH => ?_⟩
  rw [unitConjugation_apply]
  exact ((hu.2 H hH).mul_left (hX.2 H hH)).mul_left (hu.2 H hH).units_inv_left

/-- `exp X ∈ Z_G(A)` for `X ∈ 𝔩`. -/
def leviExp (X : P.leviLie) : P.leviSubgroup :=
  ⟨R.exp ⟨X, X.2.1⟩, by
    rw [← P.toUnits_mem_leviUnits_iff, R.toUnits_exp]
    exact P.expUnit_mem_leviUnits X.2.1 X.2.2⟩

theorem toUnits_leviExp (X : P.leviLie) :
    R.toUnits (P.leviExp X : G) = expUnit 𝔸 (X : 𝔸) :=
  R.toUnits_exp _

theorem leviExp_injective_toUnits {z w : P.leviSubgroup}
    (h : R.toUnits (z : G) = R.toUnits (w : G)) : z = w :=
  Subtype.ext (R.toUnits_injective h)

theorem leviExp_zero : P.leviExp 0 = 1 := by
  apply P.leviExp_injective_toUnits
  rw [P.toUnits_leviExp]
  exact Units.ext (by simp)

theorem leviExp_add_of_commute {X Y : P.leviLie} (h : Commute (X : 𝔸) (Y : 𝔸)) :
    P.leviExp (X + Y) = P.leviExp X * P.leviExp Y := by
  apply P.leviExp_injective_toUnits
  rw [Subgroup.coe_mul, map_mul, P.toUnits_leviExp, P.toUnits_leviExp, P.toUnits_leviExp]
  exact Units.ext (by simp [exp_add_of_commute' h])

theorem continuous_leviExp : Continuous P.leviExp :=
  (R.continuous_exp.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

/-- `z ↦ ((toUnits z : 𝔸ˣ) : 𝔸)` is an embedding of `Z_G(A)` into `𝔸`. -/
theorem isEmbedding_leviSubgroup_val :
    IsEmbedding (fun z : P.leviSubgroup => ((R.toUnits (z : G) : 𝔸ˣ) : 𝔸)) :=
  Units.isOpenEmbedding_val.isEmbedding.comp (R.isEmbedding.comp IsEmbedding.subtypeVal)

/-- **The Lie–Trotter formula in `Z_G(A)`**. -/
theorem tendsto_leviExp_mul_pow (X Y : P.leviLie) :
    Tendsto (fun n : ℕ => (P.leviExp ((n : ℝ)⁻¹ • X) * P.leviExp ((n : ℝ)⁻¹ • Y)) ^ n) atTop
      (𝓝 (P.leviExp (X + Y))) := by
  rw [P.isEmbedding_leviSubgroup_val.tendsto_nhds_iff]
  have h := tendsto_exp_mul_exp_pow (X : 𝔸) (Y : 𝔸)
  convert h using 1
  · funext n
    simp only [Function.comp_apply, SubgroupClass.coe_pow, Subgroup.coe_mul, map_pow, map_mul,
      P.toUnits_leviExp, Units.val_pow_eq_pow_val, Units.val_mul, coe_expUnit,
      Submodule.coe_smul]
  · simp only [P.toUnits_leviExp, coe_expUnit, Submodule.coe_add]

/-! ## The linear form `X ↦ log |χ(exp X)|` on `𝔩` -/

variable {P}

theorem continuous_log_abs_char {χ : P.leviSubgroup →* ℝˣ} (hχ : Continuous χ) :
    Continuous fun z => Real.log |((χ z : ℝˣ) : ℝ)| :=
  ((Units.continuous_val.comp hχ).abs).log fun z => abs_ne_zero.mpr (χ z).ne_zero

theorem log_abs_char_mul (χ : P.leviSubgroup →* ℝˣ) (a b : P.leviSubgroup) :
    Real.log |((χ (a * b) : ℝˣ) : ℝ)| =
      Real.log |((χ a : ℝˣ) : ℝ)| + Real.log |((χ b : ℝˣ) : ℝ)| := by
  rw [map_mul, Units.val_mul, abs_mul,
    Real.log_mul (abs_ne_zero.mpr (χ a).ne_zero) (abs_ne_zero.mpr (χ b).ne_zero)]

theorem log_abs_char_pow (χ : P.leviSubgroup →* ℝˣ) (a : P.leviSubgroup) (n : ℕ) :
    Real.log |((χ (a ^ n) : ℝˣ) : ℝ)| = n * Real.log |((χ a : ℝˣ) : ℝ)| := by
  rw [map_pow, Units.val_pow_eq_pow_val, abs_pow, Real.log_pow]

theorem log_abs_char_conj (χ : P.leviSubgroup →* ℝˣ) (a b : P.leviSubgroup) :
    Real.log |((χ (a * b * a⁻¹) : ℝˣ) : ℝ)| = Real.log |((χ b : ℝˣ) : ℝ)| := by
  rw [map_mul, map_mul, map_inv, mul_comm (χ a), mul_inv_cancel_right]

variable (P)

/-- `log |χ(exp X)|` for a character `χ` of `Z_G(A)` and `X ∈ 𝔩`. -/
def charLog (χ : P.leviSubgroup →* ℝˣ) (X : P.leviLie) : ℝ :=
  Real.log |((χ (P.leviExp X) : ℝˣ) : ℝ)|

variable {P}

theorem charLog_smul {χ : P.leviSubgroup →* ℝˣ} (hχ : Continuous χ) (t : ℝ) (X : P.leviLie) :
    P.charLog χ (t • X) = t * P.charLog χ X := by
  let f : ℝ →+ ℝ :=
    { toFun := fun s => P.charLog χ (s • X)
      map_zero' := by simp [charLog, P.leviExp_zero]
      map_add' := fun s s' => by
        simp only [charLog]
        rw [add_smul, P.leviExp_add_of_commute (by
          simp only [Submodule.coe_smul]
          exact ((Commute.refl (X : 𝔸)).smul_left s).smul_right s'), log_abs_char_mul] }
  have hf : Continuous f :=
    (continuous_log_abs_char hχ).comp
      (P.continuous_leviExp.comp (continuous_id.smul continuous_const))
  have h := map_real_smul f hf t 1
  simpa [f, smul_eq_mul] using h

theorem charLog_add {χ : P.leviSubgroup →* ℝˣ} (hχ : Continuous χ) (X Y : P.leviLie) :
    P.charLog χ (X + Y) = P.charLog χ X + P.charLog χ Y := by
  have h := ((continuous_log_abs_char hχ).tendsto _).comp (P.tendsto_leviExp_mul_pow X Y)
  have he : (fun z : P.leviSubgroup => Real.log |((χ z : ℝˣ) : ℝ)|) ∘
      (fun n : ℕ => (P.leviExp ((n : ℝ)⁻¹ • X) * P.leviExp ((n : ℝ)⁻¹ • Y)) ^ n) =ᶠ[atTop]
      fun _ => P.charLog χ X + P.charLog χ Y := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp only [Function.comp_apply]
    rw [log_abs_char_pow, log_abs_char_mul]
    change (n : ℝ) * (P.charLog χ _ + P.charLog χ _) = _
    rw [charLog_smul hχ, charLog_smul hχ, ← mul_add, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_mul]
  exact tendsto_nhds_unique (h.congr' he) tendsto_const_nhds

/-- `X ↦ log |χ(exp X)|` is linear on `𝔩`, by the Lie–Trotter formula. -/
def charLogLinear {χ : P.leviSubgroup →* ℝˣ} (hχ : Continuous χ) : P.leviLie →ₗ[ℝ] ℝ where
  toFun := P.charLog χ
  map_add' := charLog_add hχ
  map_smul' t X := charLog_smul hχ t X

theorem charLog_conj {χ : P.leviSubgroup →* ℝˣ} (V W : P.leviLie) (s : ℝ) :
    P.charLog χ ⟨unitConjugation (expUnit 𝔸 (s • (V : 𝔸))) W,
      P.unitConjugation_mem_leviLie (P.expUnit_mem_leviUnits
        (R.lieAlgebra.smul_mem s V.2.1) fun H hH => (V.2.2 H hH).smul_left s) W.2⟩ =
      P.charLog χ W := by
  have h : P.leviExp ⟨unitConjugation (expUnit 𝔸 (s • (V : 𝔸))) W,
      P.unitConjugation_mem_leviLie (P.expUnit_mem_leviUnits
        (R.lieAlgebra.smul_mem s V.2.1) fun H hH => (V.2.2 H hH).smul_left s) W.2⟩ =
      P.leviExp (s • V) * P.leviExp W * (P.leviExp (s • V))⁻¹ := by
    apply P.leviExp_injective_toUnits
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, P.toUnits_leviExp,
      expUnit_unitConjugation, MulAut.conj_apply, Submodule.coe_smul]
  unfold charLog
  rw [h, log_abs_char_conj]

/-- **`log |χ(exp X)|` vanishes on brackets** `[V, W]` of `𝔩`. -/
theorem charLog_lie {χ : P.leviSubgroup →* ℝˣ} (hχ : Continuous χ) (V W : P.leviLie) :
    P.charLog χ ⟨(V : 𝔸) * W - W * V, P.lie_mem_leviLie V.2 W.2⟩ = 0 := by
  obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_extend (charLogLinear hχ)
  have hℓx (x : P.leviLie) : ℓ x = P.charLog χ x := by
    exact LinearMap.congr_fun hℓ x
  let c : ℝ → 𝔸 := fun s =>
    NormedSpace.exp (s • (V : 𝔸)) * W * NormedSpace.exp (s • (-(V : 𝔸)))
  have hc (s : ℝ) : ℓ (c s) = P.charLog χ W := by
    have h := charLog_conj (χ := χ) V W s
    rw [← hℓx] at h
    rw [← h]
    congr 1
    simp only [c, unitConjugation_apply, coe_expUnit, coe_expUnit_inv, smul_neg]
  have hd : HasDerivAt c ((V : 𝔸) * W - W * V) 0 := by
    have h1 := ((hasDerivAt_exp_smul_const' (V : 𝔸) (0 : ℝ)).mul_const (W : 𝔸)).mul
      (hasDerivAt_exp_smul_const' (-(V : 𝔸)) (0 : ℝ))
    convert h1 using 1
    simp only [zero_smul, NormedSpace.exp_zero, mul_one, one_mul, mul_neg]
    abel
  have hd' := (LinearMap.toContinuousLinearMap ℓ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  have hconst : (⇑(LinearMap.toContinuousLinearMap ℓ) ∘ c) = fun _ => P.charLog χ W := by
    funext s
    exact hc s
  rw [hconst] at hd'
  have h0 := hd'.unique (hasDerivAt_const (0 : ℝ) (P.charLog χ W))
  rw [← hℓx]
  simpa using h0

/-! ## The positive trace form -/

section TraceForm

variable (R)

/-- `B(x†, y) = B(x, y†)` for the positive trace form `B`. -/
theorem involutionTraceForm_dagger (x y : 𝔸) :
    involutionTraceForm R.dagger (R.dagger x) y = involutionTraceForm R.dagger x (R.dagger y) := by
  simp only [involutionTraceForm_apply, R.dagger.apply_apply]
  rw [regularTrace_mul_comm x y, regularTrace_mul_comm (R.dagger y) (R.dagger x)]
  ring

theorem eq_zero_of_involutionTraceForm_self {x : 𝔸} (h : involutionTraceForm R.dagger x x = 0) :
    x = 0 := by
  by_contra hx
  exact (involutionTraceForm_self_pos R.dagger_isPositive hx).ne' h

theorem involutionTraceForm_isRefl : (involutionTraceForm R.dagger).IsRefl :=
  fun x y h => by rw [involutionTraceForm_comm]; exact h

/-- Every subspace of `𝔸` is complementary to its orthogonal for the positive trace form. -/
theorem isCompl_orthogonal_involutionTraceForm (W : Submodule ℝ 𝔸) :
    IsCompl W ((involutionTraceForm R.dagger).orthogonal W) := by
  refine LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate
    (involutionTraceForm_isRefl R) ⟨fun x hx => ?_, fun x hx => ?_⟩
  · exact Subtype.ext (eq_zero_of_involutionTraceForm_self R (hx x))
  · exact Subtype.ext (eq_zero_of_involutionTraceForm_self R (hx x))

end TraceForm

/-! ## The bracket span `[𝔩, 𝔩]` -/

/-- The span `[𝔩, 𝔩]` of the brackets `V W - W V` of elements of `𝔩`. -/
def leviBracket : Submodule ℝ 𝔸 :=
  Submodule.span ℝ {x | ∃ V ∈ P.leviLie, ∃ W ∈ P.leviLie, V * W - W * V = x}

theorem lie_mem_leviBracket {V W : 𝔸} (hV : V ∈ P.leviLie) (hW : W ∈ P.leviLie) :
    V * W - W * V ∈ P.leviBracket :=
  Submodule.subset_span ⟨V, hV, W, hW, rfl⟩

theorem leviBracket_le_leviLie : P.leviBracket ≤ P.leviLie :=
  Submodule.span_le.mpr fun _ ⟨_, hV, _, hW, h⟩ => h ▸ P.lie_mem_leviLie hV hW

theorem dagger_mem_leviBracket {x : 𝔸} (hx : x ∈ P.leviBracket) :
    R.dagger x ∈ P.leviBracket := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨V, hV, W, hW, rfl⟩ := h
    rw [R.dagger.linear.map_sub]
    change R.dagger (V * W) - R.dagger (W * V) ∈ _
    rw [R.dagger.apply_mul, R.dagger.apply_mul]
    exact P.lie_mem_leviBracket (P.dagger_mem_leviLie hW) (P.dagger_mem_leviLie hV)
  | zero =>
    rw [R.dagger.linear.map_zero]
    exact P.leviBracket.zero_mem
  | add x y _ _ hx hy =>
    rw [R.dagger.linear.map_add]
    exact P.leviBracket.add_mem hx hy
  | smul a x _ hx =>
    rw [R.dagger.linear.map_smul]
    exact P.leviBracket.smul_mem a hx

/-- **A `†`-fixed element of `𝔩` orthogonal to `𝔞` lies in `[𝔩, 𝔩]`.** Write `Y = Y₁ + Y₂` with
`Y₁ ∈ [𝔩, 𝔩]` and `Y₂` orthogonal to `[𝔩, 𝔩]`. Then `Y₂` is central in `𝔩` (the bracket
`[V, Y₂]` is orthogonal to itself), `†`-fixed, hence in `𝔞` (`ParabolicPair.mem_splitPart`), and
orthogonal to itself. -/
theorem mem_leviBracket_of_orthogonal {Y : 𝔸} (hY : Y ∈ P.leviLie) (hσ : R.dagger Y = Y)
    (hB : ∀ H ∈ P.splitPart, involutionTraceForm R.dagger Y H = 0) : Y ∈ P.leviBracket := by
  let B := involutionTraceForm R.dagger
  let C := P.leviBracket
  have hc := isCompl_orthogonal_involutionTraceForm R C
  have hY' : Y ∈ C ⊔ B.orthogonal C := by rw [hc.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨Y₁, hY₁, Y₂, hY₂, hsum⟩ := Submodule.mem_sup.mp hY'
  have horth : ∀ c ∈ C, B c Y₂ = 0 := fun c hc' =>
    (LinearMap.BilinForm.mem_orthogonal_iff.mp hY₂) c hc'
  have hY₂e : Y₂ = Y - Y₁ := by rw [← hsum]; abel
  have hY₂l : Y₂ ∈ P.leviLie := by
    rw [hY₂e]
    exact P.leviLie.sub_mem hY (P.leviBracket_le_leviLie hY₁)
  -- `Y₂` is central in `𝔩`
  have hcent : ∀ V ∈ P.leviLie, V * Y₂ = Y₂ * V := by
    intro V hV
    let Z := V * Y₂ - Y₂ * V
    have hZC : Z ∈ C := P.lie_mem_leviBracket hV hY₂l
    have hZZ : B Z Z = 0 := by
      calc
        B Z Z = B (V * Y₂) Z - B (Y₂ * V) Z := by
          exact LinearMap.map_sub₂ B (V * Y₂) (Y₂ * V) Z
        _ = B Y₂ (R.dagger V * Z) - B Y₂ (Z * R.dagger V) := by
          simp only [B]
          rw [involutionTraceForm_mul_left, involutionTraceForm_mul_right]
        _ = B (R.dagger V * Z - Z * R.dagger V) Y₂ := by
          simp only [B]
          rw [involutionTraceForm_comm _ Y₂ (R.dagger V * Z),
            involutionTraceForm_comm _ Y₂ (Z * R.dagger V), map_sub, LinearMap.sub_apply]
        _ = 0 := horth _ (P.lie_mem_leviBracket (P.dagger_mem_leviLie hV)
          (P.leviBracket_le_leviLie hZC))
    exact sub_eq_zero.mp (eq_zero_of_involutionTraceForm_self R hZZ)
  -- `Y₂` is `†`-fixed
  have hσ₂ : R.dagger Y₂ = Y₂ := by
    let D := Y₂ - R.dagger Y₂
    have hDo : D ∈ B.orthogonal C := by
      refine LinearMap.BilinForm.mem_orthogonal_iff.mpr fun c hc' => ?_
      change B c (Y₂ - R.dagger Y₂) = 0
      rw [map_sub, horth c hc', zero_sub, neg_eq_zero]
      simp only [B]
      rw [← involutionTraceForm_dagger]
      exact horth _ (P.dagger_mem_leviBracket hc')
    have hDC : D ∈ C := by
      have h : D = R.dagger Y₁ - Y₁ := by
        simp only [D, hY₂e, R.dagger.linear.map_sub]
        change Y - Y₁ - (R.dagger Y - R.dagger Y₁) = _
        rw [hσ]
        abel
      rw [h]
      exact C.sub_mem (P.dagger_mem_leviBracket hY₁) hY₁
    have hD := Submodule.disjoint_def.mp hc.disjoint D hDC hDo
    exact (sub_eq_zero.mp hD).symm
  -- so `Y₂ ∈ 𝔞`
  have hY₂a : Y₂ ∈ P.splitPart := P.mem_splitPart Y₂ hY₂l.1 hσ₂ fun Y' hY' hcomm =>
    (hcent Y' ⟨hY', fun H hH => (hcomm H hH).symm⟩).symm
  have hY₂0 : Y₂ = 0 := by
    apply eq_zero_of_involutionTraceForm_self R
    change B Y₂ Y₂ = 0
    have e : B Y₂ Y₂ = B (Y - Y₁) Y₂ := by rw [← hY₂e]
    rw [e, map_sub, LinearMap.sub_apply, hB Y₂ hY₂a, horth Y₁ hY₁, sub_zero]
  rw [← hsum, hY₂0, add_zero]
  exact hY₁

theorem charLog_eq_zero_of_mem_leviBracket {χ : P.leviSubgroup →* ℝˣ} (hχ : Continuous χ)
    {x : 𝔸} (hx : x ∈ P.leviBracket) (hxl : x ∈ P.leviLie) : P.charLog χ ⟨x, hxl⟩ = 0 := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨V, hV, W, hW, rfl⟩ := h
    exact charLog_lie hχ ⟨V, hV⟩ ⟨W, hW⟩
  | zero =>
    exact (charLogLinear hχ).map_zero
  | add x y hx' hy' hx hy =>
    have e : (⟨x + y, hxl⟩ : P.leviLie) =
        ⟨x, P.leviBracket_le_leviLie hx'⟩ + ⟨y, P.leviBracket_le_leviLie hy'⟩ := rfl
    rw [e, charLog_add hχ, hx, hy, add_zero]
  | smul a x hx' hx =>
    have e : (⟨a • x, hxl⟩ : P.leviLie) = a • ⟨x, P.leviBracket_le_leviLie hx'⟩ := rfl
    rw [e, charLog_smul hχ, hx, mul_zero]

/-! ## The `𝔞`-coordinate of an element of `Z_G(A)` -/

/-- The projection of `𝔸` onto `𝔞` along its orthogonal for the positive trace form. -/
def splitProj : 𝔸 →ₗ[ℝ] 𝔸 :=
  P.splitPart.projection _ (isCompl_orthogonal_involutionTraceForm R P.splitPart)

theorem splitProj_mem (x : 𝔸) : P.splitProj x ∈ P.splitPart :=
  Submodule.projection_apply_mem _ _

theorem splitProj_of_mem {x : 𝔸} (hx : x ∈ P.splitPart) : P.splitProj x = x :=
  Submodule.projection_apply_of_mem_left _ hx

theorem involutionTraceForm_sub_splitProj (x : 𝔸) {H : 𝔸} (hH : H ∈ P.splitPart) :
    involutionTraceForm R.dagger (x - P.splitProj x) H = 0 := by
  have hc := isCompl_orthogonal_involutionTraceForm R P.splitPart
  have h := Submodule.projection_add_projection_eq_self hc x
  have hmem : x - P.splitProj x ∈ (involutionTraceForm R.dagger).orthogonal P.splitPart := by
    have e : x - P.splitProj x =
        ((involutionTraceForm R.dagger).orthogonal P.splitPart).projection P.splitPart hc.symm x := by
      refine (eq_sub_iff_add_eq.mpr ?_).symm
      rw [add_comm]
      exact h
    rw [e]
    exact Submodule.projection_apply_mem _ _
  rw [involutionTraceForm_comm]
  exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hmem) H hH

theorem dagger_splitProj (x : 𝔸) : R.dagger (P.splitProj x) = P.splitProj x :=
  P.dagger_eq _ (P.splitProj_mem x)

/-- Elements commuting with `z†z` commute with `log (z†z)`. -/
theorem commute_logGram {g : G} {a : 𝔸}
    (ha : Commute a (R.dagger (R.toUnits g : 𝔸) * (R.toUnits g : 𝔸))) :
    Commute a (R.logGram g) := by
  let ρ := AlgebraInvolution.regularMatrix R.dagger_isPositive
  have hinj := AlgebraInvolution.regularMatrix_injective R.dagger_isPositive
  have hsa : IsSelfAdjoint (ρ (R.logGram g)) := by
    change star (ρ _) = ρ _
    rw [← AlgebraInvolution.regularMatrix_apply_involution, R.dagger_logGram]
  have hexp : ρ (NormedSpace.exp (R.logGram g)) = NormedSpace.exp (ρ (R.logGram g)) := by
    let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
    exact NormedSpace.map_exp ρ (ρ).toLinearMap.continuous_of_finiteDimensional _
  have hlog : CFC.log (NormedSpace.exp (ρ (R.logGram g))) = ρ (R.logGram g) :=
    CFC.log_exp _ hsa
  have hc : Commute (ρ a) (NormedSpace.exp (ρ (R.logGram g))) := by
    rw [← hexp, R.exp_logGram]
    exact ha.map ρ
  have hc' : Commute (ρ a) (ρ (R.logGram g)) := by
    rw [← hlog]
    exact (hc.symm.cfc_real Real.log).symm
  apply hinj
  rw [map_mul, map_mul]
  exact hc'.eq

/-- `Y = ½ log (z† z)` for `z ∈ Z_G(A)`: a `†`-fixed element of `𝔩` with `z exp(-Y) ∈ K`
(`mul_leviExp_inv_mem_maximalCompact`). -/
def leviLog (z : P.leviSubgroup) : 𝔸 :=
  (1 / 2 : ℝ) • R.logGram (z : G)

theorem dagger_leviLog (z : P.leviSubgroup) : R.dagger (P.leviLog z) = P.leviLog z := by
  rw [leviLog, R.dagger.apply_smul, R.dagger_logGram]

theorem leviLog_mem_leviLie (z : P.leviSubgroup) : P.leviLog z ∈ P.leviLie := by
  refine ⟨R.lieAlgebra.smul_mem _ (R.logGram_mem_lieAlgebra _), fun H hH => ?_⟩
  have hz : Commute ((R.toUnits (z : G) : 𝔸ˣ) : 𝔸) H :=
    ((P.toUnits_mem_leviUnits_iff.mpr z.2).2 H hH)
  have hzd : Commute (R.dagger ((R.toUnits (z : G) : 𝔸ˣ) : 𝔸)) H := by
    have h := congrArg R.dagger hz.eq
    rw [R.dagger.apply_mul, R.dagger.apply_mul, P.dagger_eq H hH] at h
    exact h.symm
  exact ((commute_logGram (hzd.mul_left hz).symm).symm).smul_left _

theorem exp_leviLog_mul_self (z : P.leviSubgroup) :
    NormedSpace.exp (P.leviLog z) * NormedSpace.exp (P.leviLog z) =
      R.dagger ((R.toUnits (z : G) : 𝔸ˣ) : 𝔸) * ((R.toUnits (z : G) : 𝔸ˣ) : 𝔸) := by
  rw [← exp_add_of_commute' (Commute.refl _), leviLog, ← add_smul]
  norm_num
  exact R.exp_logGram _

theorem continuous_leviLog : Continuous P.leviLog := by
  have hc : Continuous (R.logGram) := by
    refine continuous_iff_continuousAt.mpr fun g => ?_
    obtain ⟨f, hf, he⟩ := R.exists_logGram_extension g
    have h2 : ContinuousAt (fun h : G => ((R.toUnits h : 𝔸ˣ) : 𝔸)) g :=
      (Units.continuous_val.comp R.isEmbedding.continuous).continuousAt
    exact (hf.continuousAt.comp_of_eq h2 rfl).congr he
  exact (hc.comp continuous_subtype_val).const_smul _

/-- The element `Y = ½ log (z† z)` of `𝔩`. -/
def leviLogLie (z : P.leviSubgroup) : P.leviLie :=
  ⟨P.leviLog z, P.leviLog_mem_leviLie z⟩

/-- The compact factor `k = z exp(-Y)` lies in `K`. -/
theorem mul_leviExp_inv_mem_maximalCompact (z : P.leviSubgroup) :
    ((z * (P.leviExp (P.leviLogLie z))⁻¹ : P.leviSubgroup) : G) ∈ R.maximalCompact := by
  rw [R.mem_maximalCompact_iff_dagger_mul_self]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, P.toUnits_leviExp,
    Units.val_mul, coe_expUnit_inv, leviLogLie]
  rw [R.dagger.apply_mul, involution_apply_exp, R.dagger.linear.map_neg]
  change NormedSpace.exp (-R.dagger (P.leviLog z)) * _ * (_ * NormedSpace.exp (-P.leviLog z)) = 1
  rw [P.dagger_leviLog, mul_assoc, ← mul_assoc (R.dagger _), ← P.exp_leviLog_mul_self,
    ← mul_assoc, ← mul_assoc, ← exp_add_of_commute' (Commute.refl _).neg_left, neg_add_cancel,
    NormedSpace.exp_zero, one_mul, ← exp_add_of_commute' (Commute.refl _).neg_right,
    add_neg_cancel, NormedSpace.exp_zero]

/-- **The `𝔞`-coordinate** `H(z)` of `z ∈ Z_G(A)`: the orthogonal projection onto `𝔞` of
`½ log (z† z)`. -/
def splitCoordAux (z : P.leviSubgroup) : 𝔸 :=
  P.splitProj (P.leviLog z)

theorem splitCoordAux_mem (z : P.leviSubgroup) : P.splitCoordAux z ∈ P.splitPart :=
  P.splitProj_mem _

theorem continuous_splitCoordAux : Continuous P.splitCoordAux :=
  P.splitProj.continuous_of_finiteDimensional.comp P.continuous_leviLog

/-- `exp H(z)` as an element of `Z_G(A)`. -/
def splitExp (z : P.leviSubgroup) : P.leviSubgroup :=
  P.leviExp ⟨P.splitCoordAux z, P.splitPart_le_leviLie (P.splitCoordAux_mem z)⟩

/-- **`z exp(-H(z))` lies in `M`**: for a continuous character `χ`, write
`z exp(-H) = k exp(Y - H)` with `k ∈ K`; then `χ(k)² = 1`, and `Y - H` is a `†`-fixed element of
`𝔩` orthogonal to `𝔞`, hence in `[𝔩, 𝔩]`, where `log |χ ∘ exp|` vanishes. -/
theorem mul_splitExp_inv_mem_zeroLeviSubgroup (z : P.leviSubgroup) :
    ((z * (P.splitExp z)⁻¹ : P.leviSubgroup) : G) ∈ P.zeroLeviSubgroup := by
  refine ⟨(z * (P.splitExp z)⁻¹).2, fun χ hχ => ?_⟩
  let Y := P.leviLogLie z
  let H : P.leviLie := ⟨P.splitCoordAux z, P.splitPart_le_leviLie (P.splitCoordAux_mem z)⟩
  let k := z * (P.leviExp Y)⁻¹
  have hYH : Commute ((Y - H : P.leviLie) : 𝔸) (H : 𝔸) :=
    ((Y.2.2 _ (P.splitCoordAux_mem z)).sub_left (Commute.refl _))
  have he : P.leviExp (Y - H) * P.splitExp z = P.leviExp Y := by
    rw [splitExp, ← P.leviExp_add_of_commute hYH, sub_add_cancel]
  have hdec : z * (P.splitExp z)⁻¹ = k * P.leviExp (Y - H) := by
    simp only [k]
    rw [← he]
    group
  have hX : ((Y - H : P.leviLie) : 𝔸) ∈ P.leviBracket := by
    refine P.mem_leviBracket_of_orthogonal (Y - H).2 ?_ fun H' hH' => ?_
    · change R.dagger (P.leviLog z - P.splitProj (P.leviLog z)) = _
      rw [R.dagger.linear.map_sub]
      change R.dagger (P.leviLog z) - R.dagger (P.splitProj (P.leviLog z)) = _
      rw [P.dagger_leviLog, P.dagger_splitProj]
      rfl
    · exact P.involutionTraceForm_sub_splitProj (P.leviLog z) hH'
  have hlog := charLog_eq_zero_of_mem_leviBracket hχ hX (Y - H).2
  have hk := P.sq_eq_one_of_mem_maximalCompact χ hχ k (P.mul_leviExp_inv_mem_maximalCompact z)
  have h1 : ((χ (P.leviExp (Y - H)) : ℝˣ) : ℝ) ^ 2 = 1 := by
    have habs : |((χ (P.leviExp (Y - H)) : ℝˣ) : ℝ)| = 1 := by
      have h := Real.eq_one_of_pos_of_log_eq_zero (abs_pos.mpr (χ _).ne_zero) hlog
      exact h
    rw [← sq_abs, habs, one_pow]
  have e : (⟨((z * (P.splitExp z)⁻¹ : P.leviSubgroup) : G), (z * (P.splitExp z)⁻¹).2⟩ :
      P.leviSubgroup) = k * P.leviExp (Y - H) := hdec
  rw [e, map_mul, mul_pow, hk, one_mul]
  exact Units.ext (by rw [Units.val_pow_eq_pow_val, h1, Units.val_one])

/-! ## Characters of `Z_G(A)` from eigenspaces of `𝔞` -/

theorem exp_mul_of_mem_eigenspace_mulLeft {H v : 𝔸} {μ : ℝ}
    (hv : v ∈ Module.End.eigenspace (LinearMap.mulLeft ℝ H) μ) :
    NormedSpace.exp H * v = Real.exp μ • v := by
  let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hmul (y : 𝔸) (r : ℝ) : y * algebraMap ℝ 𝔸 r = r • y :=
    (Algebra.commute_algebraMap_right r y).eq.trans (Algebra.smul_def r y).symm
  have hv' : H * v = μ • v := Module.End.mem_eigenspace_iff.mp hv
  have hs : SemiconjBy v (algebraMap ℝ 𝔸 μ) H := by
    change v * algebraMap ℝ 𝔸 μ = H * v
    rw [hmul, hv']
  have he := hs.exp_right
  change v * NormedSpace.exp (algebraMap ℝ 𝔸 μ) = NormedSpace.exp H * v at he
  rw [← NormedSpace.map_exp (algebraMap ℝ 𝔸) (continuous_algebraMap ℝ 𝔸), ← Real.exp_eq_exp_ℝ,
    hmul] at he
  exact he.symm

/-- `Z_G(A)` acting by left multiplication on the `μ`-eigenspace of left multiplication by
`H ∈ 𝔞`, which it preserves since its elements commute with `H`. -/
def eigenspaceAction {H : 𝔸} (hH : H ∈ P.splitPart) (μ : ℝ) :
    P.leviSubgroup →* Module.End ℝ (Module.End.eigenspace (LinearMap.mulLeft ℝ H) μ) where
  toFun z := (LinearMap.mulLeft ℝ ((R.toUnits (z : G) : 𝔸ˣ) : 𝔸)).restrict fun _ hv =>
    mul_mem_eigenspace_mulLeft ((P.toUnits_mem_leviUnits_iff.mpr z.2).2 H hH) hv
  map_one' := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    change ((R.toUnits ((1 : P.leviSubgroup) : G) : 𝔸ˣ) : 𝔸) * v = v
    simp
  map_mul' z w := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    change ((R.toUnits ((z * w : P.leviSubgroup) : G) : 𝔸ˣ) : 𝔸) * v =
      ((R.toUnits (z : G) : 𝔸ˣ) : 𝔸) * (((R.toUnits (w : G) : 𝔸ˣ) : 𝔸) * v)
    simp [mul_assoc]

theorem coe_eigenspaceAction_apply {H : 𝔸} (hH : H ∈ P.splitPart) (μ : ℝ) (z : P.leviSubgroup)
    (v : Module.End.eigenspace (LinearMap.mulLeft ℝ H) μ) :
    ((P.eigenspaceAction hH μ z v : Module.End.eigenspace (LinearMap.mulLeft ℝ H) μ) : 𝔸) =
      ((R.toUnits (z : G) : 𝔸ˣ) : 𝔸) * v :=
  rfl

/-- The character `z ↦ det (z|_V)` of `Z_G(A)` on the `μ`-eigenspace `V` of left
multiplication by `H ∈ 𝔞`. -/
def eigenspaceCharacter {H : 𝔸} (hH : H ∈ P.splitPart) (μ : ℝ) : P.leviSubgroup →* ℝˣ :=
  (LinearMap.det.comp (P.eigenspaceAction hH μ)).toHomUnits

theorem continuous_eigenspaceCharacter {H : 𝔸} (hH : H ∈ P.splitPart) (μ : ℝ) :
    Continuous (P.eigenspaceCharacter hH μ) := by
  let V := Module.End.eigenspace (LinearMap.mulLeft ℝ H) μ
  let b := Module.finBasis ℝ V
  have hdet : Continuous fun z : P.leviSubgroup => LinearMap.det (P.eigenspaceAction hH μ z) := by
    have e : (fun z : P.leviSubgroup => LinearMap.det (P.eigenspaceAction hH μ z)) =
        fun z => (LinearMap.toMatrix b b (P.eigenspaceAction hH μ z)).det := by
      funext z
      rw [LinearMap.det_toMatrix]
    rw [e]
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    simp only [LinearMap.toMatrix_apply]
    have hv : Continuous fun z : P.leviSubgroup => P.eigenspaceAction hH μ z (b j) :=
      continuous_induced_rng.2 (P.isEmbedding_leviSubgroup_val.continuous.mul continuous_const)
    exact ((b.coord i).continuous_of_finiteDimensional).comp hv
  refine Units.continuous_iff.mpr ⟨hdet, ?_⟩
  have e : (fun z : P.leviSubgroup => (((P.eigenspaceCharacter hH μ z)⁻¹ : ℝˣ) : ℝ)) =
      fun z => LinearMap.det (P.eigenspaceAction hH μ z⁻¹) := by
    funext z
    rw [← map_inv]
    rfl
  rw [e]
  exact hdet.comp continuous_inv

theorem eigenspaceAction_leviExp {H : 𝔸} (hH : H ∈ P.splitPart) (μ : ℝ) :
    P.eigenspaceAction hH μ (P.leviExp ⟨H, P.splitPart_le_leviLie hH⟩) = Real.exp μ • 1 := by
  refine LinearMap.ext fun v => Subtype.ext ?_
  change ((R.toUnits (P.leviExp ⟨H, P.splitPart_le_leviLie hH⟩ : G) : 𝔸ˣ) : 𝔸) * v =
    Real.exp μ • (v : 𝔸)
  rw [P.toUnits_leviExp, coe_expUnit]
  exact exp_mul_of_mem_eigenspace_mulLeft v.2

theorem coe_eigenspaceCharacter_leviExp {H : 𝔸} (hH : H ∈ P.splitPart) (μ : ℝ) :
    ((P.eigenspaceCharacter hH μ (P.leviExp ⟨H, P.splitPart_le_leviLie hH⟩) : ℝˣ) : ℝ) =
      Real.exp μ ^ Module.finrank ℝ (Module.End.eigenspace (LinearMap.mulLeft ℝ H) μ) := by
  change LinearMap.det (P.eigenspaceAction hH μ _) = _
  rw [P.eigenspaceAction_leviExp, LinearMap.det_smul, map_one, mul_one]

/-- **`exp 𝔞 ∩ M = 1`**: if `exp H ∈ M` for `H ∈ 𝔞`, then `H = 0`. For `H ≠ 0`, left
multiplication by `H` has an eigenvalue `μ ≠ 0` with eigenspace `V ≠ 0`, and the continuous
character `det (z|_V)` of `Z_G(A)` takes the value `e^{μ dim V} ≠ ±1` at `exp H`. -/
theorem eq_zero_of_leviExp_mem_zeroLeviSubgroup {H : 𝔸} (hH : H ∈ P.splitPart)
    (hm : (P.leviExp ⟨H, P.splitPart_le_leviLie hH⟩ : G) ∈ P.zeroLeviSubgroup) : H = 0 := by
  by_contra hne
  obtain ⟨μ, hμ, hV⟩ : ∃ μ : ℝ, μ ≠ 0 ∧ Module.End.eigenspace (LinearMap.mulLeft ℝ H) μ ≠ ⊥ := by
    by_contra hall
    push Not at hall
    have hle : (⨆ μ : ℝ, Module.End.eigenspace (LinearMap.mulLeft ℝ H) μ) ≤
        Module.End.eigenspace (LinearMap.mulLeft ℝ H) 0 := by
      refine iSup_le fun μ => ?_
      by_cases h : μ = 0
      · rw [h]
      · rw [hall μ h]
        exact bot_le
    rw [iSup_eigenspace_mulLeft_eq_top R (P.dagger_eq H hH)] at hle
    have h1 := Module.End.mem_eigenspace_iff.mp (hle (Submodule.mem_top : (1 : 𝔸) ∈ ⊤))
    apply hne
    simpa using h1
  obtain ⟨_, hχ⟩ := hm
  have h := hχ (P.eigenspaceCharacter hH μ) (P.continuous_eigenspaceCharacter hH μ)
  have h' : ((P.eigenspaceCharacter hH μ (P.leviExp ⟨H, P.splitPart_le_leviLie hH⟩) : ℝˣ) :
      ℝ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val]
    exact (congrArg Units.val h).trans Units.val_one
  have hd : Module.finrank ℝ (Module.End.eigenspace (LinearMap.mulLeft ℝ H) μ) ≠ 0 :=
    fun h0 => hV (Submodule.finrank_eq_zero.mp h0)
  rw [P.coe_eigenspaceCharacter_leviExp, ← pow_mul, ← Real.exp_nat_mul,
    Real.exp_eq_one_iff] at h'
  rcases mul_eq_zero.mp h' with h0 | h0
  · have h2 : Module.finrank ℝ (Module.End.eigenspace (LinearMap.mulLeft ℝ H) μ) * 2 = 0 := by
      exact_mod_cast h0
    omega
  · exact hμ h0

/-! ## The Langlands decomposition `Z_G(A) = M A` -/

/-- `exp H` for `H ∈ 𝔞`, as an element of `Z_G(A)`. -/
def splitPartExp (H : P.splitPart) : P.leviSubgroup :=
  P.leviExp ⟨H, P.splitPart_le_leviLie H.2⟩

theorem coe_splitPartExp (H : P.splitPart) :
    (P.splitPartExp H : G) = R.exp ⟨H, P.splitPart_le H.2⟩ :=
  rfl

theorem splitPartExp_add (H H' : P.splitPart) :
    P.splitPartExp (H + H') = P.splitPartExp H * P.splitPartExp H' :=
  P.leviExp_add_of_commute (X := ⟨H, P.splitPart_le_leviLie H.2⟩)
    (Y := ⟨H', P.splitPart_le_leviLie H'.2⟩) ((P.splitPart_le_leviLie H'.2).2 H H.2).symm

theorem splitPartExp_zero : P.splitPartExp 0 = 1 :=
  P.leviExp_zero

theorem splitPartExp_neg (H : P.splitPart) : P.splitPartExp (-H) = (P.splitPartExp H)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← P.splitPartExp_add, neg_add_cancel, P.splitPartExp_zero])

theorem continuous_splitPartExp : Continuous P.splitPartExp :=
  P.continuous_leviExp.comp (continuous_subtype_val.subtype_mk _)

/-- `exp 𝔞` is central in `Z_G(A)`. -/
theorem commute_splitPartExp (z : P.leviSubgroup) (H : P.splitPart) :
    Commute z (P.splitPartExp H) := by
  show z * P.splitPartExp H = P.splitPartExp H * z
  apply P.leviExp_injective_toUnits
  simp only [Subgroup.coe_mul, map_mul]
  rw [splitPartExp, P.toUnits_leviExp]
  apply Units.ext
  simp only [Units.val_mul, coe_expUnit]
  exact ((P.toUnits_mem_leviUnits_iff.mpr z.2).2 H H.2).exp_right.eq

/-- `exp 𝔞 ∩ M = 1`. -/
theorem eq_zero_of_splitPartExp_mem {H : P.splitPart}
    (h : (P.splitPartExp H : G) ∈ P.zeroLeviSubgroup) : H = 0 :=
  Subtype.ext (P.eq_zero_of_leviExp_mem_zeroLeviSubgroup H.2 h)

/-- **The `𝔞`-coordinate** `H(z) ∈ 𝔞` of `z ∈ Z_G(A)`. -/
def splitCoord (z : P.leviSubgroup) : P.splitPart :=
  ⟨P.splitCoordAux z, P.splitCoordAux_mem z⟩

theorem continuous_splitCoord : Continuous P.splitCoord :=
  P.continuous_splitCoordAux.subtype_mk _

theorem splitExp_eq_splitPartExp (z : P.leviSubgroup) :
    P.splitExp z = P.splitPartExp (P.splitCoord z) :=
  rfl

theorem mul_splitPartExp_inv_mem (z : P.leviSubgroup) :
    ((z * (P.splitPartExp (P.splitCoord z))⁻¹ : P.leviSubgroup) : G) ∈ P.zeroLeviSubgroup :=
  P.mul_splitExp_inv_mem_zeroLeviSubgroup z

/-- **Uniqueness of the decomposition**: `H(m exp H) = H` for `m ∈ M` and `H ∈ 𝔞`. -/
theorem splitCoord_mul_splitPartExp {m : P.leviSubgroup} (hm : (m : G) ∈ P.zeroLeviSubgroup)
    (H : P.splitPart) : P.splitCoord (m * P.splitPartExp H) = H := by
  have h := P.mul_splitPartExp_inv_mem (m * P.splitPartExp H)
  have e : m * P.splitPartExp H * (P.splitPartExp (P.splitCoord (m * P.splitPartExp H)))⁻¹ =
      m * P.splitPartExp (H - P.splitCoord (m * P.splitPartExp H)) := by
    rw [sub_eq_add_neg, P.splitPartExp_add, P.splitPartExp_neg, mul_assoc]
  rw [e] at h
  have h2 := P.zeroLeviSubgroup.mul_mem (P.zeroLeviSubgroup.inv_mem hm) h
  rw [Subgroup.coe_mul, inv_mul_cancel_left] at h2
  exact (sub_eq_zero.mp (P.eq_zero_of_splitPartExp_mem h2)).symm

theorem splitCoord_splitPartExp (H : P.splitPart) : P.splitCoord (P.splitPartExp H) = H := by
  simpa using P.splitCoord_mul_splitPartExp (m := 1) P.zeroLeviSubgroup.one_mem H

theorem splitCoord_of_mem {m : P.leviSubgroup} (hm : (m : G) ∈ P.zeroLeviSubgroup) :
    P.splitCoord m = 0 := by
  simpa [P.splitPartExp_zero] using P.splitCoord_mul_splitPartExp hm 0

/-- `H(z w) = H(z) + H(w)`. -/
theorem splitCoord_mul (z w : P.leviSubgroup) :
    P.splitCoord (z * w) = P.splitCoord z + P.splitCoord w := by
  let a := P.splitPartExp (P.splitCoord z)
  let b := P.splitPartExp (P.splitCoord w)
  have hm : ((z * a⁻¹ * (w * b⁻¹) : P.leviSubgroup) : G) ∈ P.zeroLeviSubgroup :=
    P.zeroLeviSubgroup.mul_mem (P.mul_splitPartExp_inv_mem z) (P.mul_splitPartExp_inv_mem w)
  have hc : (w * b⁻¹) * a = a * (w * b⁻¹) := (P.commute_splitPartExp (w * b⁻¹) _).eq
  have e : z * w = z * a⁻¹ * (w * b⁻¹) * P.splitPartExp (P.splitCoord z + P.splitCoord w) := by
    rw [P.splitPartExp_add]
    calc
      z * w = z * a⁻¹ * (a * (w * b⁻¹)) * b := by group
      _ = z * a⁻¹ * ((w * b⁻¹) * a) * b := by rw [hc]
      _ = z * a⁻¹ * (w * b⁻¹) * (a * b) := by group
  rw [e]
  exact P.splitCoord_mul_splitPartExp hm _

/-- **The `M`-component** `z ↦ z exp(-H(z))` of `Z_G(A) = M A`, a homomorphism `Z_G(A) → M`. -/
def zeroLeviPart : P.leviSubgroup →* P.zeroLeviSubgroup where
  toFun z := ⟨((z * (P.splitPartExp (P.splitCoord z))⁻¹ : P.leviSubgroup) : G),
    P.mul_splitPartExp_inv_mem z⟩
  map_one' := by
    apply Subtype.ext
    have h : P.splitCoord 1 = 0 := P.splitCoord_of_mem P.zeroLeviSubgroup.one_mem
    show ((1 * (P.splitPartExp (P.splitCoord 1))⁻¹ : P.leviSubgroup) : G) = 1
    rw [h, P.splitPartExp_zero, inv_one, mul_one]
    rfl
  map_mul' z w := by
    apply Subtype.ext
    let a := P.splitPartExp (P.splitCoord z)
    let b := P.splitPartExp (P.splitCoord w)
    have hc : (w * b⁻¹) * a = a * (w * b⁻¹) := (P.commute_splitPartExp (w * b⁻¹) _).eq
    have key : z * w * (P.splitPartExp (P.splitCoord (z * w)))⁻¹ = z * a⁻¹ * (w * b⁻¹) := by
      rw [P.splitCoord_mul, P.splitPartExp_add]
      calc
        z * w * (a * b)⁻¹ = z * a⁻¹ * (a * (w * b⁻¹)) * a⁻¹ := by group
        _ = z * a⁻¹ * ((w * b⁻¹) * a) * a⁻¹ := by rw [hc]
        _ = z * a⁻¹ * (w * b⁻¹) := by group
    exact congrArg (fun x : P.leviSubgroup => (x : G)) key

theorem coe_zeroLeviPart (z : P.leviSubgroup) :
    (P.zeroLeviPart z : G) = ((z * (P.splitPartExp (P.splitCoord z))⁻¹ : P.leviSubgroup) : G) :=
  rfl

theorem continuous_zeroLeviPart : Continuous P.zeroLeviPart :=
  (continuous_subtype_val.comp (continuous_id.mul
    (P.continuous_splitPartExp.comp P.continuous_splitCoord).inv)).subtype_mk _

/-- **`z = m exp H(z)`** with `m` the `M`-component. -/
theorem zeroLeviPart_mul_splitPartExp (z : P.leviSubgroup) :
    (P.zeroLeviPart z : G) * (P.splitPartExp (P.splitCoord z) : G) = z := by
  rw [coe_zeroLeviPart, ← Subgroup.coe_mul, inv_mul_cancel_right]

theorem zeroLeviPart_mul_splitPartExp_of_mem {m : P.leviSubgroup}
    (hm : (m : G) ∈ P.zeroLeviSubgroup) (H : P.splitPart) :
    (P.zeroLeviPart (m * P.splitPartExp H) : G) = m := by
  rw [coe_zeroLeviPart, P.splitCoord_mul_splitPartExp hm, mul_inv_cancel_right]

end ParabolicPair

end Langlands.RealReductive
