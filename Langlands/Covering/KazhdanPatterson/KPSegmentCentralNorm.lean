import Langlands.Covering.KazhdanPatterson.KPCoveredLeviScalarNorms
import Langlands.Covering.KazhdanPatterson.KPSegmentCasselmanReduction
import Langlands.Covering.KazhdanPatterson.OrderedLeviAssembly
import Langlands.Representation.Parabolic.LeviCenterRestriction

/-! # Mean determinant exponent of a covered segment cosocle -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant scalar)
open NormalizedTwoCocycle.Extension (inl projection projection_surjective)
open scoped BigOperators

attribute [local instance] trivialCoefficientAction

universe u v

private theorem sum_index_fin (m : ℕ) :
    (∑ i : Fin m, (i.val : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_succ]
    ring

namespace KPSegment

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type u} [CommGroup A]
  {G : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) A}
  {D : ∀ s : ℕ, LocalSplitData (projection (G s))} {ε : FaithfulCoefficientCharacter A}
  (Δ : KPSegment.{u, u, v} G D ε)

/-- The mean of the real determinant exponents of the members of the segment,
relative to its given base representation. -/
def averageExponent : ℝ :=
  Δ.exponent * ((Δ.start : ℝ) + ((Δ.length : ℝ) - 1) / 2)

theorem sum_memberExponent_sub (t : ℝ) :
    (∑ i : Fin Δ.length, (Δ.exponent * ((Δ.start : ℝ) + i.val) - t)) =
      (Δ.length : ℝ) * (Δ.averageExponent - t) := by
  calc
    _ = ∑ i : Fin Δ.length,
        ((Δ.exponent * (Δ.start : ℝ) - t) + Δ.exponent * i.val) :=
      Finset.sum_congr rfl fun _ _ => by ring
    _ = (Δ.length : ℝ) * (Δ.exponent * (Δ.start : ℝ) - t) +
        Δ.exponent * ∑ i : Fin Δ.length, (i.val : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
      ring
    _ = _ := by rw [sum_index_fin, averageExponent]; ring

theorem averageExponent_terminal_sub (q : ℕ) (hq : q < Δ.length) :
    (Δ.terminal q hq).averageExponent - Δ.averageExponent = Δ.exponent * (q : ℝ) / 2 := by
  simp only [averageExponent, terminal, Int.cast_add, Int.cast_natCast, Nat.cast_sub hq.le]
  ring

end KPSegment

section Norm

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type u} [CommGroup A] {r : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) A)

local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

/-- A lift of the `e`-th power of a scalar matrix has determinant norm power
`|a|^(re s)` under the real twist with exponent `s`. -/
theorem norm_kpRealPowerCharacter_of_projection_scalar_power (e : ℕ) (s : ℝ)
    {x : σ.Extension} {a : Fˣ} (hx : projection σ x = scalar a ^ e) :
    ‖(kpRealPowerCharacter (projection σ) s x : ℂ)‖ =
      (absF) (a : F) ^ ((r : ℝ) * (e : ℝ) * s) := by
  rw [coe_kpRealPowerCharacter, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg ((absF).nonneg _) _), hx]
  simp only [map_pow, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin,
    Units.val_pow_eq_pow_val]
  rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul ((absF).nonneg _)]
  push_cast
  rfl

/-- Unitarity after the determinant twist determines the modulus of the
original scalar action on each central lift of a scalar power. -/
theorem exists_scalar_norm_of_unitary_realPowerTwist
    (D : LocalSplitData (projection σ)) {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ σ.Extension V) (t : ℝ)
    (c : @UnitaryCentralCharacter σ.Extension V _ D.topology _ _
      (Langlands.twist (kpRealPowerCharacter (projection σ) t) ρ))
    (e : ℕ) (z : Subgroup.center σ.Extension) {a : Fˣ}
    (hz : projection σ z.val = scalar a ^ e) :
    ∃ lam : ℂ, ‖lam‖ = (absF) (a : F) ^ (-(r : ℝ) * (e : ℝ) * t) ∧
      ∀ x : V, ρ z.val x = lam • x := by
  let : TopologicalSpace σ.Extension := D.topology
  let ν := kpRealPowerCharacter (projection σ) t
  refine ⟨(ν z.val : ℂ)⁻¹ * c.character z, ?_, ?_⟩
  · rw [norm_mul, norm_inv, c.norm_eq_one, mul_one]
    change ‖(kpRealPowerCharacter (projection σ) t z.val : ℂ)‖⁻¹ = _
    rw [norm_kpRealPowerCharacter_of_projection_scalar_power σ e t hz,
      ← Real.rpow_neg ((absF).nonneg _)]
    congr 1
    ring
  · intro x
    have h := c.acts z x
    change (ν z.val : ℂ) • ρ z.val x = (c.character z : ℂ) • x at h
    calc
      _ = (ν z.val : ℂ)⁻¹ • ((ν z.val : ℂ) • ρ z.val x) := by
        rw [smul_smul, inv_mul_cancel₀ (ν z.val).ne_zero, one_smul]
      _ = _ := by rw [h, smul_smul]

/-- Twisting by a character multiplies a scalar action by the value of the
character. -/
theorem twist_scalar_action {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (ν : G →* ℂˣ) (x : G) (lam₀ : ℂ)
    (h : ∀ w, ρ x w = lam₀ • w) (w : V) :
    Langlands.twist ν ρ x w = ((ν x : ℂ) * lam₀) • w := by
  change (ν x : ℂ) • ρ x w = _
  rw [h, smul_smul]

/-- A real determinant twist multiplies a scalar action by the value of the
twisting character. -/
theorem kpRealPowerTwist_scalar_action (D : LocalSplitData (projection σ))
    (ε : FaithfulCoefficientCharacter A)
    (π : letI := D.topology; GenuineSmoothRep.{u, u, v} (inl σ) ε) (s : ℝ)
    (x : σ.Extension) (lam₀ : ℂ)
    (h : letI := D.topology; ∀ w : π.obj, π.obj.representation x w = lam₀ • w) :
    letI := D.topology
    ∀ w : ((kpRealPowerTwist (inl σ) (projection σ) D.continuous_projection
        (NormalizedTwoCocycle.Extension.projection_inl σ) ε s).obj π).obj,
      ((kpRealPowerTwist (inl σ) (projection σ) D.continuous_projection
        (NormalizedTwoCocycle.Extension.projection_inl σ) ε s).obj π).obj.representation x w =
        ((kpRealPowerCharacter (projection σ) s x : ℂ) * lam₀) • w := by
  let : TopologicalSpace σ.Extension := D.topology
  intro w
  rw [kpRealPowerTwist_obj_representation]
  exact twist_scalar_action π.obj.representation _ x lam₀ h w

/-- If a twist by a character has a unitary central character, then the
twisting character times the original central character has norm one. -/
theorem norm_mul_centralCharacter_of_unitary_twist {G : Type*} [Group G] [TopologicalSpace G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (ρ : Representation ℂ G V) (ν : G →* ℂˣ) (c : UnitaryCentralCharacter (Langlands.twist ν ρ))
    (ω : Subgroup.center G →* ℂˣ) (hω : ∀ (z : Subgroup.center G) (v : V), ρ z v = (ω z : ℂ) • v)
    (z : Subgroup.center G) : ‖(ν z : ℂ) * (ω z : ℂ)‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h : ((ν z : ℂ) * (ω z : ℂ)) • v = (c.character z : ℂ) • v := by
    rw [← smul_smul, ← hω z v]
    exact c.acts z v
  rw [smul_left_injective ℂ hv h]
  exact c.norm_eq_one z

private theorem abs_uniformizer_bounds :
    0 < (absF) ((LocalFieldData.ofInstances F).uniformizerUnit : F) ∧
      (absF) ((LocalFieldData.ofInstances F).uniformizerUnit : F) < 1 := by
  let T := LocalFieldData.ofInstances F
  let ϖ := T.uniformizerUnit
  have ho : FML.ord F (ϖ : F) = 1 := by
    rw [FML.ord_of_ne_zero F ϖ.ne_zero]
    change (T.ord (ϖ : F) : WithTop ℤ) = 1
    exact_mod_cast Langlands.LocalFactor.LocalAbelian.uniformizerUnit_ord T
  rw [LocalField.residueNormalizedAbsoluteValue_of_ord_one F ho]
  have hq : (1 : ℝ) < (LocalField.residueCardinality F : ℝ) := by
    exact_mod_cast LocalField.residueCardinality_gt_one F
  exact ⟨inv_pos.mpr (lt_trans zero_lt_one hq), inv_lt_one_of_one_lt₀ hq⟩

/-- The first-block ray of an ordered two-block Levi has determinant
the uniformizer to the product of the first size and the cover exponent. -/
theorem determinant_kpLeviPrefixUniformizerPower_ofPair {n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (l k : ℕ) (hl : 0 < l) (hk : 0 < k) (h : l + k = r) :
    determinant (projection σ (kpLeviPrefixUniformizerPower σ (BlockShape.ofPair l k hl hk h) 1).val) =
      (LocalFieldData.ofInstances F).uniformizerUnit ^ (l * n) := by
  let B := BlockShape.ofPair l k hl hk h
  let ϖ := (LocalFieldData.ofInstances F).uniformizerUnit
  let m := kpPrefixUniformizerBlocks (F := F) B 1
  rw [← leviEmbedding_coveredLeviBlockProjection,
    coveredLeviBlockProjection_kpLeviPrefixUniformizerPower]
  change determinant (B.leviEmbedding F (m ^ n)) = ϖ ^ (l * n)
  rw [map_pow, map_pow, pow_mul]
  congr 1
  rw [determinant_leviEmbedding_eq_prod B]
  have hlen : 0 < B.length := by change 0 < 2; omega
  rw [Finset.prod_eq_single (⟨0, hlen⟩ : Fin B.length)]
  · change Matrix.GeneralLinearGroup.det
      (Matrix.GeneralLinearGroup.scalar (Fin (B.size ⟨0, hlen⟩)) (if (0 : ℕ) < 1 then ϖ else 1)) =
        ϖ ^ l
    rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
    simp only [zero_lt_one, ↓reduceIte]
    rfl
  · intro i _ hi
    have hi' : ¬ i.val < 1 := fun h => hi (Fin.ext (Nat.lt_one_iff.mp h))
    change Matrix.GeneralLinearGroup.det
      (Matrix.GeneralLinearGroup.scalar (Fin (B.size i)) (if i.val < 1 then ϖ else 1)) = 1
    simp only [hi', ↓reduceIte, map_one]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Norm

section Segment

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s : ℕ, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

variable {Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε}
  {ω : Subgroup.center (((K Δ.degree).pointwiseMul (determinantTwist H c))).Extension →* ℂˣ}
  {L : letI := (D Δ.degree).topology
    GenuineSmoothRep.{u, u, u} (inl ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε}

/-- If the base representation is unitarized by the twist `t`, then the
norm of the head's central character on a scalar power is determined by
the mean member exponent and `t`. -/
theorem IsKPSegmentHead.norm_centralCharacter_eq_rpow
    (hL : IsKPSegmentHead hn hA K H c D ε Δ ω L) (t : ℝ)
    (cbase : letI := (D Δ.rank).topology
      UnitaryCentralCharacter (Langlands.twist (kpRealPowerCharacter (projection (((K Δ.rank).pointwiseMul (determinantTwist H c)))) t)
        Δ.base.obj.representation))
    (z : Subgroup.center (((K Δ.degree).pointwiseMul (determinantTwist H c))).Extension) {a : Fˣ}
    (hz : projection (((K Δ.degree).pointwiseMul (determinantTwist H c))) z.val = scalar a ^ n) :
    ‖(ω z : ℂ)‖ = (absF) (a : F) ^
      ((Δ.degree : ℝ) * (n : ℝ) * (Δ.averageExponent - t)) := by
  let : TopologicalSpace (((K Δ.degree).pointwiseMul (determinantTwist H c))).Extension := (D Δ.degree).topology
  let : TopologicalSpace (((K Δ.rank).pointwiseMul (determinantTwist H c))).Extension := (D Δ.rank).topology
  let σ := ((K Δ.degree).pointwiseMul (determinantTwist H c))
  let B := Δ.shape
  obtain ⟨m, τ, hτ, _⟩ := hL
  let zB : Subgroup.center (leviPreimage B σ) :=
    ⟨⟨z.val, center_le_leviPreimage B σ z.property⟩, Subgroup.mem_center_iff.mpr fun x =>
      Subtype.ext (Subgroup.mem_center_iff.mp z.property x.val)⟩
  have hzp : coveredLeviBlockProjection B σ zB.val = (fun _ => scalar a) ^ n := by
    apply B.leviEmbedding_injective F
    rw [leviEmbedding_coveredLeviBlockProjection, map_pow, B.leviEmbedding_diagonalScalar]
    exact hz
  have ha : 0 < (absF) (a : F) := (absF).pos a.ne_zero
  let b (i : Fin B.length) :=
    (absF) (a : F) ^ ((Δ.rank : ℝ) * (n : ℝ) * (Δ.exponent * ((Δ.start : ℝ) + i.val) - t))
  have hexT : ∃ t : ℂ, ‖t‖ = ∏ i, b i ∧
      ∀ v : τ.obj, τ.obj.representation zB.val v = t • v := by
    refine IsGenuineMetaplecticTensorProduct.scalar_norm_of_blockScalarPower
      B n σ hn (D Δ.degree) ε (fun i => K (B.size i)) H c m hA
      (fun i => D (B.size i)) Δ.length_pos Δ.factors ω τ hτ zB (fun _ => a)
      (fun i => congrFun hzp i) b ?_
    intro i x hx
    let ξ := ((K Δ.rank).pointwiseMul (determinantTwist H c))
    let x' : ξ.Extension := x
    have hx' : projection ξ x' = scalar a ^ n := hx
    let z' : Subgroup.center ξ.Extension :=
      ⟨x', mem_center_of_projection_eq_scalar_power ξ n hA hx'⟩
    have cbase' : @UnitaryCentralCharacter ξ.Extension Δ.base.obj _ (D Δ.rank).topology _ _
        (Langlands.twist (kpRealPowerCharacter (projection ξ) t) Δ.base.obj.representation) :=
      cbase
    have hex := exists_scalar_norm_of_unitary_realPowerTwist ξ (D Δ.rank)
      Δ.base.obj.representation t cbase' n z' hx'
    let lam₀ := hex.choose
    have hnorm : ‖lam₀‖ = _ := hex.choose_spec.1
    have hact := hex.choose_spec.2
    let s := Δ.exponent * ((Δ.start : ℝ) + i.val)
    let ν := kpRealPowerCharacter (projection ξ) s
    refine ⟨(ν x' : ℂ) * lam₀, ?_, ?_⟩
    · rw [norm_mul]
      change ‖(kpRealPowerCharacter (projection ξ) s x' : ℂ)‖ * ‖lam₀‖ = b i
      rw [norm_kpRealPowerCharacter_of_projection_scalar_power ξ n s hx',
        hnorm, ← Real.rpow_add ha]
      change (absF) (a : F) ^ _ = (absF) (a : F) ^ _
      congr 1
      dsimp [s]
      ring
    · exact kpRealPowerTwist_scalar_action ξ (D Δ.rank) ε Δ.base s x' lam₀ hact
  let lam := hexT.choose
  have hlamnorm := hexT.choose_spec.1
  have hlam := hexT.choose_spec.2
  let : Representation.IsIrreducible τ.obj.representation := hτ.1
  let : Nontrivial τ.obj :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (leviPreimage B σ)) τ.obj.representation.asModule
  have hne := exists_ne (0 : τ.obj)
  let v := hne.choose
  have hv : v ≠ 0 := hne.choose_spec
  have heq : (ω z : ℂ) = lam := smul_left_injective ℂ hv ((hτ.2.1 z v).symm.trans (hlam v))
  rw [heq, hlamnorm]
  have hs := Real.rpow_sum_of_pos ha
    (fun i : Fin Δ.length =>
      (Δ.rank : ℝ) * (n : ℝ) * (Δ.exponent * ((Δ.start : ℝ) + i.val) - t)) Finset.univ
  change (∏ i : Fin Δ.length, (absF) (a : F) ^
      ((Δ.rank : ℝ) * (n : ℝ) * (Δ.exponent * ((Δ.start : ℝ) + i.val) - t))) = _
  rw [← hs, ← Finset.mul_sum, Δ.sum_memberExponent_sub]
  congr 1
  rw [KPSegment.degree, Nat.cast_mul]
  ring

/-- The real twist that makes the actual head central character unitary is
the base unitarizing twist minus the mean segment exponent. -/
theorem IsKPSegmentHead.unitary_twist_exponent_eq
    (hL : IsKPSegmentHead hn hA K H c D ε Δ ω L) (t s : ℝ)
    (cbase : letI := (D Δ.rank).topology
      UnitaryCentralCharacter (Langlands.twist (kpRealPowerCharacter (projection (((K Δ.rank).pointwiseMul (determinantTwist H c)))) t)
        Δ.base.obj.representation))
    (chead : letI := (D Δ.degree).topology
      UnitaryCentralCharacter (Langlands.twist (kpRealPowerCharacter (projection (((K Δ.degree).pointwiseMul (determinantTwist H c)))) s)
        L.obj.representation)) :
    s = t - Δ.averageExponent := by
  let : TopologicalSpace (((K Δ.degree).pointwiseMul (determinantTwist H c))).Extension := (D Δ.degree).topology
  let σ := ((K Δ.degree).pointwiseMul (determinantTwist H c))
  let ϖ := (LocalFieldData.ofInstances F).uniformizerUnit
  have hsx := projection_surjective σ (scalar ϖ ^ n)
  let x := hsx.choose
  have hx : projection σ x = scalar ϖ ^ n := hsx.choose_spec
  let z : Subgroup.center σ.Extension :=
    ⟨x, mem_center_of_projection_eq_scalar_power σ n hA hx⟩
  have hact := IsKPSegmentHead.hasCentralCharacter hn hA K H c D ε hL
  have hnormω := IsKPSegmentHead.norm_centralCharacter_eq_rpow hn hA K H c D ε hL t cbase z hx
  obtain ⟨m, τ, hτ, hirr, _⟩ := hL
  let : Representation.IsIrreducible L.obj.representation := hirr
  let : Nontrivial L.obj :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ σ.Extension) L.obj.representation.asModule
  have hnorm := norm_mul_centralCharacter_of_unitary_twist L.obj.representation
    (kpRealPowerCharacter (projection σ) s) chead ω hact z
  rw [norm_mul, norm_kpRealPowerCharacter_of_projection_scalar_power σ n s hx, hnormω] at hnorm
  obtain ⟨hϖpos, hϖlt⟩ := abs_uniformizer_bounds (F := F)
  rw [← Real.rpow_add hϖpos, ← Real.rpow_zero ((absF) (ϖ : F)),
    Real.rpow_right_inj hϖpos hϖlt.ne] at hnorm
  have hr : (Δ.degree : ℝ) ≠ 0 := by exact_mod_cast Δ.degree_pos.ne'
  have hnR : (n : ℝ) ≠ 0 := by
    have hn0 : n ≠ 0 := by rintro rfl; exact hn (by simp)
    exact_mod_cast hn0
  have he : (Δ.degree : ℝ) * (n : ℝ) * (s + (Δ.averageExponent - t)) = 0 := by
    linear_combination hnorm
  have he' := (mul_eq_zero.mp he).resolve_left (mul_ne_zero hr hnR)
  linarith

include hn in
/-- The strict inequality for the terminal block, expressed by the norm
of its scalar action after the ambient real twist. -/
theorem terminalBlock_norm_lt_one (q : ℕ) (hq : 0 < q) (hqm : q < Δ.length)
    (hstep : 0 < Δ.exponent) (t s : ℝ) (hs : s = t - Δ.averageExponent) :
    (absF) ((LocalFieldData.ofInstances F).uniformizerUnit : F) ^
      (((Δ.terminal q hqm).degree : ℝ) * (n : ℝ) *
        (s + ((Δ.terminal q hqm).averageExponent - t))) < 1 := by
  obtain ⟨hϖpos, hϖlt⟩ := abs_uniformizer_bounds (F := F)
  have hnn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simp))
  apply Real.rpow_lt_one hϖpos.le hϖlt
  rw [hs, show t - Δ.averageExponent + ((Δ.terminal q hqm).averageExponent - t) =
    (Δ.terminal q hqm).averageExponent - Δ.averageExponent by ring,
    Δ.averageExponent_terminal_sub]
  exact mul_pos (mul_pos (by exact_mod_cast (Δ.terminal q hqm).degree_pos)
    (by exact_mod_cast hnn)) (div_pos (mul_pos hstep (by exact_mod_cast hq)) (by norm_num))

/-- In the ordered tensor of the terminal and initial heads, the first-block
central ray has strict spectrum after the unitarizing twist of the full
segment. -/
theorem strictLocalSpectrum_twist_terminalSplitTensor
    (q : ℕ) (hq : 0 < q) (hqm : q < Δ.length) (hstep : 0 < Δ.exponent)
    (t s : ℝ) (hs : s = t - Δ.averageExponent)
    (cbase : letI := (D Δ.rank).topology
      UnitaryCentralCharacter (Langlands.twist (kpRealPowerCharacter (projection (((K Δ.rank).pointwiseMul (determinantTwist H c)))) t)
        Δ.base.obj.representation))
    (ω₁ : Subgroup.center (((K (Δ.terminal q hqm).degree).pointwiseMul (determinantTwist H c))).Extension →* ℂˣ)
    (ω₂ : Subgroup.center (((K (Δ.initial q hq).degree).pointwiseMul (determinantTwist H c))).Extension →* ℂˣ)
    (L₁ : letI := (D (Δ.terminal q hqm).degree).topology
      GenuineSmoothRep.{u, u, u}
        (inl ((K (Δ.terminal q hqm).degree).pointwiseMul (determinantTwist H c))) ε)
    (L₂ : letI := (D (Δ.initial q hq).degree).topology
      GenuineSmoothRep.{u, u, u}
        (inl ((K (Δ.initial q hq).degree).pointwiseMul (determinantTwist H c))) ε)
    (hL₁ : IsKPSegmentHead hn hA K H c D ε (Δ.terminal q hqm) ω₁ L₁)
    (hL₂ : IsKPSegmentHead hn hA K H c D ε (Δ.initial q hq) ω₂ L₂) :
    letI := (D Δ.degree).topology
    let B := Δ.terminalSplitShape q hq hqm
    let σ := ((K Δ.degree).pointwiseMul (determinantTwist H c))
    ∀ (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c) σ
        (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
      (τ : KPGenuineLeviSmoothRep.{u, u} σ (D Δ.degree).topology ε B),
      IsGenuineMetaplecticTensorProduct B n σ hn (D Δ.degree) ε
        (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) Nat.zero_lt_two
        (blockPairFamily (T := fun k => KPGenuineSmoothRep.{u, u} (((K k).pointwiseMul (determinantTwist H c))) (D k).topology ε)
          (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
          ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm)) L₁ L₂)
        ω τ →
      HasStrictLocalSpectrum ((Langlands.twist ((kpRealPowerCharacter (projection σ) s).comp
        (leviPreimage B σ).subtype) τ.obj.representation) (kpLeviPrefixUniformizerPower σ B 1)) := by
  let σ := ((K Δ.degree).pointwiseMul (determinantTwist H c))
  let B := Δ.terminalSplitShape q hq hqm
  let : TopologicalSpace σ.Extension := (D Δ.degree).topology
  let B₁ := Δ.terminal q hqm
  let B₂ := Δ.initial q hq
  let : TopologicalSpace (((K B₁.degree).pointwiseMul (determinantTwist H c))).Extension := (D B₁.degree).topology
  let : TopologicalSpace (((K B₂.degree).pointwiseMul (determinantTwist H c))).Extension := (D B₂.degree).topology
  let family := blockPairFamily
    (T := fun k => KPGenuineSmoothRep.{u, u} (((K k).pointwiseMul (determinantTwist H c))) (D k).topology ε)
    B₁.degree_pos B₂.degree_pos
    ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm)) L₁ L₂
  change ∀ (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c) σ
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
    (τ : KPGenuineLeviSmoothRep.{u, u} σ (D Δ.degree).topology ε B),
    IsGenuineMetaplecticTensorProduct B n σ hn (D Δ.degree) ε
      (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) Nat.zero_lt_two family ω τ →
    HasStrictLocalSpectrum ((Langlands.twist ((kpRealPowerCharacter (projection σ) s).comp
      (leviPreimage B σ).subtype) τ.obj.representation) (kpLeviPrefixUniformizerPower σ B 1))
  intro m τ hτ
  let ϖ := (LocalFieldData.ofInstances F).uniformizerUnit
  let b₀ := (absF) (ϖ : F)
  let b₁ := b₀ ^ ((B₁.degree : ℝ) * (n : ℝ) * (B₁.averageExponent - t))
  let a (i : Fin B.length) := if i.val < 1 then ϖ else 1
  let b (i : Fin B.length) := if i.val < 1 then b₁ else 1
  let z : Subgroup.center (leviPreimage B σ) :=
    ⟨kpLeviPrefixUniformizerPower σ B 1, kpLeviPrefixUniformizerPower_mem_center σ B 1⟩
  have hz (i : Fin B.length) : coveredLeviBlockProjection B σ z.val i = scalar (a i) ^ n := by
    change (coveredLeviBlockProjection B σ (kpLeviPrefixUniformizerPower σ B 1)) i = _
    rw [coveredLeviBlockProjection_kpLeviPrefixUniformizerPower]
    rfl
  have hexT : ∃ t : ℂ, ‖t‖ = ∏ i, b i ∧
      ∀ v : τ.obj, τ.obj.representation z.val v = t • v := by
    refine IsGenuineMetaplecticTensorProduct.scalar_norm_of_blockScalarPower
      B n σ hn (D Δ.degree) ε (fun i => K (B.size i)) H c m hA
      (fun i => D (B.size i)) Nat.zero_lt_two family ω τ hτ z a hz b ?_
    intro i x hx
    fin_cases i
    · let z₁ : Subgroup.center (((K B₁.degree).pointwiseMul (determinantTwist H c))).Extension :=
        ⟨x, mem_center_of_projection_eq_scalar_power (((K B₁.degree).pointwiseMul (determinantTwist H c))) n hA hx⟩
      refine ⟨(ω₁ z₁ : ℂ), ?_, ?_⟩
      · exact IsKPSegmentHead.norm_centralCharacter_eq_rpow hn hA K H c D ε hL₁ t cbase z₁ hx
      · exact IsKPSegmentHead.hasCentralCharacter hn hA K H c D ε hL₁ z₁
    · let z₂ : Subgroup.center (((K B₂.degree).pointwiseMul (determinantTwist H c))).Extension :=
        ⟨x, mem_center_of_projection_eq_scalar_power (((K B₂.degree).pointwiseMul (determinantTwist H c))) n hA hx⟩
      refine ⟨(ω₂ z₂ : ℂ), ?_, ?_⟩
      · have hk := IsKPSegmentHead.norm_centralCharacter_eq_rpow hn hA K H c D ε
          hL₂ t cbase z₂ hx
        change ‖(ω₂ z₂ : ℂ)‖ = 1
        simpa [a] using hk
      · exact IsKPSegmentHead.hasCentralCharacter hn hA K H c D ε hL₂ z₂
  let lam := hexT.choose
  have hlamnorm := hexT.choose_spec.1
  have hlam := hexT.choose_spec.2
  have hnormlam : ‖lam‖ = b₁ := by
    change ‖lam‖ = ∏ i : Fin 2, b i at hlamnorm
    rw [hlamnorm, Fin.prod_univ_two]
    simp
  let ν := kpRealPowerCharacter (projection σ) s
  have hd := determinant_kpLeviPrefixUniformizerPower_ofPair σ B₁.degree B₂.degree
    B₁.degree_pos B₂.degree_pos ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm))
  have hν : ‖(ν z.val.val : ℂ)‖ = b₀ ^ ((B₁.degree : ℝ) * (n : ℝ) * s) := by
    rw [coe_kpRealPowerCharacter, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.rpow_nonneg ((absF).nonneg _) _)]
    change ((absF) (determinant (projection σ (kpLeviPrefixUniformizerPower σ
      (BlockShape.ofPair B₁.degree B₂.degree B₁.degree_pos B₂.degree_pos
        ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm))) 1).val) : F)) ^ s = _
    rw [hd, Units.val_pow_eq_pow_val, map_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul ((absF).nonneg _)]
    push_cast
    rfl
  apply hasStrictLocalSpectrum_of_scalar ((ν z.val.val : ℂ) * lam)
  · rw [norm_mul, hν, hnormlam]
    have hϖpos : 0 < b₀ := (abs_uniformizer_bounds (F := F)).1
    change b₀ ^ ((B₁.degree : ℝ) * (n : ℝ) * s) *
      b₀ ^ ((B₁.degree : ℝ) * (n : ℝ) * (B₁.averageExponent - t)) < 1
    rw [← Real.rpow_add hϖpos, ← mul_add]
    exact terminalBlock_norm_lt_one hn K H c D ε q hq hqm hstep t s hs
  · exact twist_scalar_action τ.obj.representation _ z.val lam hlam

end Segment

end Langlands.KazhdanPatterson
