import Langlands.Endoscopy.GenericIntertwining.BlockJacquet
import Langlands.Representation.RankinSelberg.TwoBlockJacquetConvergenceProof
import Langlands.Representation.Classification.SupercuspidalDerivativesProof
import Langlands.Representation.Classification.Tempered
import Langlands.Representation.NormalizedIntertwining.UnnormalizedRepresentation
import Langlands.Representation.NormalizedIntertwining.UnnormalizedDecay
import Langlands.Representation.RankinSelberg.UnramifiedPairTorusCoefficient
import Langlands.BaseChange.CyclicInductionPadicCompositeUnitMatching

/-!
# Growth of Levi Whittaker functionals on block tensors

A Whittaker functional on the untwisted tensor product of irreducible tempered blocks grows
at most polynomially in the norms of the blocks. See the paired Markdown.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.BlockModels

open GeneralLinear NormalizedIntertwining NormalizedIntertwining.Unnormalized
open HarmonicAnalysis Whittaker RankinSelberg.TwoBlockConvergence

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

section Norm

/-- The residue-normalized `GL` norm `max(|g_ij|, |(g⁻¹)_ij|)` in any rank. -/
def blockNorm {d : ℕ} [NeZero d] (g : GeneralLinear d F.Carrier) : ℝ :=
  let := (LocalField.residueNormalizedAbsoluteValue F.Carrier).toNormedField
  HarishChandraSchwartz.glNorm g

theorem one_le_blockNorm {d : ℕ} [NeZero d] (g : GeneralLinear d F.Carrier) : 1 ≤ blockNorm F g := by
  let := (LocalField.residueNormalizedAbsoluteValue F.Carrier).toNormedField
  let : IsUltrametricDist F.Carrier :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      (LocalField.residueNormalizedAbsoluteValue_add_le_max F.Carrier)
  exact HarishChandraSchwartz.one_le_glNorm g

/-- The canonical uniformizer has residue-normalized absolute value `q⁻¹`. -/
theorem residueAbs_uniformizerUnit :
    LocalField.residueNormalizedAbsoluteValue F.Carrier
      ((LocalFactor.PadicAbelian.uniformizerUnit F.canonicalTopologicalData : F.Carrierˣ) :
        F.Carrier) = (LocalField.residueCardinality F.Carrier : ℝ)⁻¹ := by
  have h := RankinSelberg.UnramifiedPairTorus.valuation_eq_of_isUniformizingElement (ValuativeRel.valuation F.Carrier)
    (PositiveSpherical.isUniformizingElement_of_ord_eq_one (ord_uniformizerUnit F))
    (uniformizerUnit_isUniformizingElement F)
  rw [Jacquet.residueNormalizedAbsoluteValue_eq_of_valuation_eq h]
  change LocalField.residueNormalizedAbsoluteValue F.Carrier (LocalField.uniformizer F.Carrier) = _
  rw [LocalField.residueNormalizedAbsoluteValue_uniformizer, zpow_neg_one]

/-- A matrix of norm at most `q^e` is bounded by `e` for the canonical uniformizer. -/
theorem isEntryBounded_of_blockNorm_le {d : ℕ} [NeZero d] (g : GeneralLinear d F.Carrier) (e : ℕ)
    (hg : blockNorm F g ≤ (LocalField.residueCardinality F.Carrier : ℝ) ^ e) :
    IsEntryBounded (LocalFactor.PadicAbelian.uniformizerUnit F.canonicalTopologicalData) e g := by
  let := (LocalField.residueNormalizedAbsoluteValue F.Carrier).toNormedField
  have hq : (0 : ℝ) < LocalField.residueCardinality F.Carrier := by
    exact_mod_cast (Nat.zero_lt_one.trans (LocalField.residueCardinality_gt_one F.Carrier))
  have key : ∀ x : F.Carrier, LocalField.residueNormalizedAbsoluteValue F.Carrier x ≤
      (LocalField.residueCardinality F.Carrier : ℝ) ^ e →
      ((LocalFactor.PadicAbelian.uniformizerUnit F.canonicalTopologicalData : F.Carrierˣ) :
        F.Carrier) ^ e * x ∈ (ValuativeRel.valuation F.Carrier).integer := by
    intro x hx
    rw [BaseChange.mem_integer_iff_residueNormalizedAbsoluteValue_le_one, map_mul, map_pow,
      residueAbs_uniformizerUnit, inv_pow]
    exact inv_mul_le_one_of_le₀ hx (by positivity)
  intro i j
  exact ⟨key _ ((HarishChandraSchwartz.norm_le_glNorm g i j).trans hg),
    key _ ((HarishChandraSchwartz.norm_inv_le_glNorm g i j).trans hg)⟩

/-- Geometric growth `B^e` in the bounding exponent `e` is polynomial growth in the norm:
every `g` is bounded by an `e` with `B^e ≤ B ‖g‖^D` once `B ≤ q^D`. -/
theorem exists_entryBounded_pow_le {d : ℕ} [NeZero d] {Bg : ℝ} (hB : 1 ≤ Bg) {D : ℕ}
    (hD : Bg ≤ (LocalField.residueCardinality F.Carrier : ℝ) ^ D)
    (g : GeneralLinear d F.Carrier) :
    ∃ e : ℕ, IsEntryBounded (LocalFactor.PadicAbelian.uniformizerUnit F.canonicalTopologicalData)
      e g ∧ Bg ^ e ≤ Bg * blockNorm F g ^ D := by
  classical
  have hq : (1 : ℝ) < LocalField.residueCardinality F.Carrier := by
    exact_mod_cast LocalField.residueCardinality_gt_one F.Carrier
  have hx := one_le_blockNorm F g
  have hex : ∃ e : ℕ, blockNorm F g ≤ (LocalField.residueCardinality F.Carrier : ℝ) ^ e :=
    (pow_unbounded_of_one_lt _ hq).imp fun _ h => h.le
  obtain ⟨e, he, hmin⟩ : ∃ e : ℕ,
      blockNorm F g ≤ (LocalField.residueCardinality F.Carrier : ℝ) ^ e ∧
        ∀ e' < e, ¬ blockNorm F g ≤ (LocalField.residueCardinality F.Carrier : ℝ) ^ e' :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ h => Nat.find_min hex h⟩
  refine ⟨e, isEntryBounded_of_blockNorm_le F g e he, ?_⟩
  cases e with
  | zero =>
    rw [pow_zero]
    exact one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hx)
  | succ e =>
    have hlt : (LocalField.residueCardinality F.Carrier : ℝ) ^ e < blockNorm F g :=
      lt_of_not_ge (hmin e (Nat.lt_succ_self e))
    calc Bg ^ (e + 1) = Bg * Bg ^ e := pow_succ' Bg e
      _ ≤ Bg * ((LocalField.residueCardinality F.Carrier : ℝ) ^ D) ^ e :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hD e) (by linarith)
      _ = Bg * ((LocalField.residueCardinality F.Carrier : ℝ) ^ e) ^ D := by
        rw [← pow_mul, ← pow_mul, mul_comm D e]
      _ ≤ Bg * blockNorm F g ^ D :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlt.le D) (by linarith)

end Norm

section Block

variable {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- **One block.** For an irreducible admissible representation of `GL_d(F)` there is a
functional `ℓ` spanning its Whittaker functionals for `ψ` (multiplicity one; `ℓ = 0` if there
are none) and an exponent `D` with `|ℓ(ρ(g) v)| ≤ C_v ‖g‖^D`. -/
theorem exists_block_functional {d : ℕ} [NeZero d] (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ρ : Representation ℂ (GeneralLinear d F.Carrier) V) (hadm : IsAdmissible ρ)
    (hirr : ρ.IsIrreducible) :
    ∃ ℓ : Module.Dual ℂ V, ∃ D : ℕ,
      (∀ l ∈ functionals (upperUnipotent d F.Carrier) (entrywiseCharacter ψ.complex d) ρ,
        ∃ c : ℂ, l = c • ℓ) ∧
      ∀ v : V, ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖ℓ (ρ g v)‖ ≤ C * blockNorm F g ^ D := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := NeZero.pos d; omega⟩
  rw [entrywiseCharacter_eq_standardCharacter]
  by_cases hne : ∃ ℓ ∈ glFunctionals ψ n ρ, ℓ ≠ 0
  swap
  · push Not at hne
    refine ⟨0, 0, fun l hl => ⟨0, by rw [hne l hl, smul_zero]⟩, fun v => ⟨0, le_rfl, fun g => ?_⟩⟩
    simp
  obtain ⟨ℓ, hℓ, hℓ0⟩ := hne
  have hM := Classification.SupercuspidalDerivativesProof.multiplicityOne_of_topologicalData
    F.canonicalTopologicalData n V ψ ρ hadm hirr
  have hfin : Module.Finite (MonoidAlgebra ℂ (GeneralLinear (n + 1) F.Carrier)) ρ.asModule := by
    have := (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp hirr
    infer_instance
  set T := F.canonicalTopologicalData
  have hϖ := uniformizerUnit_isUniformizingElement F
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : F.Carrier, ψ x₀ ≠ 1 := by
    by_contra hcon
    push Not at hcon
    exact ψ.nontrivial (AddChar.ext _ _ hcon)
  have hχ₀ : ψ.complex x₀ ≠ 1 := by
    rw [ne_eq, UnitaryAdditiveCharacter.complex_apply, Circle.coe_eq_one]
    exact hx₀
  obtain ⟨c₀, hc₀⟩ := exists_pow_mul_mem_integer hϖ x₀
  obtain ⟨n₀, hn₀⟩ := T.exists_additiveTrivialAt ψ
  have hlev : ∀ z ∈ RankinSelberg.UnequalRankMirabolicUnitTest.levelSet F.Carrier (-n₀).toNat,
      ψ.complex z = 1 := by
    intro z hz
    have hz1 : ψ z = 1 := by
      refine hn₀ z ?_
      rw [T.mem_additiveLattice_iff_div_mem_integers,
        ← LocalFactor.PadicAbelian.uniformizerUnit_coe T]
      have hpos := Iwasawa.valuation_pos (ValuativeRel.valuation F.Carrier)
        (LocalFactor.PadicAbelian.uniformizerUnit T)
      have hle := valuation_le_of_mem_levelSet hϖ hz
      change ValuativeRel.valuation F.Carrier
        (z / (LocalFactor.PadicAbelian.uniformizerUnit T : F.Carrier) ^ (-n₀)) ≤ 1
      rw [map_div₀, map_zpow₀, zpow_neg, div_inv_eq_mul]
      have hn : 0 ≤ ((-n₀).toNat : ℤ) + n₀ := by
        have := Int.self_le_toNat (-n₀)
        omega
      calc
        ValuativeRel.valuation F.Carrier z *
            ValuativeRel.valuation F.Carrier
              (LocalFactor.PadicAbelian.uniformizerUnit T : F.Carrier) ^ n₀ ≤
            ValuativeRel.valuation F.Carrier
                (LocalFactor.PadicAbelian.uniformizerUnit T : F.Carrier) ^ (-n₀).toNat *
              ValuativeRel.valuation F.Carrier
                (LocalFactor.PadicAbelian.uniformizerUnit T : F.Carrier) ^ n₀ :=
          by gcongr
        _ = ValuativeRel.valuation F.Carrier
              (LocalFactor.PadicAbelian.uniformizerUnit T : F.Carrier) ^
                (((-n₀).toNat : ℤ) + n₀) := by
          rw [zpow_add₀ hpos.ne', zpow_natCast]
        _ ≤ 1 := (zpow_le_one_iff_right_of_lt_one₀ hpos hϖ.1).mpr hn
    change (ψ.complex z) = 1
    rw [UnitaryAdditiveCharacter.complex_apply, hz1, Circle.coe_one]
  obtain ⟨Bg, hBg, hg⟩ := exists_growth ρ hadm hfin ℓ (fun z => ψ.complex z)
    (fun x hx v => hℓ ⟨x, hx⟩ v) (fun z => ψ.norm_complex z) hϖ hχ₀ hc₀
    (a₀ := (-n₀).toNat) hlev
  have hq : (1 : ℝ) < LocalField.residueCardinality F.Carrier := by
    exact_mod_cast LocalField.residueCardinality_gt_one F.Carrier
  obtain ⟨D, hD⟩ := pow_unbounded_of_one_lt Bg hq
  refine ⟨ℓ, D, fun l hl => ?_, fun v => ?_⟩
  · obtain ⟨c, hc, -⟩ := hM ⟨ℓ, hℓ⟩ ⟨l, hl⟩ hℓ0
    exact ⟨c, congrArg Subtype.val hc⟩
  · obtain ⟨C, hC⟩ := hg v
    refine ⟨max C 0 * Bg, mul_nonneg (le_max_right _ _) (by linarith), fun g => ?_⟩
    obtain ⟨e, he, hle⟩ := exists_entryBounded_pow_le F hBg hD.le g
    calc ‖ℓ (ρ g v)‖ ≤ C * Bg ^ e := hC e g he
      _ ≤ max C 0 * Bg ^ e :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith) e)
      _ ≤ max C 0 * (Bg * blockNorm F g ^ D) :=
        mul_le_mul_of_nonneg_left hle (le_max_right _ _)
      _ = max C 0 * Bg * blockNorm F g ^ D := by ring

end Block

section Multilinear

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ι → Type*} [∀ i, AddCommGroup (W i)]
  [∀ i, Module ℂ (W i)]

/-- **Factorization of a multilinear form with one-dimensional slots.** If every slot
functional of `Φ` is a multiple of `ℓ_i`, then `Φ = c ∏_i ℓ_i`. -/
theorem exists_multilinear_eq_prod (Φ : MultilinearMap ℂ W ℂ) (ℓ : ∀ i, Module.Dual ℂ (W i))
    (hΦ : ∀ (x : ∀ i, W i) (i : ι), ∃ c : ℂ, Φ.toLinearMap x i = c • ℓ i) :
    ∃ c : ℂ, ∀ x : ∀ i, W i, Φ x = c * ∏ i, ℓ i (x i) := by
  by_cases h : ∀ i, ℓ i ≠ 0
  · have hw : ∀ i, ∃ w : W i, ℓ i w = 1 := fun i => by
      obtain ⟨w, hw⟩ := DFunLike.ne_iff.mp (h i)
      refine ⟨(ℓ i w)⁻¹ • w, ?_⟩
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]
    choose u hu using hw
    refine ⟨Φ u, fun x => ?_⟩
    have key : ∀ S : Finset ι, Φ x =
        (∏ i ∈ S, ℓ i (x i)) * Φ (fun i => if i ∈ S then u i else x i) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        set y : ∀ i, W i := fun i => if i ∈ S then u i else x i with hy
        obtain ⟨c, hc⟩ := hΦ y a
        have h1 : Φ y = c * ℓ a (x a) := by
          have e := LinearMap.congr_fun hc (y a)
          rw [MultilinearMap.toLinearMap_apply, Function.update_eq_self] at e
          rw [e, LinearMap.smul_apply, smul_eq_mul]
          simp [y, ha]
        have h2 : Φ (fun i => if i ∈ insert a S then u i else x i) = c := by
          have hupd : (fun i => if i ∈ insert a S then u i else x i) =
              Function.update y a (u a) := by
            funext i
            by_cases hia : i = a
            · subst hia
              simp
            · simp [y, hia, Finset.mem_insert]
          have e := LinearMap.congr_fun hc (u a)
          rw [MultilinearMap.toLinearMap_apply] at e
          rw [hupd, e, LinearMap.smul_apply, smul_eq_mul, hu, mul_one]
        rw [ih, h1, h2, Finset.prod_insert ha]
        ring
    rw [key Finset.univ, mul_comm]
    simp
  · push Not at h
    obtain ⟨a, ha⟩ := h
    refine ⟨0, fun x => ?_⟩
    obtain ⟨c, hc⟩ := hΦ x a
    have e := LinearMap.congr_fun hc (x a)
    rw [MultilinearMap.toLinearMap_apply, Function.update_eq_self, ha, smul_zero] at e
    rw [e, zero_mul]
    rfl

end Multilinear

section Tensor

variable {N : ℕ} (B : BlockShape N)

instance blockSize_neZero (i : Fin B.length) : NeZero (B.size i) := ⟨(B.positive i).ne'⟩

variable (π : Blocks.{u, v} F.canonicalTopologicalData B)

/-- The untwisted block tensor acts on pure tensors blockwise. -/
theorem leviTensor_zero_tprod (b : B.Levi F.Carrier) (y : ∀ i, (π i : Type v)) :
    (leviTensor F.canonicalTopologicalData B π 0).representation b (PiTensorProduct.tprod ℂ y) =
      PiTensorProduct.tprod ℂ (fun i => (π i).representation (b i) (y i)) := by
  have h : (leviTensor F.canonicalTopologicalData B π 0).representation b =
      inducingAction F B π 0 (B.leviEquiv F.Carrier b) := by
    rw [show inducingAction F B π 0 (B.leviEquiv F.Carrier b) =
      (leviTensor F.canonicalTopologicalData B π 0).representation
        ((B.leviEquiv F.Carrier).symm (B.leviEquiv F.Carrier b)) from rfl,
      MulEquiv.symm_apply_apply]
  rw [h]
  refine (inducingAction_tprod F B π 0 (B.leviEquiv F.Carrier b) y).trans ?_
  simp [F.canonicalTopologicalData.determinantComplexPower_zero]

/-- The block embedding of an upper unipotent element of one block. -/
theorem mulSingle_mem_leviUpperUnipotent (i : Fin B.length)
    (n : upperUnipotent (B.size i) F.Carrier) :
    (Pi.mulSingle i (n : GeneralLinear (B.size i) F.Carrier) : B.Levi F.Carrier) ∈
      leviUpperUnipotent (F := F.Carrier) B := by
  intro j _
  by_cases hj : j = i
  · subst hj
    rw [Pi.mulSingle_eq_same]
    exact n.2
  · rw [Pi.mulSingle_eq_of_ne hj]
    exact Subgroup.one_mem _

/-- The slot functionals of a Levi Whittaker functional are Whittaker functionals of the
block. -/
theorem slot_mem_functionals (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π))
    (hω : ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor F.canonicalTopologicalData B π 0).representation)
    (x : ∀ i, (π i : Type v)) (i : Fin B.length) :
    (ω.compMultilinearMap (PiTensorProduct.tprod ℂ)).toLinearMap x i ∈
      functionals (upperUnipotent (B.size i) F.Carrier) (entrywiseCharacter ψ.complex (B.size i))
        (π i).representation := by
  intro n w
  let b : leviUpperUnipotent (F := F.Carrier) B :=
    ⟨Pi.mulSingle i (n : GeneralLinear (B.size i) F.Carrier),
      mulSingle_mem_leviUpperUnipotent F B i n⟩
  have h := hω b (PiTensorProduct.tprod ℂ (Function.update x i w))
  have ht := leviTensor_zero_tprod F B π (b : B.Levi F.Carrier) (Function.update x i w)
  erw [ht] at h
  have hvec : (fun j => (π j).representation ((b : B.Levi F.Carrier) j)
      (Function.update x i w j)) =
      Function.update x i ((π i).representation (n : GeneralLinear (B.size i) F.Carrier) w) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [b]
    · simp [b, hj]
  have hchar : (leviWhittakerCharacter B ψ.complex b : ℂ) =
      (entrywiseCharacter ψ.complex (B.size i) n : ℂ) := by
    rw [leviWhittakerCharacter_apply, Units.coe_prod,
      Finset.prod_eq_single i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ i) h)]
    · congr 2
      apply Subtype.ext
      simp [b, leviUpperUnipotentCoordinate]
    · have : leviUpperUnipotentCoordinate B j b = 1 := by
        apply Subtype.ext
        simp [b, leviUpperUnipotentCoordinate, Pi.mulSingle_eq_of_ne hj]
      rw [this, map_one, Units.val_one]
  rw [hvec, hchar] at h
  simp only [MultilinearMap.toLinearMap_apply, LinearMap.compMultilinearMap_apply]
  exact h

/-- **Growth of a Levi Whittaker functional.** For irreducible tempered blocks, a Whittaker
functional `ω` of the untwisted block tensor satisfies `|ω(b w)| ≤ C_w ∏_i ‖b_i‖^D` on the
block Levi. -/
theorem exists_tensor_growth (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π))
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    (hω : ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor F.canonicalTopologicalData B π 0).representation) :
    ∃ D : ℕ, ∀ w : BlockTensor F.canonicalTopologicalData B π, ∃ C : ℝ, 0 ≤ C ∧
      ∀ b : B.Levi F.Carrier,
        ‖ω ((leviTensor F.canonicalTopologicalData B π 0).representation b w)‖ ≤
          C * ∏ i, blockNorm F (b i) ^ D := by
  classical
  choose ℓ D hspan hgrowth using fun i => exists_block_functional F ψ (π i).representation
    (hπ i).2.isAdmissible (hπ i).1
  obtain ⟨c, hc⟩ := exists_multilinear_eq_prod (ω.compMultilinearMap (PiTensorProduct.tprod ℂ)) ℓ
    fun x i => hspan i _ (slot_mem_functionals F B π ψ ω hω x i)
  refine ⟨∑ i, D i, fun w => ?_⟩
  induction w using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    choose C hC0 hC using fun i => hgrowth i (v i)
    refine ⟨‖r‖ * ‖c‖ * ∏ i, C i,
      mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.prod_nonneg fun i _ => hC0 i),
      fun b => ?_⟩
    have hval : ω ((leviTensor F.canonicalTopologicalData B π 0).representation b
        (r • PiTensorProduct.tprod ℂ v)) =
        r * (c * ∏ i, ℓ i ((π i).representation (b i) (v i))) := by
      erw [LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, leviTensor_zero_tprod]
      congr 1
      exact hc _
    rw [hval, norm_mul, norm_mul, norm_prod]
    have hle : ∏ i, ‖ℓ i ((π i).representation (b i) (v i))‖ ≤
        ∏ i, (C i * blockNorm F (b i) ^ ∑ j, D j) := by
      refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
      refine (hC i (b i)).trans (mul_le_mul_of_nonneg_left ?_ (hC0 i))
      exact pow_le_pow_right₀ (one_le_blockNorm F (b i))
        (Finset.single_le_sum (fun j _ => Nat.zero_le (D j)) (Finset.mem_univ i))
    rw [Finset.prod_mul_distrib] at hle
    calc ‖r‖ * (‖c‖ * ∏ i, ‖ℓ i ((π i).representation (b i) (v i))‖) ≤
        ‖r‖ * (‖c‖ * ((∏ i, C i) * ∏ i, blockNorm F (b i) ^ ∑ j, D j)) := by gcongr
      _ = ‖r‖ * ‖c‖ * (∏ i, C i) * ∏ i, blockNorm F (b i) ^ ∑ j, D j := by ring
  | add w₁ w₂ h₁ h₂ =>
    obtain ⟨C₁, hC₁0, hC₁⟩ := h₁
    obtain ⟨C₂, hC₂0, hC₂⟩ := h₂
    refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun b => ?_⟩
    erw [LinearMap.map_add, LinearMap.map_add]
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC₁ b) (hC₂ b))

end Tensor

end Langlands.Endoscopy.GenericIntertwining.BlockModels
