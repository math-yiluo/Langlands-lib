import Langlands.BaseChange.CyclicRotationColumnTest
import Langlands.BaseChange.KappaNormalizedJacquetLocalCharacter
import Langlands.BaseChange.NormalizedParabolicConstantTermUnit
import Langlands.BaseChange.ParabolicCosetIndex
import Langlands.Representation.Jacquet.DiagonalIwahoriContraction
import Langlands.Representation.Jacquet.IwahoriContractionAdmissibility

/-! # Column-parahoric normalization under Jacquet restriction -/

noncomputable section

namespace Langlands.BaseChange

open Matrix ValuativeRel GeneralLinear Geometric Jacquet Conductor
open AllField.GeneralLinear BushnellKutzko.SplitTypeJacquet Correspondence TwistedVanDijk
open CyclicSteinbergRectangularParameters

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {π : 𝒪[F]} (hπ : Irreducible π)

local notation "G" => GeneralLinear (m + 1) F
local notation "T" => LocalFieldData.ofInstances F
local notation "𝒱" => valuation F

section Parahoric

variable (B C : BlockShape (m + 1))

local notation "K" => J0 F (blkOf B)
local notation "K₁" => principalLevelSubgroup F m 1

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem parahoric_blockDiagonalClosed :
    BlockDiagonalCoset.BlockDiagonalClosed C (K : Set G) := by
  let E (a b : Fin (m + 1)) : Set F :=
    {x | 𝒱 x ≤ 1 ∧ (blkOf B b < blkOf B a → 𝒱 x < 1)}
  have h0 (a b : Fin (m + 1)) : (0 : F) ∈ E a b := by
    change 𝒱 0 ≤ 1 ∧ (blkOf B b < blkOf B a → 𝒱 0 < 1)
    rw [map_zero]
    exact ⟨zero_le_one, fun _ => zero_lt_one⟩
  exact BlockDiagonalCoset.blockDiagonalClosed_entrywiseSet C E E h0 h0

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem parahoric_block_factor
    (hBC : K ≤ J0 F (blkOf C)) {g : G} (hg : g ∈ K) :
    ∃ l ∈ K ⊓ C.oppositeUnipotentSubgroup F, ∃ d ∈ K ⊓ C.leviSubgroup F,
      ∃ u ∈ K ⊓ C.unipotentSubgroup F, g = l * d * u := by
  have h₁ : K₁ ≤ K := (principalLevel_one_le_J1 _).trans J1_le_J0
  let x : Kint F m := ⟨g, J0_le_Kint _ hg⟩
  let p := IntegralReduction.lift 𝒪[F] m (red F m x)
  have hred : red F m p = red F m x := IntegralReduction.reduction_lift 𝒪[F] m _
  have hxB : red F m x ∈ B.parabolic 𝓀[F] := (red_mem_parabolic_iff x).mpr hg
  have hxC : red F m x ∈ C.parabolic 𝓀[F] := (red_mem_parabolic_iff x).mpr (hBC hg)
  have hpB : p.val ∈ K := (red_mem_parabolic_iff p).mp (hred.symm ▸ hxB)
  have hpC : p.val ∈ C.parabolic F := by
    rw [BlockShape.mem_parabolic_iff] at hxC ⊢
    intro i j a b hij
    rw [IntegralReduction.lift_apply, hxC i j a b hij, IntegralReduction.residueSection_zero]
    rfl
  let y := x * p⁻¹
  have hy : y.val ∈ K₁ := by
    refine (mem_principalLevel_one_iff y.val).mpr ⟨y.property, ?_⟩
    change red F m (x * p⁻¹) = 1
    rw [map_mul, map_inv, hred, mul_inv_cancel]
  obtain ⟨⟨l, d₁, u₁⟩, h⟩ :=
    C.principalLevelSubgroup_iwahoriProduct_surjective F m 1 Nat.one_pos ⟨y.val, hy⟩
  have hyEq : l.val * d₁.val * u₁.val = y.val := congrArg Subtype.val h
  let q := d₁.val * u₁.val * p.val
  have hqB : q ∈ K := mul_mem (mul_mem (h₁ d₁.property.1) (h₁ u₁.property.1)) hpB
  have hu₁P : u₁.val ∈ C.parabolic F :=
    ((C.mem_unipotentSubgroup_iff F _).mp u₁.property.2).1
  have hqP : q ∈ C.parabolic F :=
    mul_mem (mul_mem (C.leviAsParabolic F ⟨_, d₁.property.2⟩).property hu₁P) hpC
  let qP : C.parabolic F := ⟨q, hqP⟩
  let d := C.leviProjection F qP
  have hdB : C.leviEmbedding F d ∈ K :=
    ParabolicCosetIndex.leviPart_mem_of_closed C (parahoric_blockDiagonalClosed B C) qP hqB
  let u : C.unipotentRadical F := ⟨(C.leviInParabolic F d)⁻¹ * qP, by
    change C.leviProjection F ((C.leviInParabolic F d)⁻¹ * qP) = 1
    rw [map_mul, map_inv, C.leviProjection_section, inv_mul_cancel]⟩
  have huB : ((u : C.parabolic F) : G) ∈ K := mul_mem (inv_mem hdB) hqB
  refine ⟨l.val, ⟨h₁ l.property.1, l.property.2⟩, C.leviEmbedding F d, ⟨hdB, d, rfl⟩,
    u.val.val, ⟨huB, u.val, u.property, rfl⟩, ?_⟩
  have hgEq : g = y.val * p.val := (inv_mul_cancel_right g p.val).symm
  change g = l.val * C.leviEmbedding F d * ((C.leviEmbedding F d)⁻¹ * q)
  rw [mul_assoc, mul_inv_cancel_left, hgEq, ← hyEq]
  simp only [q, mul_assoc]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem parahoric_lower_le_principalLevel (hBC : K ≤ J0 F (blkOf C)) :
    K ⊓ C.oppositeUnipotentSubgroup F ≤ K₁ := by
  rintro l ⟨hl, hu⟩
  let x : Kint F m := ⟨l, J0_le_Kint _ hl⟩
  refine (mem_principalLevel_one_iff l).mpr ⟨x.property, (red_eq_one_iff x).mpr ?_⟩
  intro i j
  by_cases h : l i j - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i j = 0
  · rw [h, map_zero]
    exact zero_lt_one
  have hlt := C.coordinateBlock_lt_of_mem_oppositeUnipotentSubgroup hu h
  have hne : i ≠ j := fun e => (ne_of_lt hlt) (congrArg C.coordinateBlock e.symm)
  rw [Matrix.one_apply_ne hne, sub_zero]
  exact ((hBC hl).1 i j).2 hlt

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem diagonalConj_mem_parahoric
    (d : Fin (m + 1) → Fˣ) {y : G} (hy : y ∈ K)
    (hratio : ∀ i j, (y i j ≠ 0 ∨ (y⁻¹ : G) i j ≠ 0) →
      𝒱 ((d i : F) * ((d j)⁻¹ : Fˣ)) ≤ 1) :
    Iwasawa.diagonalUnits d * y * (Iwasawa.diagonalUnits d)⁻¹ ∈ K := by
  have hconj (z : G) (hz : InOrd (blkOf B) z.val)
      (hsupp : ∀ i j, z i j ≠ 0 → y i j ≠ 0 ∨ (y⁻¹ : G) i j ≠ 0) :
      InOrd (blkOf B) (Iwasawa.diagonalUnits d * z * (Iwasawa.diagonalUnits d)⁻¹).val := by
    intro i j
    rw [diagonalUnits_conj_apply]
    have hle : 𝒱 ((d i : F) * z i j * ((d j)⁻¹ : Fˣ)) ≤ 𝒱 (z i j) := by
      by_cases h : z i j = 0
      · simp [h]
      rw [mul_right_comm, map_mul]
      exact mul_le_of_le_one_left' (hratio i j (hsupp i j h))
    exact ⟨hle.trans (hz i j).1, fun h => hle.trans_lt ((hz i j).2 h)⟩
  refine ⟨hconj y hy.1 (fun _ _ => Or.inl), ?_⟩
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← mul_assoc]
  exact hconj y⁻¹ hy.2 (fun _ _ => Or.inr)

set_option maxHeartbeats 600000 in
private theorem parahoric_isIwahoriContraction
    (hBC : K ≤ J0 F (blkOf C)) :
    ∃ g : G, IsIwahoriContraction (rotationParahoric hπ B) (C.unipotentSubgroup F)
      (C.leviSubgroup F) (C.oppositeUnipotentSubgroup F) g := by
  obtain ⟨ϖ, hϖ⟩ := Iwasawa.exists_isUniformizingElement F
  let d (i : Fin (m + 1)) : Fˣ := ϖ⁻¹ ^ (C.coordinateBlock i).val
  have hblock (i j : Fin (m + 1)) (h : C.coordinateBlock i = C.coordinateBlock j) :
      𝒱 (d i : F) = 𝒱 (d j : F) := by simp only [d, h]
  have hϖinv : 1 < 𝒱 ((ϖ⁻¹ : Fˣ) : F) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀]
    exact (one_lt_inv₀ (Iwasawa.valuation_pos 𝒱 ϖ)).mpr hϖ.1
  have hlt (i j : Fin (m + 1)) (h : C.coordinateBlock i < C.coordinateBlock j) :
      𝒱 (d i : F) < 𝒱 (d j : F) := by
    simp only [d, Units.val_pow_eq_pow_val, map_pow]
    exact pow_lt_pow_right₀ hϖinv h
  let g := Iwasawa.diagonalUnits d
  have hc := diagonalUnits_isIwahoriContraction C d hblock hlt Nat.one_pos
  have h₁ : K₁ ≤ K := (principalLevel_one_le_J1 _).trans J1_le_J0
  have hlower := parahoric_lower_le_principalLevel B C hBC
  refine ⟨g, hc.mem_levi, fun k hk => parahoric_block_factor B C hBC hk, ?_, ?_, ?_, ?_, ?_⟩
  · rintro y ⟨hy, hN⟩
    refine ⟨diagonalConj_mem_parahoric B d hy ?_,
      (Subgroup.mem_normalizer_iff.mp
        (C.leviSubgroup_le_normalizer_unipotentSubgroup F hc.mem_levi) y).mp hN⟩
    have hentry (z : G) (hz : z ∈ C.unipotentSubgroup F) (i j : Fin (m + 1))
        (hne : z i j ≠ 0) : 𝒱 ((d i : F) * ((d j)⁻¹ : Fˣ)) ≤ 1 := by
      by_cases e : i = j
      · subst j
        exact (valuation_mul_inv_eq_one rfl).le
      have hdev : z i j - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i j ≠ 0 := by
        simpa only [Matrix.one_apply_ne e, sub_zero] using hne
      exact (valuation_mul_inv_lt_one.mpr
        (hlt i j (C.coordinateBlock_lt_of_mem_unipotentSubgroup hz hdev))).le
    intro i j hs
    exact hs.elim (hentry y hN i j) (hentry y⁻¹ (inv_mem hN) i j)
  · rintro y ⟨hy, hM⟩
    have hgM : g ∈ C.leviSubgroup F := hc.mem_levi
    refine ⟨?_, (C.leviSubgroup F).mul_mem
      ((C.leviSubgroup F).mul_mem ((C.leviSubgroup F).inv_mem hgM) hM) hgM⟩
    change g⁻¹ * y * g ∈ K
    have hratio (i j : Fin (m + 1)) (hs : y i j ≠ 0 ∨ (y⁻¹ : G) i j ≠ 0) :
        𝒱 ((d⁻¹ i : F) * (((d⁻¹) j)⁻¹ : Fˣ)) ≤ 1 := by
      have he : C.coordinateBlock i = C.coordinateBlock j := by
        by_contra hne
        exact hs.elim
          (fun hn => hn (C.apply_eq_zero_of_mem_leviSubgroup hM hne))
          (fun hn => hn (C.apply_eq_zero_of_mem_leviSubgroup
            ((C.leviSubgroup F).inv_mem hM) hne))
      rw [valuation_ratio_inv, valuation_mul_inv_eq_one (hblock j i he.symm)]
    simpa only [g, map_inv, inv_inv] using diagonalConj_mem_parahoric B d⁻¹ hy hratio
  · intro l hl
    have h := hc.lower l ⟨hlower hl, hl.2⟩
    exact ⟨h₁ h.1, h.2⟩
  · intro x hx
    obtain ⟨s, hs⟩ := hc.exhaust x hx
    exact ⟨s, h₁ hs⟩
  · intro L
    obtain ⟨s, hs⟩ := hc.contract L
    exact ⟨s, fun l hl => hs l ⟨hlower hl, hl.2⟩⟩

end Parahoric

section Columns

variable {r d : ℕ} (h : m + 1 = r * d) (hr : 0 < r) (C : BlockShape (m + 1))

local notation "J" => OpenSubgroup.toSubgroup (rotationParahoric hπ (columnShape h hr))

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The column-parahoric condition on an embedded Levi matrix restricts to the
column-parahoric condition on each block when its size is a multiple of `r`. -/
theorem leviEmbedding_mem_columnParahoric_iff (hC : ∀ i, r ∣ C.size i) (x : C.Levi F) :
    C.leviEmbedding F x ∈ J0 F (blkOf (columnShape h hr)) ↔
      ∀ i, x i ∈ J0 F (fun a : Fin (C.size i) => a.val / r) := by
  have hblk (a : Fin (m + 1)) : blkOf (columnShape h hr) a = a.val / r :=
    (blkOf_columnShape h hr a).trans (columnNumber_eq_div (finCongr h a))
  have hlt (i : Fin C.length) (a b : Fin (C.size i)) :
      blkOf (columnShape h hr) (C.index i b) < blkOf (columnShape h hr) (C.index i a) ↔
        b.val / r < a.val / r := by
    have hdiv : r ∣ C.startN i := by
      unfold BlockShape.startN
      exact Finset.dvd_sum (fun j _ => hC j)
    obtain ⟨s, hs⟩ := hdiv
    rw [hblk, hblk]
    change (C.indexEquiv ⟨i, b⟩).val / r < (C.indexEquiv ⟨i, a⟩).val / r ↔ _
    rw [C.indexEquiv_val, C.indexEquiv_val, hs, add_comm (r * s) b.val, add_comm (r * s) a.val,
      Nat.add_mul_div_left _ _ hr, Nat.add_mul_div_left _ _ hr, Nat.add_lt_add_iff_right]
  have horder (y : C.Levi F) :
      InOrd (blkOf (columnShape h hr)) (C.leviEmbedding F y).val ↔
        ∀ i, InOrd (fun a : Fin (C.size i) => a.val / r) (y i).val := by
    constructor
    · intro hy i a b
      have ha := hy (C.index i a) (C.index i b)
      simpa only [BlockShape.leviEmbedding_apply_same, hlt] using ha
    · intro hy a b
      obtain ⟨⟨i, a⟩, rfl⟩ := C.indexEquiv.surjective a
      obtain ⟨⟨j, b⟩, rfl⟩ := C.indexEquiv.surjective b
      by_cases hij : i = j
      · subst j
        change 𝒱 (C.leviEmbedding F y (C.index i a) (C.index i b)) ≤ 1 ∧
          (blkOf (columnShape h hr) (C.index i b) < blkOf (columnShape h hr) (C.index i a) →
            𝒱 (C.leviEmbedding F y (C.index i a) (C.index i b)) < 1)
        simpa only [BlockShape.leviEmbedding_apply_same, hlt] using hy i a b
      · change 𝒱 (C.leviEmbedding F y (C.index i a) (C.index j b)) ≤ 1 ∧
          (_ → 𝒱 (C.leviEmbedding F y (C.index i a) (C.index j b)) < 1)
        rw [C.leviEmbedding_apply_ne F y a b hij, map_zero]
        exact ⟨zero_le_one, fun _ => zero_lt_one⟩
  change (_ ∧ InOrd _ ((C.leviEmbedding F x)⁻¹).val) ↔ _
  rw [← map_inv, horder, horder]
  exact forall_and.symm

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
  {κ : Fˣ →* Circle} {A : Module.End ℂ V}

/-- A determinant-twist intertwiner fixing the column-parahoric vectors also
fixes the vectors of the normalized Jacquet module under its Levi intersection. -/
def CyclicJacquetColumnFixedStatement {ρ : Representation ℂ (GeneralLinear (m + 1) F) V}
    (hA : IsKappaIntertwiner κ ρ A) : Prop :=
  (∀ i, r ∣ C.size i) → IsAdmissible ρ → (∀ v ∈ fixedVectors ρ J, A v = v) →
    ∀ x ∈ fixedVectors ((T).normalizedJacquet C ρ) ((J).comap (C.leviEmbedding F)),
      kappaNormalizedJacquetEnd C hA x = x

set_option maxHeartbeats 600000 in
theorem cyclicJacquetColumnFixed {ρ : Representation ℂ (GeneralLinear (m + 1) F) V}
    (hA : IsKappaIntertwiner κ ρ A) :
    CyclicJacquetColumnFixedStatement hπ h hr C hA := by
  intro hC hρ hfix x hx
  let B := columnShape h hr
  let K := rotationParahoric hπ B
  have hK : IsCompact (K : Set G) := isCompact_rotationParahoric hπ B
  have hBC : J ≤ J0 F (blkOf C) :=
    CyclicRotationColumnTest.columnParahoric_le hπ h hr C hC
  obtain ⟨g, hg⟩ := parahoric_isIwahoriContraction hπ B C hBC
  let N := C.unipotentSubgroup F
  let M := C.leviSubgroup F
  let hMN : M ≤ Subgroup.normalizer N := C.leviSubgroup_le_normalizer_unipotentSubgroup F
  let e := C.jacquetModuleEquiv ρ
  have he : e x ∈ fixedVectors (Jacquet.action ρ N M hMN) ((J).comap M.subtype) := by
    intro k
    let y := (C.leviEquiv F).symm k.val
    have hy : C.leviEmbedding F y = k.val.val := congrArg Subtype.val
      ((C.leviEquiv F).apply_symm_apply k.val)
    have hyJ : C.leviEmbedding F y ∈ J := hy ▸ k.property
    have hyK : C.leviEmbedding F y ∈ standardMaximalCompact F (m + 1) := by
      rw [standardMaximalCompact, Langlands.GeneralLinearGroup.mem_integralSubgroup]
      have hInt := (mem_Kint_iff _).mp (J0_le_Kint _ hyJ)
      simpa only [Valuation.mem_integer_iff] using hInt
    have hδ : (T).leviHalfModulus C y = 1 :=
      leviHalfModulus_eq_one_of_mem_leviIntegralCompacts F C y (by
        rw [coe_leviIntegralCompacts]
        exact (leviEmbedding_mem_integralGL_iff C y).mp hyK)
    have hxy : (T).normalizedJacquet C ρ y x = x := hx ⟨y, hyJ⟩
    change Jacquet.action ρ N M hMN k.val (e x) = e x
    obtain ⟨v, rfl⟩ := C.jacquetMk_surjective ρ x
    rw [LocalFieldData.normalizedJacquet_mk_eq_inv_halfModulus T C ρ, hδ, inv_one,
      one_smul] at hxy
    change Jacquet.action ρ N M hMN k.val (Jacquet.mk ρ N v) = Jacquet.mk ρ N v
    rw [Jacquet.action_mk]
    simpa only [e, BlockShape.jacquetModuleEquiv_mk, hy] using congrArg e hxy
  obtain ⟨v, hv⟩ := fixedJacquetMap_surjective_of_iwahoriContraction ρ hρ.1 hK hg hMN
    (hρ.2 K) ⟨e x, he⟩
  have hvx : C.jacquetMk ρ v.val = x := by
    apply e.injective
    exact congrArg Subtype.val hv
  rw [← hvx, kappaNormalizedJacquetEnd_mk, hfix v.val v.property]

end Columns

end Langlands.BaseChange
