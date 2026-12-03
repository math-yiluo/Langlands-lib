import Langlands.Analysis.Local.CompactOpenIndexHaarProof
import Langlands.Representation.Aubert.General.OppositeCellCompression

/-! # The volume-normalized class of an opposite cell -/

noncomputable section

open CategoryTheory MeasureTheory
open scoped NNReal ENNReal

namespace Langlands.Aubert.General

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {P M N U : Subgroup G}
  (h : IsSemidirectDecomposition P M N) (hN : IsClosed (N : Set G))
  (hU : IsClosed (U : Set G)) (hMU : M ≤ Subgroup.normalizer (U : Set G))
  (A : SmoothRep.{0, u, u} ℂ M)

private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

variable (μ : Measure U) [μ.IsHaarMeasure]

private abbrev radicalIntersection (K : OpenSubgroup G) : Subgroup U :=
  K.toSubgroup.subgroupOf U

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem isOpen_radicalIntersection (K : OpenSubgroup G) :
    IsOpen (radicalIntersection (U := U) K : Set U) :=
  K.isOpen.preimage continuous_subtype_val

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
include hU in
private theorem isCompact_radicalIntersection (K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) : IsCompact (radicalIntersection (U := U) K : Set U) := by
  have he : (Subtype.val : U → G) '' (radicalIntersection (U := U) K : Set U) =
      (K : Set G) ∩ (U : Set G) := by
    ext x
    exact ⟨fun ⟨y, hy, hx⟩ => ⟨hx ▸ hy, hx ▸ y.property⟩,
      fun hx => ⟨⟨x, hx.2⟩, hx.1, rfl⟩⟩
  rw [Subtype.isCompact_iff, he]
  exact hK.inter_right hU

/-- In the normalization of a cell function, the denominator is the Haar
volume of the intersection of its level with the opposite radical. -/
def oppositeCellVolume (K : OpenSubgroup G) : ℂ :=
  ((μ (radicalIntersection (U := U) K : Set U)).toReal : ℂ)

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
include hU in
theorem oppositeCellVolume_ne_zero (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    oppositeCellVolume μ K ≠ 0 := by
  have hpos := (isOpen_radicalIntersection (U := U) K).measure_pos μ
    ⟨1, (radicalIntersection (U := U) K).one_mem⟩
  have htop : μ (radicalIntersection (U := U) K : Set U) ≠ ∞ :=
    (isCompact_radicalIntersection hU K hK).measure_lt_top.ne
  unfold oppositeCellVolume
  exact_mod_cast (ENNReal.toReal_pos hpos.ne' htop).ne'

omit [LocallyCompactSpace G] in
include hU in
private theorem volume_eq_index_mul {L K : OpenSubgroup G} (hLK : L ≤ K)
    (hK : IsCompact (K : Set G))
    [Fintype (↥(K.toSubgroup ⊓ U) ⧸ L.toSubgroup.subgroupOf (K.toSubgroup ⊓ U))] :
    oppositeCellVolume μ K =
      (Fintype.card (↥(K.toSubgroup ⊓ U) ⧸
        L.toSubgroup.subgroupOf (K.toSubgroup ⊓ U)) : ℂ) * oppositeCellVolume μ L := by
  let e : ↥(K.toSubgroup ⊓ U) ≃* radicalIntersection (U := U) K :=
    { toFun := fun x => ⟨⟨x.val, x.property.2⟩, x.property.1⟩
      invFun := fun x => ⟨x.val.val, x.property, x.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  have he : (L.toSubgroup.subgroupOf (K.toSubgroup ⊓ U)).index =
      (radicalIntersection (U := U) L).relIndex (radicalIntersection (U := U) K) :=
    Subgroup.index_comap_of_surjective
      ((radicalIntersection (U := U) L).subgroupOf (radicalIntersection (U := U) K))
      (f := e.toMonoidHom) e.surjective
  have hm := Haar.relIndex_mul_measure μ (radicalIntersection (U := U) K)
    (radicalIntersection (U := U) L) (isCompact_radicalIntersection hU K hK)
    (isOpen_radicalIntersection K) (isOpen_radicalIntersection L) (fun _ hx => hLK hx)
  have h := congrArg ENNReal.toReal hm.symm
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← he, Subgroup.index,
    Nat.card_eq_fintype_card] at h
  unfold oppositeCellVolume
  exact_mod_cast h

local notation "X" => Functor.obj (normalizedInductionFunctor h hN) A
local notation "J" => normalizedJacquetFunctor U M hU hMU
local notation "Fixed" K => fixedVectors (inducingRepresentation h hN A)
  (OpenSubgroup.toSubgroup (Induction.conjOpenSubgroup P K 1))

private def volumeNormalizedClass (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (t : A) (ht : t ∈ Fixed K) : (J).obj X :=
  (oppositeCellVolume μ K)⁻¹ • Jacquet.Localization.mk (X).representation U 1
    (cellFunction h hN A K hK t ht)

private theorem volumeNormalizedClass_eq_of_le
    (hPU : ∀ x : G, x ∈ P → x ∈ U → x = 1)
    {L K : OpenSubgroup G} (hLK : L ≤ K)
    (hL : IsCompact (L : Set G)) (hK : IsCompact (K : Set G))
    (hfacL : IsOppositeCellLevel P U L) (hfacK : IsOppositeCellLevel P U K)
    (t : A) (htL : t ∈ Fixed L) (htK : t ∈ Fixed K) :
    volumeNormalizedClass h hN hU hMU A μ K hK t htK =
      volumeNormalizedClass h hN hU hMU A μ L hL t htL := by
  classical
  let Q := ↥(K.toSubgroup ⊓ U) ⧸ L.toSubgroup.subgroupOf (K.toSubgroup ⊓ U)
  let : CompactSpace ↥(K.toSubgroup ⊓ U) := isCompact_iff_compactSpace.mp (by
    rw [Subgroup.coe_inf]
    exact hK.inter_right hU)
  let : Finite Q := Subgroup.quotient_finite_of_isOpen _
    (Subgroup.subgroupOf_isOpen _ _ L.isOpen)
  let : Fintype Q := Fintype.ofFinite Q
  let f := cellFunction h hN A L hL t htL
  let q := Jacquet.Localization.mk (X).representation U 1
  have hterm (i : Q) :
      q ((X).representation ((Quotient.out i : ↥(K.toSubgroup ⊓ U)) : G) f) = q f := by
    have he := Jacquet.Localization.mk_apply_subgroup (X).representation U 1
      ⟨(Quotient.out i : ↥(K.toSubgroup ⊓ U)), (Quotient.out i).property.2⟩ f
    simpa only [MonoidHom.one_apply, Units.val_one, one_smul] using he
  have hmass := volume_eq_index_mul hU μ hLK hK
  have hn : (Fintype.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold volumeNormalizedClass
  rw [cellFunction_eq_sum A hPU hLK hL hK hfacL hfacK t htL htK, map_sum,
    Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, hmass, smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hn, mul_one]

variable (hproj : Continuous h.projection)
  (hPU : ∀ x : G, x ∈ P → x ∈ U → x = 1)
  (hcof : ∀ W : OpenSubgroup G, ∃ K : OpenSubgroup G,
    IsCompact (K : Set G) ∧ IsOppositeCellLevel P U K ∧ K ≤ W)

include hproj hcof in
private theorem exists_level (t : A) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ IsOppositeCellLevel P U K ∧
      t ∈ Fixed K := by
  obtain ⟨W, hW⟩ := exists_openSubgroup_forall_mem_fixedVectors (hU := hN) hproj A t
  obtain ⟨K, hK, hf, hKW⟩ := hcof W
  exact ⟨K, hK, hf, hW K hKW⟩

private def cellClass (t : A) : (J).obj X :=
  let p := exists_level h hN A hproj hcof t
  volumeNormalizedClass h hN hU hMU A μ p.choose p.choose_spec.1 t p.choose_spec.2.2

include hPU in
private theorem cellClass_eq (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (hfac : IsOppositeCellLevel P U K) (t : A) (ht : t ∈ Fixed K) :
    cellClass h hN hU hMU A μ hproj hcof t =
      volumeNormalizedClass h hN hU hMU A μ K hK t ht := by
  let p := exists_level h hN A hproj hcof t
  obtain ⟨L, hL, hfacL, hLle⟩ := hcof (p.choose ⊓ K)
  have hLp : L ≤ p.choose := hLle.trans inf_le_left
  have hLK : L ≤ K := hLle.trans inf_le_right
  let htL := cell_fixed_of_level_le h hN A hLK ht
  exact (volumeNormalizedClass_eq_of_le h hN hU hMU A μ hPU hLp hL p.choose_spec.1
    hfacL p.choose_spec.2.1 t htL p.choose_spec.2.2).trans
      (volumeNormalizedClass_eq_of_le h hN hU hMU A μ hPU hLK hL hK hfacL hfac t htL ht).symm

private def cellClassLinear : A →ₗ[ℂ] (J).obj X where
  toFun := cellClass h hN hU hMU A μ hproj hcof
  map_add' s t := by
    obtain ⟨Ws, hs⟩ := exists_openSubgroup_forall_mem_fixedVectors (hU := hN) hproj A s
    obtain ⟨Wt, ht⟩ := exists_openSubgroup_forall_mem_fixedVectors (hU := hN) hproj A t
    obtain ⟨K, hK, hfac, hKW⟩ := hcof (Ws ⊓ Wt)
    have hsf := hs K (hKW.trans inf_le_left)
    have htf := ht K (hKW.trans inf_le_right)
    rw [cellClass_eq h hN hU hMU A μ hproj hPU hcof K hK hfac (s + t)
          (Submodule.add_mem _ hsf htf),
        cellClass_eq h hN hU hMU A μ hproj hPU hcof K hK hfac s hsf,
        cellClass_eq h hN hU hMU A μ hproj hPU hcof K hK hfac t htf]
    unfold volumeNormalizedClass
    rw [cellFunction_add h hN A K hK s t hsf htf, map_add, smul_add]
    rfl
  map_smul' c t := by
    obtain ⟨K, hK, hfac, ht⟩ := exists_level h hN A hproj hcof t
    change cellClass h hN hU hMU A μ hproj hcof (c • t) =
      c • cellClass h hN hU hMU A μ hproj hcof t
    rw [cellClass_eq h hN hU hMU A μ hproj hPU hcof K hK hfac (c • t)
        (Submodule.smul_mem _ c ht),
      cellClass_eq h hN hU hMU A μ hproj hPU hcof K hK hfac t ht]
    unfold volumeNormalizedClass
    rw [cellFunction_smul h hN A K hK t c ht (Submodule.smul_mem _ c ht), map_smul, smul_comm]
    rfl

/-- Conjugate a compact open level by the same element which translates its
section. -/
private def conjugateLevel (a : G) (K : OpenSubgroup G) : OpenSubgroup G :=
  K.comap (MulAut.conj a⁻¹).toMonoidHom (IsTopologicalGroup.continuous_conj a⁻¹)

omit [LocallyCompactSpace G] in
private theorem mem_conjugateLevel (a : G) (K : OpenSubgroup G) (x : G) :
    x ∈ conjugateLevel a K ↔ a⁻¹ * x * a ∈ K := by
  simp [conjugateLevel]

omit [LocallyCompactSpace G] in
private theorem conjugateLevel_compact (a : G) (K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) : IsCompact (conjugateLevel a K : Set G) := by
  have he : (conjugateLevel a K : Set G) = (fun x => a * x * a⁻¹) '' (K : Set G) := by
    ext x
    rw [SetLike.mem_coe, mem_conjugateLevel]
    constructor
    · intro hx
      exact ⟨a⁻¹ * x * a, hx, by group⟩
    · rintro ⟨y, hy, rfl⟩
      have he : a⁻¹ * (a * y * a⁻¹) * a = y := by group
      rw [he]
      exact hy
  rw [he]
  exact hK.image ((continuous_const.mul continuous_id).mul continuous_const)

omit [LocallyCompactSpace G] in
private theorem conjugateLevel_factor (a : P) (ha : a.val ∈ Subgroup.normalizer (U : Set G))
    (K : OpenSubgroup G) (hK : IsOppositeCellLevel P U K) :
    IsOppositeCellLevel P U (conjugateLevel a.val K) := by
  intro x hx
  obtain ⟨p, hp, u, hu, huK, hxu⟩ := hK _ ((mem_conjugateLevel _ _ _).mp hx)
  refine ⟨a.val * p * a.val⁻¹, P.mul_mem (P.mul_mem a.property hp) (P.inv_mem a.property),
    a.val * u * a.val⁻¹, (Subgroup.mem_normalizer_iff.mp ha u).mp hu, ?_, ?_⟩
  · apply (mem_conjugateLevel _ _ _).mpr
    convert huK using 1
    group
  · calc
      x = a.val * (a.val⁻¹ * x * a.val) * a.val⁻¹ := by group
      _ = _ := by rw [hxu]; group

private theorem conjugateLevel_fixed (a : P) (K : OpenSubgroup G)
    (t : A) (ht : t ∈ Fixed K) :
    inducingRepresentation h hN A a t ∈ Fixed (conjugateLevel a.val K) := by
  intro p
  let b : P := a⁻¹ * p.val * a
  have hb : b ∈ Induction.conjOpenSubgroup P K 1 := by
    have hp := Induction.mem_conjOpenSubgroup.mp p.property
    have hpk : (p.val : G) ∈ conjugateLevel a.val K := by simpa only [inv_one, one_mul, mul_one] using hp
    apply Induction.mem_conjOpenSubgroup.mpr
    rw [inv_one, one_mul, mul_one]
    change a.val⁻¹ * (p.val : G) * a.val ∈ K
    exact (mem_conjugateLevel _ _ _).mp hpk
  let π := inducingRepresentation h hN A
  change π p.val (π a t) = π a t
  have he : p.val * a = a * b := by dsimp [b]; group
  rw [← Module.End.mul_apply, ← map_mul, he, map_mul, Module.End.mul_apply]
  exact congrArg (π a) (ht ⟨b, hb⟩)

private theorem translate_cellFunction (a : P) (K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) (t : A) (ht : t ∈ Fixed K) :
    (X).representation a.val (cellFunction h hN A K hK t ht) =
      cellFunction h hN A (conjugateLevel a.val K) (conjugateLevel_compact a.val K hK)
        (inducingRepresentation h hN A a t) (conjugateLevel_fixed h hN A a K t ht) := by
  let L := conjugateLevel a.val K
  apply Induction.FiniteProductTensorBijective.smoothFunctions_ext
  intro x
  change Induction.eval P (inducingRepresentation h hN A)
      (cellFunction h hN A K hK t ht) (x * a.val) =
    Induction.eval P (inducingRepresentation h hN A)
      (cellFunction h hN A L (conjugateLevel_compact a.val K hK)
        (inducingRepresentation h hN A a t) (conjugateLevel_fixed h hN A a K t ht)) x
  by_cases hx : ∃ p : P, ∃ l : L, x = p.val * l.val
  · obtain ⟨p, l, rfl⟩ := hx
    let k : K := ⟨a.val⁻¹ * l.val * a.val, (mem_conjugateLevel _ _ _).mp l.property⟩
    have he : p.val * l.val * a.val = (p * a).val * k.val := by
      change p.val * l.val * a.val = (p.val * a.val) * (a.val⁻¹ * l.val * a.val)
      group
    rw [he, cellFunction_apply, cellFunction_apply, map_mul, Module.End.mul_apply]
  · have hn : ¬ ∃ p : P, ∃ k : K, x * a.val = p.val * k.val := by
      rintro ⟨p, k, hk⟩
      have hkl : a.val * k.val * a.val⁻¹ ∈ L := by
        apply (mem_conjugateLevel _ _ _).mpr
        convert k.property using 1
        group
      refine hx ⟨p * a⁻¹, ⟨_, hkl⟩, ?_⟩
      calc
        x = x * a.val * a.val⁻¹ := by group
        _ = _ := by
          rw [hk]
          change p.val * k.val * a.val⁻¹ = (p.val * a.val⁻¹) * (a.val * k.val * a.val⁻¹)
          group
    rw [cellFunction_eq_zero A K hK _ ht _ hn, cellFunction_eq_zero A L _ _ _ _ hx]

variable [μ.Regular]

private theorem volume_conjugateLevel (m : M) (K : OpenSubgroup G) :
    oppositeCellVolume μ (conjugateLevel m.val K) =
      ((Jacquet.complexCharacter (HaarModulus.closedRestrictCharacter U hU M hMU) m : ℂˣ) : ℂ) *
        oppositeCellVolume μ K := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let α := HaarModulus.normalizerConj U (Subgroup.inclusion hMU m)
  have himage : α '' (radicalIntersection (U := U) K : Set U) =
      (radicalIntersection (U := U) (conjugateLevel m.val K) : Set U) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change m.val * y.val * m.val⁻¹ ∈ conjugateLevel m.val K
      apply (mem_conjugateLevel _ _ _).mpr
      have he : m.val⁻¹ * (m.val * y.val * m.val⁻¹) * m.val = y.val := by group
      rw [he]
      exact hy
    · intro hx
      refine ⟨α.symm x, ?_, α.apply_symm_apply x⟩
      change m.val⁻¹ * x.val * m.val ∈ K
      exact (mem_conjugateLevel _ _ _).mp hx
  have hscale := congrArg (fun ν : Measure U => ν (radicalIntersection (U := U) K : Set U))
    (mulEquivHaarChar_smul_eq_comap μ α)
  rw [show (⇑α : U → U) = ⇑α.toHomeomorph.toMeasurableEquiv from rfl] at hscale
  rw [Measure.smul_apply,
    α.toHomeomorph.toMeasurableEquiv.measurableEmbedding.comap_apply] at hscale
  change (mulEquivHaarChar α : ℝ≥0∞) * μ (radicalIntersection (U := U) K : Set U) =
    μ (α '' (radicalIntersection (U := U) K : Set U)) at hscale
  rw [himage] at hscale
  have he := congrArg ENNReal.toReal hscale.symm
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at he
  change ((μ (radicalIntersection (U := U) (conjugateLevel m.val K) : Set U)).toReal : ℂ) =
    (((mulEquivHaarChar α : ℝ≥0) : ℝ) : ℂ) *
      ((μ (radicalIntersection (U := U) K : Set U)).toReal : ℂ)
  exact_mod_cast he

set_option maxHeartbeats 1300000 in
/-- With the opposite modulus balance, the classes of the identity-centered cell
sections give a normalized Levi intertwiner into the opposite Jacquet module. -/
def oppositeCellClassHom
    (hmod : ∀ m : M,
      ((HaarModulus.closedInverseHalfCharacter U hU M hMU m : ℂˣ) : ℂ) *
      ((HaarModulus.closedHalfCharacter N hN P h.le_normalizer
        ⟨m, h.levi_le m.property⟩ : ℂˣ) : ℂ) *
      ((Jacquet.complexCharacter (HaarModulus.closedRestrictCharacter U hU M hMU) m :
        ℂˣ) : ℂ) = 1) : A ⟶ (J).obj X :=
  SmoothRep.ofHom
    { toLinearMap := cellClassLinear h hN hU hMU A μ hproj hPU hcof
      isIntertwining' := fun m => LinearMap.ext fun t => by
        let a : P := ⟨m, h.levi_le m.property⟩
        let F := cellClassLinear h hN hU hMU A μ hproj hPU hcof
        obtain ⟨K, hK, hfac, ht⟩ := exists_level h hN A hproj hcof t
        let L := conjugateLevel a.val K
        let hL := conjugateLevel_compact a.val K hK
        let t' := inducingRepresentation h hN A a t
        let ht' := conjugateLevel_fixed h hN A a K t ht
        let wk := oppositeCellVolume μ K
        let wl := oppositeCellVolume μ L
        let d := ((HaarModulus.closedHalfCharacter N hN P h.le_normalizer a : ℂˣ) : ℂ)
        let e := ((HaarModulus.closedInverseHalfCharacter U hU M hMU m : ℂˣ) : ℂ)
        let δ := ((Jacquet.complexCharacter
          (HaarModulus.closedRestrictCharacter U hU M hMU) m : ℂˣ) : ℂ)
        let y : (J).obj X := Jacquet.Localization.mk (X).representation U 1
          (cellFunction h hN A L hL t' ht')
        have hFt : F t = volumeNormalizedClass h hN hU hMU A μ K hK t ht :=
          cellClass_eq h hN hU hMU A μ hproj hPU hcof K hK hfac t ht
        have hFt' : F t' = wl⁻¹ • y :=
          cellClass_eq h hN hU hMU A μ hproj hPU hcof L hL
            (conjugateLevel_factor a (hMU m.property) K hfac) t' ht'
        have htval : t' = d • A.representation m t := by
          change d • A.representation (h.projection a) t = _
          rw [h.projection_levi]
        have hwl : wl = δ * wk := volume_conjugateLevel hU hMU μ m K
        have hd : d ≠ 0 := Units.ne_zero _
        have hcoef : d⁻¹ * wl⁻¹ = wk⁻¹ * e := by
          have he : e * (d * δ) = 1 := by rw [← mul_assoc]; exact hmod m
          have he0 : e ≠ 0 := Units.ne_zero _
          have hde : d * δ = e⁻¹ := by
            calc
              d * δ = e⁻¹ * (e * (d * δ)) := by
                rw [← mul_assoc, inv_mul_cancel₀ he0, one_mul]
              _ = e⁻¹ := by rw [he, mul_one]
          calc
            d⁻¹ * wl⁻¹ = ((d * δ) * wk)⁻¹ := by
              rw [hwl]
              simp only [mul_inv_rev]
              exact (mul_left_comm d⁻¹ wk⁻¹ δ⁻¹).trans
                (congrArg (wk⁻¹ * ·) (mul_comm d⁻¹ δ⁻¹))
            _ = wk⁻¹ * e := by rw [hde, mul_inv_rev, inv_inv]
        change F (A.representation m t) = ((J).obj X).representation m (F t)
        calc
          F (A.representation m t) = d⁻¹ • F t' := by
            rw [htval, map_smul, smul_smul, inv_mul_cancel₀ hd, one_smul]
          _ = (wk⁻¹ * e) • y := by rw [hFt', smul_smul, hcoef]
          _ = _ := by
            let v := cellFunction h hN A K hK t ht
            let k : (J).obj X := Jacquet.Localization.mk (X).representation U 1 v
            rw [hFt]
            change (wk⁻¹ * e) • y = ((J).obj X).representation m (wk⁻¹ • k)
            have hact : ((J).obj X).representation m k = e • y := by
              change e • (show (J).obj X from Jacquet.Localization.mk (X).representation U 1
                ((X).representation a.val v)) = e • y
              rw [show (X).representation a.val v = cellFunction h hN A L hL t' ht' from
                translate_cellFunction h hN A a K hK t ht]
            rw [map_smul, hact, smul_smul] }

/-- At any compact open level with opposite factorization, the map takes a fixed
vector to the class of its cell divided by the volume of the radical part. -/
theorem oppositeCellClassHom_apply
    (hmod : ∀ m : M,
      ((HaarModulus.closedInverseHalfCharacter U hU M hMU m : ℂˣ) : ℂ) *
      ((HaarModulus.closedHalfCharacter N hN P h.le_normalizer
        ⟨m, h.levi_le m.property⟩ : ℂˣ) : ℂ) *
      ((Jacquet.complexCharacter (HaarModulus.closedRestrictCharacter U hU M hMU) m :
        ℂˣ) : ℂ) = 1)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (hfac : IsOppositeCellLevel P U K) (t : A) (ht : t ∈ Fixed K) :
    SmoothRep.hom (oppositeCellClassHom h hN hU hMU A μ hproj hPU hcof hmod) t =
      (oppositeCellVolume μ K)⁻¹ • Jacquet.Localization.mk (X).representation U 1
        (cellFunction h hN A K hK t ht) :=
  cellClass_eq h hN hU hMU A μ hproj hPU hcof K hK hfac t ht

end Langlands.Aubert.General
