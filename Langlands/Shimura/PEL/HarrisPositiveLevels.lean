import Langlands.Shimura.PEL.HarrisDomainMultiplierSign
import Langlands.Shimura.LevelComponents
import Langlands.Shimura.Unitary.HarrisLevels

/-! # Positive representatives of the actual Harris levels -/

noncomputable section

open NumberField _root_.Algebra Topology
open scoped Classical

namespace Langlands.Shimura.HarrisSignatureCharts

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [IsScalarTower ℚ E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "Gℚ" => D.rationalInvolution.similitudes
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "Gℝ" => HarrisRealGroup n (E →+* ℝ) C.distinguished
local notation "νℚ" => D.rationalInvolution.multiplier
set_option quotPrecheck false in
local notation "νℝ" => (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).multiplier
local notation "ι" => D.rationalInvolution.finiteAdelicDiagonal
local notation "K∞" => harrisKInfinity n (E →+* ℝ) C.distinguished

/-- The subgroup of rational similitudes of positive multiplier. -/
def positiveRationalSubgroup : Subgroup Gℚ where
  carrier := {g | 0 < (νℚ g : ℚ)}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    change 0 < (νℚ (g * h) : ℚ)
    rw [map_mul, Units.val_mul]
    exact mul_pos hg hh
  inv_mem' {g} hg := by
    change 0 < (νℚ g⁻¹ : ℚ)
    rw [map_inv, Units.val_inv_eq_inv_val]
    exact inv_pos.mpr hg

section Domain

variable {τ : SecondKindInvolution E F A}
  (H : HarrisSignatureCharts τ n Φ)

/-- The part of the actual domain with a positive real representative. -/
def positiveDomainSet : Set H.Domain :=
  {x | ∃ g : HarrisRealGroup n (E →+* ℝ) H.distinguished,
    0 < ((harrisArchimedeanInvolution n (E →+* ℝ) H.distinguished).multiplier g : ℝ) ∧
      (QuotientGroup.mk g : H.Domain) = x}

/-- The open subspace of the actual domain used by positively polarized forms. -/
abbrev PositiveDomain := H.positiveDomainSet

end Domain

omit [NumberField E] [IsScalarTower ℚ E F] [IsScalarTower E F A] [Algebra ℚ A]
  [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
theorem mem_positiveDomainSet_mk (g : Gℝ) :
    (QuotientGroup.mk g : C.Domain) ∈ C.positiveDomainSet ↔ 0 < (νℝ g : ℝ) := by
  constructor
  · rintro ⟨a, ha, he⟩
    have hmem : g⁻¹ * a ∈ K∞ := QuotientGroup.eq.mp he.symm
    have hpos := harrisKInfinity_multiplier_pos n (E →+* ℝ) C.distinguished
      (lt_trans Nat.zero_lt_one D.rank_gt_one) ⟨g⁻¹ * a, hmem⟩
    change 0 < (νℝ (g⁻¹ * a) : ℝ) at hpos
    rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val] at hpos
    exact inv_pos.mp (pos_of_mul_pos_left hpos ha.le)
  · exact fun hg => ⟨g, hg, rfl⟩

omit [NumberField E] [IsScalarTower ℚ E F] [IsScalarTower E F A] [Algebra ℚ A]
  [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
theorem isOpen_positiveDomainSet : IsOpen C.positiveDomainSet := by
  refine (QuotientGroup.isQuotientMap_mk K∞).isOpen_preimage.mp ?_
  have he : (QuotientGroup.mk : Gℝ → C.Domain) ⁻¹' C.positiveDomainSet =
      {g : Gℝ | 0 < (νℝ g : ℝ)} := by
    ext g
    exact C.mem_positiveDomainSet_mk D g
  have h2 : IsOpen {g : Gℝ | 0 < (νℝ g : ℝ)} := isOpen_lt continuous_const
    (Units.continuous_val.comp (continuous_snd.comp continuous_subtype_val))
  rw [← he] at h2
  exact h2

omit [IsScalarTower ℚ E F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
theorem smul_mem_positiveDomainSet_iff {x : C.Domain} (hx : x ∈ C.positiveDomainSet) (g : Gℚ) :
    g • x ∈ C.positiveDomainSet ↔ g ∈ positiveRationalSubgroup D := by
  obtain ⟨a, ha, rfl⟩ := hx
  change (QuotientGroup.mk (C.rationalMap g * a) : C.Domain) ∈ C.positiveDomainSet ↔ _
  rw [C.mem_positiveDomainSet_mk D, map_mul, Units.val_mul]
  have hg : (νℝ (C.rationalMap g) : ℝ) = ((νℚ g : ℚ) : ℝ) :=
    congrArg Units.val (C.rationalMap_multiplier g)
  rw [hg]
  change 0 < ((νℚ g : ℚ) : ℝ) * (νℝ a : ℝ) ↔ 0 < (νℚ g : ℚ)
  rw [mul_pos_iff_of_pos_right ha]
  exact Rat.cast_pos

instance : MulAction (positiveRationalSubgroup D) C.PositiveDomain where
  smul g x := ⟨(g : Gℚ) • x.val, (C.smul_mem_positiveDomainSet_iff D x.property g.val).2 g.property⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul g h x := Subtype.ext (mul_smul (g : Gℚ) (h : Gℚ) x.val)

set_option quotPrecheck false in
local notation "ι₊" => (ι).comp (positiveRationalSubgroup D).subtype

/-- The double quotient with positive real representatives and positive
rational changes of basis. -/
abbrev PositiveLevelSpace (K : Subgroup Gf) :=
  LevelSpace (X := C.PositiveDomain) ι₊ K

/-- Include the positive double quotient in the actual level. -/
def positiveLevelMap (K : Subgroup Gf) :
    C.PositiveLevelSpace D K → LevelSpace (X := C.Domain) ι K :=
  Quotient.lift (fun p : C.PositiveDomain × Gf => LevelSpace.mk K (p.1.val, p.2))
    (fun p q h => by
      obtain ⟨g, k, hk, hx, hg⟩ := h
      exact (LevelSpace.mk_eq_mk K _ _).mpr ⟨g.val, k, hk, congrArg Subtype.val hx, hg⟩)

theorem positiveLevelMap_injective (K : Subgroup Gf) :
    Function.Injective (C.positiveLevelMap D K) := by
  intro x y heq
  induction x using Quotient.inductionOn with
  | _ p =>
    induction y using Quotient.inductionOn with
    | _ q =>
      change @LevelSpace.mk _ _ C.Domain _ _ _ ι K (p.1.val, p.2) = LevelSpace.mk K (q.1.val, q.2) at heq
      obtain ⟨g, k, hk, hx, hg⟩ := (LevelSpace.mk_eq_mk K _ _).mp heq
      have hpos : g ∈ positiveRationalSubgroup D :=
        (C.smul_mem_positiveDomainSet_iff D p.1.property g).1 (hx ▸ q.1.property)
      exact Quotient.sound ⟨⟨g, hpos⟩, k, hk, Subtype.ext hx, hg⟩

/-- The rational sign correction makes the positive representatives
surject onto the full actual level. -/
theorem positiveLevelMap_surjective (K : Subgroup Gf) (harith : PEL.HarrisFormArithmeticStatement D) :
    Function.Surjective (C.positiveLevelMap D K) := by
  intro y
  induction y using Quotient.inductionOn with
  | _ y =>
    obtain ⟨x, b⟩ := y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    by_cases hpos : 0 < (νℝ a : ℝ)
    · exact ⟨LevelSpace.mk K (⟨QuotientGroup.mk a,
        (C.mem_positiveDomainSet_mk D a).2 hpos⟩, b), rfl⟩
    have hneg : (νℝ a : ℝ) < 0 := lt_of_le_of_ne (le_of_not_gt hpos) (νℝ a).ne_zero
    obtain ⟨g, hg⟩ := D.exists_rational_negative_of_real_negative C harith a hneg
    have hg' : (νℝ (C.rationalMap g) : ℝ) < 0 := by
      rw [C.rationalMap_multiplier]
      show ((νℚ g : ℚ) : ℝ) < 0
      exact_mod_cast hg
    have hp : 0 < (νℝ (C.rationalMap g * a) : ℝ) := by
      rw [map_mul, Units.val_mul]
      exact mul_pos_of_neg_of_neg hg' hneg
    let p : C.PositiveDomain :=
      ⟨QuotientGroup.mk (C.rationalMap g * a), (C.mem_positiveDomainSet_mk D _).2 hp⟩
    refine ⟨LevelSpace.mk K (p, ι g * b), ?_⟩
    change @LevelSpace.mk _ _ C.Domain _ _ _ ι K (p.val, ι g * b) =
      @LevelSpace.mk _ _ C.Domain _ _ _ ι K ((show C.Domain from QuotientGroup.mk a), b)
    symm
    exact (LevelSpace.mk_eq_mk (X := C.Domain) K _ _).mpr ⟨g, 1, K.one_mem, rfl, (mul_one _).symm⟩

theorem continuous_positiveLevelMap (K : Subgroup Gf) : Continuous (C.positiveLevelMap D K) := by
  apply Continuous.quotient_lift
  exact (LevelSpace.continuous_mk K).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

theorem isOpenMap_positiveLevelMap (K : Subgroup Gf) : IsOpenMap (C.positiveLevelMap D K) := by
  let : ContinuousConstSMul Gℚ C.Domain :=
    ⟨fun γ => show Continuous (fun x : Gℝ ⧸ K∞ => C.rationalMap γ • x) from
      continuous_const_smul (C.rationalMap γ)⟩
  intro U hU
  let j : C.PositiveDomain × Gf → C.Domain × Gf := fun p => (p.1.val, p.2)
  let p : C.PositiveDomain × Gf → C.PositiveLevelSpace D K := LevelSpace.mk K
  let q : C.Domain × Gf → LevelSpace (X := C.Domain) ι K := LevelSpace.mk K
  have hj : IsOpenMap j := ((C.isOpen_positiveDomainSet D).isOpenMap_subtype_val).prodMap IsOpenMap.id
  have hq : IsOpenMap q := LevelSpace.isOpenMap_mk ι K
  have he : C.positiveLevelMap D K '' U = q '' (j '' (p ⁻¹' U)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, rfl⟩ := Quotient.exists_rep y
      exact ⟨j z, ⟨z, hy, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨p z, hz, rfl⟩
  rw [he]
  exact hq _ (hj _ (hU.preimage (LevelSpace.continuous_mk K)))

/-- The positive presentation is homeomorphic to the full actual level
space, with the original forward map of quotient representatives. -/
def positiveLevelHomeomorph (K : Subgroup Gf) (harith : PEL.HarrisFormArithmeticStatement D) :
    C.PositiveLevelSpace D K ≃ₜ LevelSpace (X := C.Domain) ι K :=
  (Equiv.ofBijective (C.positiveLevelMap D K)
    ⟨C.positiveLevelMap_injective D K, C.positiveLevelMap_surjective D K harith⟩).toHomeomorphOfContinuousOpen
      (C.continuous_positiveLevelMap D K) (C.isOpenMap_positiveLevelMap D K)

theorem positiveLevelMap_translate {K L : Subgroup Gf} (g : Gf)
    (hg : ∀ k ∈ K, g⁻¹ * k * g ∈ L) (x : C.PositiveLevelSpace D K) :
    C.positiveLevelMap D L (LevelSpace.translate g hg x) =
      LevelSpace.translate g hg (C.positiveLevelMap D K x) := by
  induction x using Quotient.inductionOn with
  | _ p => rfl

end Langlands.Shimura.HarrisSignatureCharts
