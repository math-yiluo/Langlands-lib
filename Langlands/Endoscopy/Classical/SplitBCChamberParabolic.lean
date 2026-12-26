import Langlands.Endoscopy.Classical.SplitBCJacquetCell
import Langlands.GroupScheme.Dynamic.GeneralLinear
import Langlands.Endoscopy.GenericIntertwining.LeftNormalized

/-! # Chamber parabolic subgroups of p-adic `Sp_{2n}` and `SO_{2n+1}` with a standard Levi

For a set of cuts `c`, the standard Levi subgroup `M_c` of `SplitBC.points b n F` is block
diagonal for the level sets of `cutLabel b c`. A chamber label is a self-dual integer label of
the coordinates with the same level sets. For a chamber label `lab`, the matrices of the group
that vanish at `(x, y)` whenever `lab y < lab x` form a parabolic subgroup with Levi component
`M_c`, whose unipotent radical consists of the matrices that are moreover the identity on the
diagonal label blocks. The label `cutLabel b c` gives back the standard parabolic subgroup.
-/

noncomputable section

namespace Langlands.Endoscopy.SplitBC

open SelfDualBlocks GenericIntertwining GenericIntertwining.CellCriteria
open Langlands.GroupScheme.GeneralLinear (blockParabolicSubgroup blockLeviSubgroup
  blockUnipotentSubgroup mem_blockParabolicSubgroup mem_blockLeviSubgroup
  mem_blockUnipotentSubgroup blockDiagonalPart blockDiagonalPart_apply blockDiagonalPart_one
  blockDiagonalPart_mul blockLeviProjection coe_blockLeviProjection blockUnipotent_iff)
open scoped _root_.Matrix Langlands.PadicField.CanonicalLocalField

universe u

/-! ### Weight blocks of a general linear group -/

section Blocks

variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Type*) [CommRing A] (e : ι → ℤ)

theorem blockDiagonalPart_of_mem_blockLeviSubgroup {g : Matrix.GeneralLinearGroup ι A}
    (hg : g ∈ blockLeviSubgroup A e) : blockDiagonalPart A e (g : Matrix ι ι A) = g := by
  ext i j
  rw [blockDiagonalPart_apply]
  split_ifs with h
  · rfl
  · exact (hg i j h).symm

theorem blockLeviSubgroup_le_blockParabolicSubgroup :
    blockLeviSubgroup A e ≤ blockParabolicSubgroup A e :=
  fun _ hg => (mem_blockParabolicSubgroup A e).2 fun i j h => hg i j h.ne

theorem blockUnipotentSubgroup_le_blockParabolicSubgroup :
    blockUnipotentSubgroup A e ≤ blockParabolicSubgroup A e :=
  fun g hg => ((blockUnipotent_iff A e (g : Matrix ι ι A)).1 hg).1

theorem blockLeviSubgroup_inf_blockUnipotentSubgroup :
    blockLeviSubgroup A e ⊓ blockUnipotentSubgroup A e = ⊥ := by
  rw [eq_bot_iff]
  rintro g ⟨hm, hu⟩
  rw [Subgroup.mem_bot]
  apply Units.ext
  ext i j
  by_cases h : e i = e j
  · exact hu i j h.le
  · rw [hm i j h, Units.val_one, Matrix.one_apply_ne fun hij => h (congrArg e hij)]

/-- The block parabolic subgroup normalizes its block unipotent subgroup. -/
theorem conj_mem_blockUnipotentSubgroup {p u : Matrix.GeneralLinearGroup ι A}
    (hp : p ∈ blockParabolicSubgroup A e) (hu : u ∈ blockUnipotentSubgroup A e) :
    p * u * p⁻¹ ∈ blockUnipotentSubgroup A e := by
  obtain ⟨hu₁, hu₂⟩ := (blockUnipotent_iff A e (u : Matrix ι ι A)).1 hu
  have hpi := (blockParabolicSubgroup A e).inv_mem hp
  have hpu : p * u ∈ blockParabolicSubgroup A e := (blockParabolicSubgroup A e).mul_mem hp hu₁
  refine (blockUnipotent_iff A e _).2 ⟨(blockParabolicSubgroup A e).mul_mem hpu hpi, ?_⟩
  rw [Units.val_mul, blockDiagonalPart_mul A e hpu hpi, Units.val_mul,
    blockDiagonalPart_mul A e hp hu₁, hu₂, Matrix.mul_one, ← blockDiagonalPart_mul A e hp hpi,
    ← Units.val_mul, mul_inv_cancel, Units.val_one, blockDiagonalPart_one]

/-- The block parabolic subgroup of any weight vector is the semidirect product of its block
Levi subgroup and its block unipotent subgroup. -/
theorem blockSemidirectDecomposition :
    Aubert.General.IsSemidirectDecomposition (blockParabolicSubgroup A e)
      (blockLeviSubgroup A e) (blockUnipotentSubgroup A e) := by
  refine ⟨blockLeviSubgroup_le_blockParabolicSubgroup A e,
    blockUnipotentSubgroup_le_blockParabolicSubgroup A e, ?_, ?_⟩
  · intro p hp
    rw [Subgroup.mem_normalizer_iff]
    intro u
    constructor
    · exact conj_mem_blockUnipotentSubgroup A e hp
    · intro h
      have := conj_mem_blockUnipotentSubgroup A e ((blockParabolicSubgroup A e).inv_mem hp) h
      simpa [mul_assoc] using this
  · apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    · rw [disjoint_iff_inf_le]
      rintro g ⟨hm, hu⟩
      have h1 : (g : Matrix.GeneralLinearGroup ι A) ∈
          blockLeviSubgroup A e ⊓ blockUnipotentSubgroup A e := ⟨hm, hu⟩
      rw [blockLeviSubgroup_inf_blockUnipotentSubgroup, Subgroup.mem_bot] at h1
      exact Subgroup.mem_bot.mpr (Subtype.ext h1)
    · apply Set.eq_univ_iff_forall.mpr
      intro g
      obtain ⟨m, hm⟩ : ∃ m, m = blockLeviProjection A e g := ⟨_, rfl⟩
      have hmval : (m : Matrix ι ι A) =
          blockDiagonalPart A e ((g : Matrix.GeneralLinearGroup ι A) : Matrix ι ι A) := by
        rw [hm, coe_blockLeviProjection]
      have hmL : m ∈ blockLeviSubgroup A e := fun i j h => by
        simp only [hmval, blockDiagonalPart_apply, h, ↓reduceIte]
      have hmP := blockLeviSubgroup_le_blockParabolicSubgroup A e hmL
      have hmi := (blockParabolicSubgroup A e).inv_mem hmP
      have hu : m⁻¹ * (g : Matrix.GeneralLinearGroup ι A) ∈ blockUnipotentSubgroup A e := by
        refine (blockUnipotent_iff A e _).2 ⟨(blockParabolicSubgroup A e).mul_mem hmi g.2, ?_⟩
        rw [Units.val_mul, blockDiagonalPart_mul A e hmi g.2,
          blockDiagonalPart_of_mem_blockLeviSubgroup A e ((blockLeviSubgroup A e).inv_mem hmL),
          ← hmval, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      exact ⟨⟨m, hmP⟩, hmL, ⟨m⁻¹ * g, (blockParabolicSubgroup A e).mul_mem hmi g.2⟩, hu,
        Subtype.ext (mul_inv_cancel_left m (g : Matrix.GeneralLinearGroup ι A))⟩

end Blocks

/-! ### Labelled block subgroups -/

section Labels

variable {N : ℕ} {R : Type u} [CommRing R] (lab : Fin N → ℤ)

/-- The block subgroups for the weight `-lab` are described by the label conditions of
`SelfDualBlocks`: vanishing below the label blocks. -/
theorem mem_blockParabolicSubgroup_neg_iff (g : GeneralLinear N R) :
    g ∈ blockParabolicSubgroup R (fun x => -lab x) ↔
      IsUpper lab (g : Matrix (Fin N) (Fin N) R) := by
  rw [mem_blockParabolicSubgroup]
  exact forall₂_congr fun x y => by rw [neg_lt_neg_iff]

theorem mem_blockLeviSubgroup_neg_iff (g : GeneralLinear N R) :
    g ∈ blockLeviSubgroup R (fun x => -lab x) ↔
      IsBlockDiagonal lab (g : Matrix (Fin N) (Fin N) R) := by
  rw [mem_blockLeviSubgroup]
  exact forall₂_congr fun x y => by rw [ne_eq, ne_eq, neg_inj]

theorem mem_blockUnipotentSubgroup_neg_iff (g : GeneralLinear N R) :
    g ∈ blockUnipotentSubgroup R (fun x => -lab x) ↔
      IsUpper lab (g : Matrix (Fin N) (Fin N) R) ∧
        IsUnitDiagonal lab (g : Matrix (Fin N) (Fin N) R) := by
  rw [mem_blockUnipotentSubgroup]
  constructor
  · intro h
    refine ⟨fun x y hxy => ?_, fun x y hxy => h x y (by rw [hxy])⟩
    rw [h x y (by omega), Matrix.one_apply_ne fun h' => by rw [h'] at hxy; exact lt_irrefl _ hxy]
  · rintro ⟨hU, hD⟩ x y hxy
    rcases (neg_le_neg_iff.mp hxy).lt_or_eq with h | h
    · rw [hU x y h, Matrix.one_apply_ne fun h' => by rw [h'] at h; exact lt_irrefl _ h]
    · exact hD x y h.symm

variable {lab} {J : GeneralLinear N R}

theorem twist_mem_blockLeviSubgroup_neg (hJ : IsReversing lab J) {g : GeneralLinear N R}
    (hg : g ∈ blockLeviSubgroup R (fun x => -lab x)) :
    SelfDualBlocks.twist J g ∈ blockLeviSubgroup R (fun x => -lab x) := by
  have hi := (mem_blockLeviSubgroup_neg_iff lab _).1 ((blockLeviSubgroup _ _).inv_mem hg)
  rw [mem_blockLeviSubgroup_neg_iff, SelfDualBlocks.twist_apply, Units.val_mul, Units.val_mul,
    GeneralLinear.inverseTranspose_coe]
  exact isBlockDiagonal_mul_mul hJ.2 hJ.1 (isBlockDiagonal_transpose hi)

theorem twist_mem_blockUnipotentSubgroup_neg (hJ : IsReversing lab J) {g : GeneralLinear N R}
    (hg : g ∈ blockUnipotentSubgroup R (fun x => -lab x)) :
    SelfDualBlocks.twist J g ∈ blockUnipotentSubgroup R (fun x => -lab x) := by
  obtain ⟨hU, hD⟩ :=
    (mem_blockUnipotentSubgroup_neg_iff lab _).1 ((blockUnipotentSubgroup _ _).inv_mem hg)
  have hJJ : ((J⁻¹ : GeneralLinear N R) : Matrix (Fin N) (Fin N) R) *
      (J : Matrix (Fin N) (Fin N) R) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [mem_blockUnipotentSubgroup_neg_iff, SelfDualBlocks.twist_apply, Units.val_mul, Units.val_mul,
    GeneralLinear.inverseTranspose_coe]
  exact ⟨isUpper_mul_mul hJ.2 hJ.1 (isLower_transpose hU),
    isUnitDiagonal_mul_mul hJ.2 hJ.1 hJJ (isUnitDiagonal_transpose hD)⟩

end Labels

/-! ### Chamber labels and chamber parabolic subgroups -/

variable {b : Family} {n : ℕ}

/-- A chamber label for the cuts `c`: a self-dual integer label of the coordinates whose level
sets are those of `cutLabel b c`. -/
def IsChamberLabel (c : EvenOrthogonal.Cuts n) (lab : Index b n → ℤ) : Prop :=
  IsSelfDual lab ∧ ∀ x y, lab x = lab y ↔ cutLabel b c x = cutLabel b c y

/-- The standard label is a chamber label. -/
theorem isChamberLabel_cutLabel (c : EvenOrthogonal.Cuts n) :
    IsChamberLabel c (cutLabel b c) :=
  ⟨cutLabel_isSelfDual c, fun _ _ => Iff.rfl⟩

theorem blockUnipotentSubgroup_neg_le_detCut (F : Type u) [Field F] (lab : Index b n → ℤ) :
    blockUnipotentSubgroup F (fun x => -lab x) ≤ detCut b n F := by
  intro g hg
  obtain ⟨hU, hD⟩ := (mem_blockUnipotentSubgroup_neg_iff lab g).1 hg
  unfold detCut
  split_ifs
  · rw [MonoidHom.mem_ker]
    ext
    rw [Matrix.GeneralLinearGroup.val_det_apply, det_eq_one_of_isUpper hU hD]
    rfl
  · trivial

/-- For a self-dual label, the group is factor closed for the block Levi and block unipotent
subgroups of the label. -/
theorem factorClosed_blockLeviSubgroup_neg (F : Type u) [Field F] {lab : Index b n → ℤ}
    (hlab : IsSelfDual lab) :
    FactorClosed (points b n F) (blockLeviSubgroup F (fun x => -lab x))
      (blockUnipotentSubgroup F (fun x => -lab x)) := by
  have hJ : IsReversing lab (gramUnit b n F) := monomial_isReversing _ _ fun y => hlab y
  exact factorClosed_of_fixed (SelfDualBlocks.twist (gramUnit b n F)) (detCut b n F) mem_points_iff
    (fun _ ha => twist_mem_blockLeviSubgroup_neg hJ ha)
    (fun _ hb => twist_mem_blockUnipotentSubgroup_neg hJ hb)
    (blockLeviSubgroup_inf_blockUnipotentSubgroup F _)
    (blockUnipotentSubgroup_neg_le_detCut F lab)

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

open scoped PadicPoints

/-- The matrices of the group vanishing at `(x, y)` whenever `lab y < lab x`. -/
def labelParabolic (lab : Index b n → ℤ) : Subgroup (points b n F.Carrier) :=
  (blockParabolicSubgroup F.Carrier (fun x => -lab x)).comap (points b n F.Carrier).subtype

/-- The matrices of the group vanishing at `(x, y)` whenever `lab x ≠ lab y`. -/
def labelLevi (lab : Index b n → ℤ) : Subgroup (points b n F.Carrier) :=
  (blockLeviSubgroup F.Carrier (fun x => -lab x)).comap (points b n F.Carrier).subtype

/-- The matrices of `labelParabolic F lab` that are the identity on the diagonal label
blocks. -/
def labelUnipotent (lab : Index b n → ℤ) : Subgroup (points b n F.Carrier) :=
  (blockUnipotentSubgroup F.Carrier (fun x => -lab x)).comap (points b n F.Carrier).subtype

variable {F}

theorem mem_labelParabolic_iff {lab : Index b n → ℤ} (g : points b n F.Carrier) :
    g ∈ labelParabolic F lab ↔
      IsUpper lab ((g : GeneralLinear (size b n) F.Carrier) : Mat b n F.Carrier) :=
  mem_blockParabolicSubgroup_neg_iff lab _

theorem mem_labelLevi_iff {lab : Index b n → ℤ} (g : points b n F.Carrier) :
    g ∈ labelLevi F lab ↔
      IsBlockDiagonal lab ((g : GeneralLinear (size b n) F.Carrier) : Mat b n F.Carrier) :=
  mem_blockLeviSubgroup_neg_iff lab _

theorem mem_labelUnipotent_iff {lab : Index b n → ℤ} (g : points b n F.Carrier) :
    g ∈ labelUnipotent F lab ↔
      IsUpper lab ((g : GeneralLinear (size b n) F.Carrier) : Mat b n F.Carrier) ∧
        IsUnitDiagonal lab ((g : GeneralLinear (size b n) F.Carrier) : Mat b n F.Carrier) :=
  mem_blockUnipotentSubgroup_neg_iff lab _

variable (F)

/-- For a self-dual label, the label subgroups form a semidirect decomposition. -/
theorem labelSemidirect {lab : Index b n → ℤ} (hlab : IsSelfDual lab) :
    Aubert.General.IsSemidirectDecomposition (labelParabolic F lab) (labelLevi F lab)
      (labelUnipotent F lab) :=
  semidirect_comap (blockSemidirectDecomposition F.Carrier _)
    (factorClosed_blockLeviSubgroup_neg F.Carrier hlab)

theorem isClosed_labelUnipotent (lab : Index b n → ℤ) :
    IsClosed (labelUnipotent F lab : Set (points b n F.Carrier)) := by
  have h : IsClosed (blockUnipotentSubgroup F.Carrier (fun x => -lab x) :
      Set (GeneralLinear (size b n) F.Carrier)) := by
    change IsClosed {g : GeneralLinear (size b n) F.Carrier |
      ∀ i j, -lab i ≤ -lab j → (g : Mat b n F.Carrier) i j = (1 : Mat b n F.Carrier) i j}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const
  exact h.preimage continuous_subtype_val

/-- For a chamber label, the label Levi subgroup is the standard Levi subgroup. -/
theorem labelLevi_eq {c : EvenOrthogonal.Cuts n} {lab : Index b n → ℤ}
    (h : IsChamberLabel c lab) : labelLevi F lab = (standardParabolic F c).M := by
  ext g
  rw [mem_labelLevi_iff]
  change _ ↔ (g : GeneralLinear (size b n) F.Carrier) ∈
    (shape (cutLabel b c)).leviSubgroup F.Carrier
  rw [mem_leviSubgroup_iff F.Carrier (cutLabel_monotone c)]
  simp only [IsBlockDiagonal, ne_eq, h.2]

/-- The chamber parabolic subgroup of a chamber label, with Levi component the standard Levi
subgroup of the cuts. -/
def chamberParabolic (c : EvenOrthogonal.Cuts n) (lab : Index b n → ℤ)
    (h : IsChamberLabel c lab) : LeviParabolic (standardParabolic (b := b) F c).M where
  P := labelParabolic F lab
  N := labelUnipotent F lab
  split := labelLevi_eq F h ▸ labelSemidirect F h.1
  closed := isClosed_labelUnipotent F lab

omit [Fact p.Prime] in
private theorem leviParabolic_ext {G : Type*} [Group G] [TopologicalSpace G] {M : Subgroup G}
    {Q Q' : LeviParabolic M} (hP : Q.P = Q'.P) (hN : Q.N = Q'.N) : Q = Q' := by
  obtain ⟨P, N, s, c⟩ := Q
  obtain ⟨P', N', s', c'⟩ := Q'
  dsimp only at hP hN
  subst hP hN
  rfl

/-- The standard label gives the standard parabolic subgroup. -/
theorem chamberParabolic_cutLabel (c : EvenOrthogonal.Cuts n) :
    chamberParabolic F c (cutLabel b c) (isChamberLabel_cutLabel c) =
      (standardParabolic F c).toLevi := by
  refine leviParabolic_ext ?_ ?_
  · ext g
    change g ∈ labelParabolic F (cutLabel b c) ↔ _
    rw [mem_labelParabolic_iff]
    exact (mem_parabolic_iff F.Carrier (cutLabel_monotone c) _).symm
  · ext g
    change g ∈ labelUnipotent F (cutLabel b c) ↔ _
    rw [mem_labelUnipotent_iff]
    exact (mem_unipotentSubgroup_iff F.Carrier (cutLabel_monotone c) _).symm

end Langlands.Endoscopy.SplitBC
