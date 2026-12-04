import Langlands.Covering.KazhdanPatterson.CoverPrincipalIwahori
import Langlands.Covering.KazhdanPatterson.CoveredEqualBlockCell
import Langlands.Representation.Conductor.SphericalCyclicity.Parahoric
import Langlands.Representation.Induction.CompactLocalSection

/-! # Principal level sections in the lower matrix chart -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open Shahidi
open NormalizedTwoCocycle.Extension (projection)
open Multiplicative (ofAdd)
open Set _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] {r : ℕ}

local notation "valF" => ValuativeRel.valuation F
local notation "Mat" => Matrix (Fin (r + 1)) (Fin (r + 1)) F

/-- The entrywise matrix ball of a principal level, in additive lower coordinates. -/
def lowerBlockBall (ϖ : Fˣ) (d : ℕ) (Y : Mat) : Prop :=
  ∀ i j, valF (Y i j) ≤ valF (ϖ : F) ^ d

/-- The vector-valued characteristic function of the principal matrix ball. -/
def lowerBlockBallValue {V : Type v} [Zero V] (ϖ : Fˣ) (d : ℕ) (v : V) (Y : Mat) : V := by
  classical
  exact if lowerBlockBall ϖ d Y then v else 0

variable {ϖ : Fˣ} (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ)

include hϖ in
/-- Principal membership for a lower radical matrix is exactly the entrywise ball condition. -/
theorem lower_mem_principalLevelSubgroup_iff (d : ℕ) (Y : Mat) :
    lower (r + 1) (r + 1) F Y ∈ Conductor.principalLevelSubgroup F (r + 1 + r) d ↔
      lowerBlockBall ϖ d Y := by
  rw [Conductor.SphericalCyclicity.mem_principalLevelSubgroup_iff hϖ, ← lower_neg]
  have hne (i j : Fin (r + 1)) : (i.castAdd (r + 1) : Fin ((r + 1) + (r + 1))) ≠
      j.natAdd (r + 1) := by
    intro h
    have he := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at he
    omega
  constructor
  · intro h i j
    simpa [-Fin.natAdd_eq_addNat, Matrix.one_apply, (hne j i).symm] using
      h.1 (i.natAdd (r + 1)) (j.castAdd (r + 1))
  · intro h
    have hall (Z : Mat) (hZ : lowerBlockBall ϖ d Z) :
        ∀ i j : Fin ((r + 1) + (r + 1)),
          valF ((lower (r + 1) (r + 1) F Z).val i j - (1 : Matrix _ _ F) i j) ≤
            valF (ϖ : F) ^ d := by
      intro i j
      induction i using Fin.addCases with
      | left i =>
        induction j using Fin.addCases with
        | left j => simp [-Fin.natAdd_eq_addNat, Matrix.one_apply, Fin.castAdd_inj, zero_le]
        | right j => simp [-Fin.natAdd_eq_addNat, hne i j, zero_le]
      | right i =>
        induction j using Fin.addCases with
        | left j => simpa [-Fin.natAdd_eq_addNat, Matrix.one_apply, (hne j i).symm] using hZ i j
        | right j =>
          have he : i.natAdd (r + 1) = j.natAdd (r + 1) ↔ i = j := by simp [Fin.ext_iff]
          simp [-Fin.natAdd_eq_addNat, Matrix.one_apply, he, zero_le]
    exact ⟨hall Y h, hall (-Y) (by intro i j; simpa using h i j)⟩

include hϖ in
/-- Lower principal matrix balls are stable under multiplication by integral
powers of the uniformizing element. -/
theorem lowerBlockBall_smul_uniformizer_pow {d : ℕ} {Y : Mat}
    (hy : lowerBlockBall ϖ d Y) (k : ℕ) : lowerBlockBall ϖ d ((ϖ : F) ^ k • Y) := by
  intro i j
  change valF ((ϖ : F) ^ k * Y i j) ≤ _
  rw [map_mul, map_pow]
  exact (mul_le_of_le_one_left' (pow_le_one₀ zero_le hϖ.1.le)).trans (hy i j)

include hϖ in
/-- A nonzero scalar matrix lies in the lower ball exactly at the appropriate depth. -/
theorem lowerBlockBall_uniformizer_pow_smul_one_iff (d k : ℕ) :
    lowerBlockBall ϖ d ((ϖ : F) ^ k • (1 : Mat)) ↔ d ≤ k := by
  have hϖ0 := GeneralLinear.Iwasawa.valuation_pos valF ϖ
  constructor
  · intro h
    have he := h 0 0
    change valF ((ϖ : F) ^ k * (1 : Mat) 0 0) ≤ valF (ϖ : F) ^ d at he
    rw [Matrix.one_apply_eq, mul_one, map_pow] at he
    exact (pow_le_pow_iff_right_of_lt_one₀ hϖ0 hϖ.1).mp he
  · intro hk i j
    have hv := (pow_le_pow_iff_right_of_lt_one₀ hϖ0 hϖ.1).mpr hk
    change valF ((ϖ : F) ^ k * (1 : Mat) i j) ≤ valF (ϖ : F) ^ d
    by_cases h : i = j
    · subst j
      simpa using hv
    · simp [Matrix.one_apply_ne h, zero_le]

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear ((r + 1) + (r + 1)) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

local notation "B" => (twoBlocks (r + 1) (r + 1) (Nat.succ_pos r) (Nat.succ_pos r))
local notation "T" => (kpParabolicTriple σ D hn B)
local notation "lowerLift" => (kpLowerBlockLift σ hn (Nat.succ_pos r))

include hϖ in
/-- At the identity coset, a compact double-coset section can be chosen with
values in the lower matrix chart given by a principal ball of depth divisible
by the cover degree. Its nonzero values have parabolic times lower support. -/
theorem exists_kpPrincipalMatrixSection {V : Type v} [AddCommGroup V] [Module ℂ V] :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ (A : Representation ℂ (T).P V), IsSmooth A → ∀ v : V,
      ∃ (d : ℕ), 0 < d ∧ ∃ f : Induction.SmoothFunctions (T).P A,
        (∀ Y : Mat, Induction.eval (T).P A f (lowerLift (ofAdd Y)) =
          lowerBlockBallValue ϖ (d * n) v Y) ∧
        (∀ x : σ.Extension, Induction.eval (T).P A f x ≠ 0 →
          ∃ (p : (T).P) (Y : Mat), x = p.val * lowerLift (ofAdd Y)) ∧
        ∀ x : σ.Extension, Induction.eval (T).P A f x = 0 ∨
          ∃ p : (T).P, Induction.eval (T).P A f x = A p v := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  classical
  intro A hA v
  obtain ⟨J, hJ⟩ := hA v
  obtain ⟨O, hO, hOJ⟩ := isOpen_induced_iff.mp J.isOpen
  have h1 : (1 : σ.Extension) ∈ O := by
    have hx : (1 : (T).P) ∈ (J : Set (T).P) := J.one_mem
    rwa [← hOJ] at hx
  obtain ⟨d, hd, K, hK, hKO, htest, hfact⟩ := exists_kpPrincipalIwahoriSubgroup σ D hn B O hO h1
  have hfix : v ∈ fixedVectors A (Induction.conjOpenSubgroup (T).P K 1).toSubgroup := by
    intro p
    have hp : p.val.val ∈ K := by
      simpa using Induction.mem_conjOpenSubgroup.mp p.property
    have hpJ : p.val ∈ J := by
      change p.val ∈ (J : Set (T).P)
      rw [← hOJ]
      exact hKO hp
    exact hJ ⟨p.val, hpJ⟩
  let f := (Induction.compactDoubleCosetSection (T).P A K hK 1 v hfix).val
  have hPK (g : σ.Extension) (hg : Induction.eval (T).P A f g ≠ 0) :
      ∃ (p : (T).P) (k : K), g = p.val * k.val := by
    obtain ⟨k, hk, he⟩ := Induction.compactDoubleCosetSection_support_subset (T).P A K hK 1 v hfix
      ⟨g, hg, rfl⟩
    have hp : g * k⁻¹ ∈ (T).P := by
      simp only [one_mul] at he
      exact QuotientGroup.rightRel_apply.mp (Quotient.exact he)
    exact ⟨⟨g * k⁻¹, hp⟩, ⟨k, hk⟩, (inv_mul_cancel_right g k).symm⟩
  have hsupp (g : σ.Extension) (hg : Induction.eval (T).P A f g ≠ 0) :
      ∃ (p : (T).P) (Y : Mat), g = p.val * lowerLift (ofAdd Y) ∧
        lowerLift (ofAdd Y) ∈ K := by
    obtain ⟨p₀, k, hk₀⟩ := hPK g hg
    obtain ⟨p, y, hy, hk'⟩ := hfact k
    obtain ⟨Y, hY⟩ := exists_lower_eq_of_mem_twoBlocks_oppositeUnipotent (Nat.succ_pos r)
      y.val y.property
    have hsec : kpOppositeRadicalSection σ hn B y = lowerLift (ofAdd Y) := by
      change kpOppositeRadicalSection σ hn B y = kpOppositeRadicalSection σ hn B
        ⟨lower (r + 1) (r + 1) F Y, _⟩
      exact congrArg (kpOppositeRadicalSection σ hn B) (Subtype.ext hY.symm)
    rw [hsec] at hy hk'
    refine ⟨p₀ * p, Y, ?_, hy⟩
    change g = p₀.val * p.val * lowerLift (ofAdd Y)
    rw [mul_assoc, ← hk', hk₀]
  have hmem (Y : Mat) : lowerLift (ofAdd Y) ∈ K ↔ lowerBlockBall ϖ (d * n) Y :=
    (htest ⟨Shahidi.lower (r + 1) (r + 1) F Y,
      lower_mem_twoBlocks_oppositeUnipotent (Nat.succ_pos r) Y⟩).trans
      (lower_mem_principalLevelSubgroup_iff hϖ (d * n) Y)
  refine ⟨d, hd, f, fun Y => ?_, (fun g hg => ?_), fun g => ?_⟩
  · unfold lowerBlockBallValue
    by_cases hY : lowerBlockBall ϖ (d * n) Y
    · rw [ite_eq_left hY]
      simpa only [one_mul, OneMemClass.coe_one, map_one, Module.End.one_apply] using
        Induction.compactDoubleCosetSection_apply (T).P A K hK 1 v hfix 1
          ⟨lowerLift (ofAdd Y), (hmem Y).mpr hY⟩
    · rw [ite_eq_right hY]
      by_contra hf
      obtain ⟨p, Z, he, hZ⟩ := hsupp _ hf
      have hp := congrArg (projection σ) he
      rw [map_mul, projection_kpLowerBlockLift, projection_kpLowerBlockLift] at hp
      have hpar : lower (r + 1) (r + 1) F (Y - Z) ∈ (B).parabolic F := by
        rw [sub_eq_add_neg, lower_add, lower_neg, hp, mul_inv_cancel_right]
        exact p.property
      have hyz : Y = Z := by
        apply sub_eq_zero.mp
        ext i j
        have hx := (twoBlocks_mem_parabolic_iff (Nat.succ_pos r) (Nat.succ_pos r) F
          (lower (r + 1) (r + 1) F (Y - Z))).mp hpar i j
        simpa only [lower_second_first, Matrix.zero_apply] using hx
      exact hY (hyz.symm ▸ (hmem Z).mp hZ)
  · obtain ⟨p, Y, he, _⟩ := hsupp g hg
    exact ⟨p, Y, he⟩
  · by_cases hg : Induction.eval (T).P A f g = 0
    · exact Or.inl hg
    obtain ⟨p, k, rfl⟩ := hPK g hg
    exact Or.inr ⟨p, by simpa only [mul_one] using
      Induction.compactDoubleCosetSection_apply (T).P A K hK 1 v hfix p k⟩

end Langlands.KazhdanPatterson
