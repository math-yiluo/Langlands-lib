import Langlands.Representation.GodementJacquet.CentralCompactSupport
import Langlands.Group.GL.IntegralSubgroup
import Langlands.HarmonicAnalysis.PadicLatticeTopology
import Langlands.Representation.RankinSelberg.QuotientIntegrals
import Langlands.LocalFactor.Abelian.GaussShellVanishing

/-! # Matrix lattices and the last-row cutoff -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear GodementJacquet MeasureTheory RankinSelberg LocalFactor.PadicAbelian

universe uF

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2

/-- The compact open additive subgroup in which all matrix entries lie in
one valuation lattice. -/
def jacquetMatrixLattice (r c : ℕ) (d : ℤ) :
    OpenAddSubgroup (Matrix (Fin r) (Fin c) F.Carrier) where
  toAddSubgroup := AddSubgroup.pi Set.univ
    (fun _ : Fin r => AddSubgroup.pi Set.univ fun _ : Fin c => (T).additiveLattice d)
  isOpen' := isOpen_set_pi Set.finite_univ fun _ _ =>
    isOpen_set_pi Set.finite_univ fun _ _ => (T).isOpen_additiveLattice d

theorem mem_jacquetMatrixLattice {r c : ℕ} {d : ℤ}
    {X : Matrix (Fin r) (Fin c) F.Carrier} :
    X ∈ jacquetMatrixLattice F r c d ↔ ∀ i j, X i j ∈ (T).additiveLattice d := by
  change (∀ i ∈ Set.univ, ∀ j ∈ Set.univ, X i j ∈ (T).additiveLattice d) ↔ _
  simp only [Set.mem_univ, forall_const]

theorem jacquetMatrixLattice_isCompact (r c : ℕ) (d : ℤ) :
    IsCompact (jacquetMatrixLattice F r c d : Set (Matrix (Fin r) (Fin c) F.Carrier)) :=
  isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => (T).isCompact_additiveLattice d

theorem jacquetMatrixLattice_mono (r c : ℕ) : Monotone (jacquetMatrixLattice F r c) := by
  intro d e h X hX
  exact (mem_jacquetMatrixLattice F).mpr fun i j =>
    (T).additiveLattice_mono h ((mem_jacquetMatrixLattice F).mp hX i j)

set_option maxHeartbeats 1100000 in
/-- The valuation lattices are cofinal among compact sets of matrices. -/
theorem exists_le_jacquetMatrixLattice {r c : ℕ} {K : Set (Matrix (Fin r) (Fin c) F.Carrier)}
    (hK : IsCompact K) : ∃ d : ℤ, K ⊆ jacquetMatrixLattice F r c d := by
  have hcover : K ⊆ ⋃ d : ℤ,
      (jacquetMatrixLattice F r c d : Set (Matrix (Fin r) (Fin c) F.Carrier)) := by
    intro X _
    let b (u : Option (Fin r × Fin c)) := u.elim 0 (fun ij => -(T).ord (X ij.1 ij.2))
    have hne : (Finset.univ : Finset (Option (Fin r × Fin c))).Nonempty := by simp
    refine Set.mem_iUnion.mpr ⟨Finset.univ.sup' hne b, (mem_jacquetMatrixLattice F).mpr fun i j => ?_⟩
    apply (T).additiveLattice_mono (Finset.le_sup'
      (f := b) (Finset.mem_univ (some (i, j))))
    by_cases hz : X i j = 0
    · rw [hz]
      exact ((T).additiveLattice _).zero_mem
    · change (T).discreteValuation (X i j) ≤ WithZero.exp (-(T).ord (X i j))
      exact (gauss_valuation_le_exp_iff T hz _).mpr (by omega)
  exact hK.elim_directed_cover _ (fun d => (jacquetMatrixLattice F r c d).isOpen) hcover
    (fun a b => ⟨max a b, jacquetMatrixLattice_mono F r c (le_max_left a b),
      jacquetMatrixLattice_mono F r c (le_max_right a b)⟩)

private theorem mul_mem_jacquetMatrixLattice {r c : ℕ} {d : ℤ}
    {X : Matrix (Fin r) (Fin c) F.Carrier}
    (hX : X ∈ jacquetMatrixLattice F r c d)
    {k : Matrix (Fin c) (Fin c) F.Carrier} (hk : ∀ i j, k i j ∈ (T).Integers) :
    X * k ∈ jacquetMatrixLattice F r c d := by
  apply (mem_jacquetMatrixLattice F).mpr
  intro i j
  rw [Matrix.mul_apply]
  apply AddSubgroup.sum_mem
  intro t _
  have hXt := (mem_jacquetMatrixLattice F).mp hX i t
  have hkt := ((T).mem_integers_iff_discreteValuation_le_one (k t j)).mp (hk t j)
  change (T).discreteValuation (X i t * k t j) ≤ WithZero.exp d
  rw [map_mul]
  exact (mul_le_mul' hXt hkt).trans_eq (mul_one _)

/-- Integral invertible right multiplication preserves every matrix lattice. -/
theorem jacquetMatrixLattice_mul_iff {r c : ℕ} {d : ℤ}
    (k : GeneralLinear c F.Carrier)
    (hk : k ∈ GeneralLinearGroup.integralSubgroup (Fin c) (T).Integers)
    (X : Matrix (Fin r) (Fin c) F.Carrier) :
    X * k.val ∈ jacquetMatrixLattice F r c d ↔ X ∈ jacquetMatrixLattice F r c d := by
  obtain ⟨hk₁, hk₂⟩ := (GeneralLinearGroup.mem_integralSubgroup _ _ k).mp hk
  refine ⟨fun hX => ?_, fun hX => mul_mem_jacquetMatrixLattice F hX hk₁⟩
  have hX' := mul_mem_jacquetMatrixLattice F hX hk₂
  rwa [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one] at hX'

set_option maxHeartbeats 1300000 in
/-- On a compact scalar-support cover, a compact cutoff in the last row
forces the entire matrix into a single additive lattice. -/
theorem exists_jacquetMatrixLattice_of_lastRow {n : ℕ}
    (K : Set (GeneralLinear (n + 1) F.Carrier)) (hK : IsCompact K)
    (S : Set (Fin (n + 1) → F.Carrier)) (hS : IsCompact S) :
    ∃ d : ℤ, ∀ g ∈ scalarSaturation K, lastRow g ∈ S →
      g.val ∈ jacquetMatrixLattice F (n + 1) (n + 1) d := by
  let G := GeneralLinear (n + 1) F.Carrier
  let Z := (Fin (n + 1) → F.Carrier) × G
  let a (x : Z) := Matrix.vecMul x.1 (x.2⁻¹).val (Fin.last n)
  let B (x : Z) := a x • x.2.val
  have ha : Continuous a :=
    (continuous_apply _).comp (continuous_fst.matrix_vecMul
      (Units.continuous_val.comp continuous_snd.inv))
  have hB : Continuous B := ha.smul (Units.continuous_val.comp continuous_snd)
  obtain ⟨d, hd⟩ := exists_le_jacquetMatrixLattice F ((hS.prod hK).image hB)
  refine ⟨d, fun g hg hgs => hd ?_⟩
  obtain ⟨u, k, hk, hgk⟩ := hg
  have hu : a (lastRow g, k) = (u : F.Carrier) := by
    change (Matrix.vecMul (lastRow g) (k⁻¹).val) (Fin.last n) = _
    rw [← lastRow_mul_eq_vecMul g k⁻¹, hgk, mul_inv_cancel_right]
    simp [lastRow, GeneralLinear.scalar, Matrix.GeneralLinearGroup.coe_scalar]
  refine ⟨(lastRow g, k), ⟨hgs, hk⟩, ?_⟩
  change a (lastRow g, k) • k.val = g.val
  rw [hu, hgk]
  change (u : F.Carrier) • k.val = Matrix.scalar (Fin (n + 1)) (u : F.Carrier) * k.val
  ext i j
  simp [Matrix.scalar, Matrix.diagonal_mul]

end Langlands.Shahidi
