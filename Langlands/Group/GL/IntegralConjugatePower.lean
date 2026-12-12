import Langlands.Group.GL.IntegralSubgroup
import Mathlib.Algebra.Module.Lattice
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Integral conjugates from an integral power -/

noncomputable section

namespace Langlands.GeneralLinearGroup

open Matrix Module

variable {F : Type*} [Field F] (O : Subring F) {r : ℕ}

local notation "V" => (Fin r → F)
local notation "G" => Matrix.GeneralLinearGroup (Fin r) F
local notation "e" => Pi.basisFun F (Fin r)

/-- The submodule spanned by the images of the standard basis vectors under all integer powers
of a matrix unit. -/
def powerOrbitLattice (g : G) : Submodule O V :=
  Submodule.span O (Set.range fun ij : ℤ × Fin r => (g ^ ij.1).val.toLin' (e ij.2))

private theorem toLin'_basis_of_mem_integralSubgroup {a : G} (ha : a ∈ integralSubgroup (Fin r) O)
    (j : Fin r) :
    a.val.toLin' (e j) = ∑ i, (⟨a i j, ha.1 i j⟩ : O) • e i := by
  have h := (Pi.basisFun F (Fin r)).sum_repr (a.val.toLin' (e j))
  simpa only [Pi.basisFun_repr, Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one,
    Matrix.col_apply, Subring.smul_def] using h.symm

private theorem powerOrbitLattice_fg (g : G) {n : ℕ} (hn : 0 < n)
    (hg : g ^ n ∈ integralSubgroup (Fin r) O) : (powerOrbitLattice O g).FG := by
  let generate (ij : Fin n × Fin r) := (g ^ (ij.1 : ℕ)).val.toLin' (e ij.2)
  let L := Submodule.span O (Set.range generate)
  have hL : L = powerOrbitLattice O g := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨⟨i, j⟩, rfl⟩
      exact ⟨((i : ℕ), j), by simp [generate]⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨m, j⟩, rfl⟩
      have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
      let i : Fin n := ⟨(m % n).toNat, by
        have h₁ := Int.emod_nonneg m hn'.ne'
        have h₂ := Int.emod_lt_of_pos m hn'
        omega⟩
      have hm : (i : ℕ) + (n : ℤ) * (m / n) = m := by
        have hi : ((i : ℕ) : ℤ) = m % n := Int.toNat_of_nonneg (Int.emod_nonneg m hn'.ne')
        rw [hi, Int.emod_add_mul_ediv]
      have hpow : g ^ m = g ^ (i : ℕ) * (g ^ n) ^ (m / (n : ℤ)) := by
        rw [← zpow_natCast g i.val, ← zpow_natCast g n, ← zpow_mul, ← zpow_add, hm]
      have hunit := (integralSubgroup (Fin r) O).zpow_mem hg (m / (n : ℤ))
      change (g ^ m).val.toLin' (e j) ∈ L
      rw [hpow, Units.val_mul, Matrix.toLin'_mul_apply, toLin'_basis_of_mem_integralSubgroup O hunit]
      simp only [map_sum]
      apply Submodule.sum_mem L
      intro k _
      change ((g ^ (i : ℕ)).val.toLin').restrictScalars O
        ((⟨((g ^ n) ^ (m / (n : ℤ))) k j, hunit.1 k j⟩ : O) • e k) ∈ L
      rw [map_smul]
      exact L.smul_mem _ (Submodule.subset_span ⟨(i, k), rfl⟩)
  rw [← hL]
  exact Submodule.fg_span (Set.finite_range _)

private theorem powerOrbitLattice_isLattice (g : G) {n : ℕ} (hn : 0 < n)
    (hg : g ^ n ∈ integralSubgroup (Fin r) O) : Submodule.IsLattice F (powerOrbitLattice O g) where
  fg := powerOrbitLattice_fg O g hn hg
  span_eq_top := by
    apply eq_top_iff.mpr
    rw [← (Pi.basisFun F (Fin r)).span_eq]
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨(0, j), by simp⟩

private theorem toLin'_zpow_preserves_powerOrbitLattice (g : G) (m : ℤ)
    {v : V} (hv : v ∈ powerOrbitLattice O g) : (g ^ m).val.toLin' v ∈ powerOrbitLattice O g := by
  let L := powerOrbitLattice O g
  let T := ((g ^ m).val.toLin').restrictScalars O
  change T v ∈ L
  change v ∈ Submodule.span O (Set.range fun ij : ℤ × Fin r => (g ^ ij.1).val.toLin' (e ij.2)) at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
      obtain ⟨⟨k, j⟩, rfl⟩ := hv
      change (g ^ m).val.toLin' ((g ^ k).val.toLin' (e j)) ∈ L
      rw [← Matrix.toLin'_mul_apply, ← Units.val_mul, ← zpow_add]
      exact Submodule.subset_span ⟨(m + k, j), rfl⟩
  | zero => simpa only [map_zero] using L.zero_mem
  | add v w _ _ hv hw => simpa only [map_add] using L.add_mem hv hw
  | smul a v _ hv => simpa only [map_smul] using L.smul_mem a hv

variable [IsPrincipalIdealRing O] [IsFractionRing O F]

/-- A matrix unit with a positive power in the integral subgroup is conjugate
to an element of that subgroup. -/
theorem exists_conj_mem_integralSubgroup_of_pow (g : G) {n : ℕ} (hn : 0 < n)
    (hg : g ^ n ∈ integralSubgroup (Fin r) O) :
    ∃ x : G, x⁻¹ * g * x ∈ integralSubgroup (Fin r) O := by
  let L := powerOrbitLattice O g
  let : Submodule.IsLattice F L := powerOrbitLattice_isLattice O g hn hg
  let b := Module.finBasisOfFinrankEq O L (by
    rw [Submodule.IsLattice.finrank_of_pi F L, Fintype.card_fin])
  let bF := b.extendOfIsLattice F
  let E := (Pi.basisFun F (Fin r)).equiv bF (Equiv.refl _)
  let x : G := Units.map LinearMap.toMatrixAlgEquiv'.toMonoidHom
    (LinearMap.GeneralLinearGroup.ofLinearEquiv E)
  have hcoord (v : L) (i : Fin r) : bF.repr v.val i = (b.repr v i : F) := by
    have h := congrArg Subtype.val (b.sum_repr v)
    have heq : ∑ j, (b.repr v j : F) • bF j = v.val := by
      simpa only [bF, Submodule.coe_sum, Submodule.coe_smul, Basis.extendOfIsLattice_apply,
        ← Subring.smul_def] using h
    rw [← heq, Basis.repr_sum_self]
  have hchart (v : V) : x.val.toLin' v = E v := by
    change (LinearMap.toMatrix' (E : V →ₗ[F] V)).toLin' v = E v
    rw [Matrix.toLin'_toMatrix']
    rfl
  have hchart_inv (v : V) : x⁻¹.val.toLin' v = E.symm v := by
    apply E.injective
    rw [← hchart, E.apply_symm_apply, ← Matrix.toLin'_mul_apply, x.mul_inv]
    simp
  have hentries (m : ℤ) (i j : Fin r) : (x⁻¹ * g ^ m * x) i j ∈ O := by
    have hE (l : Fin r) : E (e l) = bF l := Basis.equiv_apply e l bF (Equiv.refl _)
    have hrepr (v : V) : E.symm v i = bF.repr v i := by
      simp only [E, Equiv.refl_symm, Basis.equiv, Basis.reindex_refl]
      rfl
    have hentry : (x⁻¹ * g ^ m * x) i j = (x⁻¹ * g ^ m * x).val.toLin' (e j) i := by
      simp only [Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply]
    rw [hentry, Units.val_mul, Units.val_mul, Matrix.toLin'_mul_apply, Matrix.toLin'_mul_apply,
      hchart, hchart_inv, hE, hrepr]
    let v : L := ⟨(g ^ m).val.toLin' (bF j),
      toLin'_zpow_preserves_powerOrbitLattice O g m (by
        rw [show bF j = (b j : V) from Basis.extendOfIsLattice_apply F b j]
        exact (b j).property)⟩
    change bF.repr v.val i ∈ O
    rw [hcoord]
    exact (b.repr v i).property
  refine ⟨x, (mem_integralSubgroup (Fin r) O _).mpr ⟨?_, ?_⟩⟩
  · intro i j
    simpa only [zpow_one] using hentries 1 i j
  · intro i j
    simpa only [zpow_neg_one, _root_.mul_inv_rev, inv_inv, mul_assoc] using hentries (-1) i j

end Langlands.GeneralLinearGroup
