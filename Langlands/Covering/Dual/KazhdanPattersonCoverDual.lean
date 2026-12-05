import Langlands.Covering.Dual.CoverDualInstances
import Langlands.Covering.Dual.KazhdanPattersonCongruenceProof
import Langlands.Covering.Dual.ModifiedDualGroupOfEquivProof
import Langlands.Covering.Dual.ModifiedRootDatumScaleProof

/-! # The dual group of a Kazhdan–Patterson cover with `gcd(2cr + r - 1, n) = 1`

Let `cY : Y ≃ₗ[ℤ] (Fin r → ℤ)` and let `Q = Q_c ∘ cY` be the Kazhdan–Patterson form transported
to `Y`. The polarization of `Q` is that of `Q_c` transported along `cY`, so `y ∈ Y_{Q,n}` exactly
when `cY y ∈ Y_{Q_c,n}`; when `gcd(2cr + r - 1, n) = 1` the congruence description of
`Y_{Q_c,n}` says that `n` divides every coordinate, so `Y_{Q,n} = nY`. When every coroot goes to
some `eₐ - e_b`, `Q` takes the value `-1` at every coroot. The scale criterion then identifies the
modified root datum with `P`, and the transfer to dual groups gives the pinned isomorphism with
the dual group of the cover of degree one.
-/

noncomputable section

universe u

open Module
open Langlands.Covering.BrylinskiDeligne

namespace Langlands.Covering.Dual

section Transport

variable {Y : Type*} [AddCommGroup Y] {r : ℕ} (c : ℤ) (cY : Y ≃ₗ[ℤ] (Fin r → ℤ))

/-- The polarization of the transported form `Q_c ∘ cY` is the polarization of `Q_c`
transported along `cY`. -/
theorem polarBilin_kazhdanPattersonForm_comp_apply (y z : Y) :
    ((kazhdanPattersonForm r c).comp (cY : Y →ₗ[ℤ] (Fin r → ℤ))).polarBilin y z =
      (kazhdanPattersonForm r c).polarBilin (cY y) (cY z) := by
  rw [QuadraticMap.polarBilin_comp]
  rfl

/-- `y` lies in the congruence lattice of `Q_c ∘ cY` exactly when `cY y` lies in that of
`Q_c`. -/
theorem mem_congruenceLattice_kazhdanPattersonForm_comp_iff (n : ℕ) (y : Y) :
    y ∈ congruenceLattice
        ((kazhdanPattersonForm r c).comp (cY : Y →ₗ[ℤ] (Fin r → ℤ))).polarBilin n ↔
      cY y ∈ congruenceLattice (kazhdanPattersonForm r c).polarBilin n := by
  simp only [mem_congruenceLattice, polarBilin_kazhdanPattersonForm_comp_apply]
  constructor
  · intro h w
    simpa using h (cY.symm w)
  · intro h z
    exact h (cY z)

/-- The value of `Q_c ∘ cY` at a vector sent to `eₐ - e_b` with `a ≠ b` is `-1`. -/
theorem kazhdanPattersonForm_comp_apply_eq_neg_one {y : Y} {a b : Fin r} (hab : a ≠ b)
    (hy : cY y = Pi.single a 1 - Pi.single b 1) :
    ((kazhdanPattersonForm r c).comp (cY : Y →ₗ[ℤ] (Fin r → ℤ))) y = -1 := by
  rw [QuadraticMap.comp_apply, LinearEquiv.coe_coe, hy,
    kazhdanPattersonForm_single_sub_single hab]

/-- Given the congruence description of the Kazhdan–Patterson lattice, if
`gcd(2cr + r - 1, n) = 1` then every element of the congruence lattice of `Q_c ∘ cY` is `n` times
an element of `Y`. -/
theorem exists_eq_smul_of_mem_congruenceLattice_kazhdanPattersonForm_comp
    (hcong : KazhdanPattersonCongruenceStatement) {n : ℕ} (hn : 0 < n)
    (hgcd : Int.gcd (2 * c * r + r - 1) n = 1) (y : Y)
    (hy : y ∈ congruenceLattice
      ((kazhdanPattersonForm r c).comp (cY : Y →ₗ[ℤ] (Fin r → ℤ))).polarBilin n) :
    ∃ z : Y, y = (n : ℤ) • z := by
  rw [mem_congruenceLattice_kazhdanPattersonForm_comp_iff, hcong r c n hn, hgcd] at hy
  have hdiv : ∀ i, (n : ℤ) ∣ cY y i := by simpa using hy.2
  refine ⟨cY.symm fun i => cY y i / n, ?_⟩
  apply cY.injective
  rw [map_smul, LinearEquiv.apply_symm_apply]
  ext i
  simp [Int.mul_ediv_cancel' (hdiv i)]

end Transport

/-- The reduction of `KazhdanPattersonCoverDualStatement` to the scale criterion, the transfer to
dual groups and the congruence description of the Kazhdan–Patterson lattice. -/
theorem kazhdanPattersonCoverDual_of
    (hscale : ModifiedRootDatumScaleStatement.{u})
    (hequiv : ModifiedDualGroupOfEquivStatement.{u})
    (hcong : KazhdanPattersonCongruenceStatement) :
    KazhdanPattersonCoverDualStatement.{u} := by
  intro ι X Y _ _ _ _ P _ r cY hcor c hQ n hn hgcd
  obtain ⟨f, hf, -⟩ := hscale ι X Y P _ n hn hQ
    (exists_eq_smul_of_mem_congruenceLattice_kazhdanPattersonForm_comp c cY hcong hn hgcd)
    (fun i => by
      obtain ⟨a, b, hab, h⟩ := hcor i
      rw [kazhdanPattersonForm_comp_apply_eq_neg_one c cY hab h]
      simp)
  exact ⟨⟨f, hf⟩, fun b k _ => hequiv ι X Y P _ n hn hQ ⟨f, hf⟩ b k⟩

/-- **The dual group of a Kazhdan–Patterson cover with `gcd(2cr + r - 1, n) = 1`.** The modified
root datum is equivalent to `P` by an equivalence that is the identity on indices, and the dual
group of the degree-`n` cover is isomorphic, as a pinned group, to that of the cover of degree
one. -/
theorem kazhdanPattersonCoverDual : KazhdanPattersonCoverDualStatement.{u} :=
  kazhdanPattersonCoverDual_of modifiedRootDatumScale modifiedDualGroupOfEquiv
    kazhdanPattersonCongruence

end Langlands.Covering.Dual
