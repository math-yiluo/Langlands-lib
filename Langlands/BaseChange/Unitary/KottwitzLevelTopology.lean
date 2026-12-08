import Langlands.BaseChange.Unitary.KottwitzFixedPointStatement
import Mathlib.Topology.Algebra.OpenSubgroup

/-! Induced topologies on the fixed groups and their levels. -/

namespace Langlands.BaseChange.Unitary.KottwitzLevel

open Topology

universe u

variable {A : Type u} [Group A] (D : KottwitzLevel A)

/-- The inclusion of the `σ`-fixed group into the `σ^l`-fixed group. -/
def includeFixed : D.G →* D.GE := Subgroup.inclusion fun x hx => by
  have h : D.σ ∈ MulAction.stabilizer (MulAut A) x := hx
  exact (MulAction.stabilizer (MulAut A) x).pow_mem h D.l

variable [TopologicalSpace A]

@[fun_prop] theorem continuous_includeFixed : Continuous D.includeFixed :=
  continuous_subtype_val.subtype_mk _

/-- `K_E` with its open subgroup topology. -/
def openKE (h : IsOpen (D.KE : Set D.GE)) : OpenSubgroup D.GE := ⟨D.KE, h⟩

/-- `K` is the pullback of the open subgroup `K_E`. -/
def openK (h : IsOpen (D.KE : Set D.GE)) : OpenSubgroup D.G :=
  (D.openKE h).comap D.includeFixed D.continuous_includeFixed

theorem isClosedEmbedding_includeFixed [T2Space A] (hσ : Continuous D.σ) :
    IsClosedEmbedding D.includeFixed := by
  have hG : IsClosed (D.G : Set A) := isClosed_eq hσ continuous_id
  apply IsClosedEmbedding.of_comp IsEmbedding.subtypeVal
  exact hG.isClosedEmbedding_subtypeVal

theorem isCompact_openK [T2Space A] (hσ : Continuous D.σ) (ho : IsOpen (D.KE : Set D.GE))
    (hc : IsCompact (D.KE : Set D.GE)) : IsCompact (D.openK ho : Set D.G) :=
  (D.isClosedEmbedding_includeFixed hσ).isCompact_preimage hc

/-- An integer power of `σ` is continuous on `G_E`: it acts by the corresponding
nonnegative residue power. -/
theorem continuous_theta (t : KottwitzTwist D.l) (hσ : Continuous D.σ) :
    Continuous (D.theta t) := by
  have hn (n : ℕ) : Continuous (fun x : A => (D.σ ^ n) x) := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact (continuous_id : Continuous (id : A → A))
    | succ n ih =>
      rw [pow_succ]
      exact ih.comp hσ
  let n := (t.j % (D.l : ℤ)).toNat
  have hn' : (n : ℤ) = t.j % (D.l : ℤ) := Int.toNat_of_nonneg
    (Int.emod_nonneg _ (by exact_mod_cast D.l_pos.ne'))
  have he (x : D.GE) : ((D.theta t) x : A) = (D.σ ^ n) x := by
    have hl : (D.σ ^ D.l) ∈ MulAction.stabilizer (MulAut A) (x : A) := x.property
    have hp : ((D.σ ^ D.l) ^ (t.j / (D.l : ℤ))) (x : A) = x :=
      (MulAction.stabilizer (MulAut A) (x : A)).zpow_mem hl _
    rw [theta_apply]
    calc
      (D.σ ^ t.j) x = (D.σ ^ ((n : ℤ) + (D.l : ℤ) * (t.j / D.l))) x := by
        rw [hn', Int.emod_add_mul_ediv]
      _ = (D.σ ^ n) x := by
        rw [zpow_add, zpow_mul, MulAut.mul_apply]
        simp only [zpow_natCast, hp]
  exact (((hn n).comp continuous_subtype_val).congr (fun x => (he x).symm)).subtype_mk _

omit [TopologicalSpace A] in
theorem theta_mem_KE (t : KottwitzTwist D.l) (x : D.GE) (hx : x ∈ D.KE) :
    D.theta t x ∈ D.KE := (aut_zpow_mem_iff D.stable t.j (x : A)).mpr hx

end Langlands.BaseChange.Unitary.KottwitzLevel
