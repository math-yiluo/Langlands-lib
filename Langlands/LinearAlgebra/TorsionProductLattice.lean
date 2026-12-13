import Langlands.Algebra.TorsionProductIntegralOrder
import Mathlib.Algebra.Module.Lattice
import Mathlib.LinearAlgebra.Pi

/-! # Integral bases for lattices stable under a torsion generator -/

noncomputable section

namespace Langlands.LinearAlgebra

open Module Polynomial

/-- A lattice over a PID can be recognized by integrality of all coordinates
with respect to a suitable basis of its ambient vector space. -/
theorem exists_basis_lattice_iff {O F V : Type*} [CommRing O] [IsDomain O]
    [IsPrincipalIdealRing O] [Field F] [Algebra O F] [IsFractionRing O F]
    [AddCommGroup V] [Module O V] [Module F V] [IsScalarTower O F V]
    (M : Submodule O V) [Submodule.IsLattice F M] :
    ∃ b : Basis (Fin (finrank F V)) F V,
      ∀ v, v ∈ M ↔ ∀ j, b.repr v j ∈ Set.range (algebraMap O F) := by
  have hdim : finrank O M = finrank F V :=
    congrArg Cardinal.toNat (Submodule.IsLattice.rank' F M)
  let c := Module.finBasisOfFinrankEq O M hdim
  let b := c.extendOfIsLattice F
  refine ⟨b, fun v => ⟨fun hv => ?_, fun h => ?_⟩⟩
  · let w : M := ⟨v, hv⟩
    have he : (∑ j, algebraMap O F (c.repr w j) • b j) = v := by
      have hs := congrArg (fun z : M => (z : V)) (c.sum_repr w)
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, algebraMap_smul, b,
        Basis.extendOfIsLattice_apply] using hs
    intro j
    refine ⟨c.repr w j, ?_⟩
    rw [← he]
    exact (congrFun (b.repr_sum_self (fun k => algebraMap O F (c.repr w k))) j).symm
  · rw [← b.sum_repr v]
    apply M.sum_mem
    intro j _
    obtain ⟨a, ha⟩ := h j
    rw [← ha, algebraMap_smul]
    exact M.smul_mem a (by simpa only [b, Basis.extendOfIsLattice_apply] using (c j).property)

variable {R K : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {ι : Type*} [Fintype ι] {L : ι → Type*} [∀ i, Field (L i)]
    [∀ i, Algebra K (L i)] [∀ i, Algebra R (L i)] [∀ i, IsScalarTower R K (L i)]
    [∀ i, FiniteDimensional K (L i)] [∀ i, Algebra.IsSeparable K (L i)]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, Module (L i) (V i)] [∀ i, IsScalarTower R (L i) (V i)]

/-- Stability by the generator extends to all integral tuples. -/
theorem torsion_product_smul_mem (M : Submodule R (∀ i, V i)) (x : ∀ i, L i)
    (hx : Function.Surjective (aeval x : K[X] →ₐ[K] (∀ i, L i)))
    {m : ℕ} (hm : IsUnit (m : R)) (hpow : x ^ m = 1)
    (hst : ∀ v ∈ M, (fun i => x i • v i) ∈ M)
    (y : ∀ i, L i) (hy : ∀ i, IsIntegral R (y i)) (v : ∀ i, V i) (hv : v ∈ M) :
    (fun i => y i • v i) ∈ M := by
  obtain ⟨q, rfl⟩ := Langlands.Algebra.torsionProductIntegralOrder R K x hx m hm hpow y hy
  clear hy
  induction q using Polynomial.induction_on with
  | C a =>
    simp only [aeval_pi_apply₂, aeval_C, algebraMap_smul]
    exact M.smul_mem a hv
  | add p q hp hq =>
    simp only [map_add, Pi.add_apply, add_smul]
    exact M.add_mem hp hq
  | monomial n a ih =>
    rw [mul_comm, pow_succ', mul_assoc, mul_comm (X ^ n) (C a), map_mul, aeval_X]
    simp only [Pi.mul_apply, mul_smul]
    exact hst _ ih

variable [∀ i, Module K (V i)] [∀ i, IsScalarTower R K (V i)]
    [∀ i, IsScalarTower K (L i) (V i)]

omit [IsDomain R] [IsIntegrallyClosed R] [IsFractionRing R K] [Fintype ι] [∀ i, Algebra R (L i)]
    [∀ i, IsScalarTower R K (L i)] [∀ i, FiniteDimensional K (L i)]
    [∀ i, Algebra.IsSeparable K (L i)] [∀ i, IsScalarTower R (L i) (V i)] in
/-- A projection of a full lattice is a lattice over any integral order that preserves it. -/
private theorem projected_lattice_basis (M : Submodule R (∀ i, V i))
    [Submodule.IsLattice K M] (i : ι) (O : Type*) [CommRing O] [IsDomain O]
    [IsPrincipalIdealRing O] [Algebra R O] [Algebra O (L i)] [IsFractionRing O (L i)]
    [Module O (V i)] [IsScalarTower R O (V i)] [IsScalarTower O (L i) (V i)]
    (hs : ∀ a : O, ∀ v ∈ M, ∃ w ∈ M, w i = a • v i) :
    ∃ b : Basis (Fin (finrank (L i) (V i))) (L i) (V i),
      ∀ z, (∃ w ∈ M, w i = z) ↔ ∀ j, b.repr z j ∈ Set.range (algebraMap O (L i)) := by
  let P := M.map (LinearMap.proj i)
  let N : Submodule O (V i) :=
    { P.toAddSubmonoid with
      smul_mem' := by
        intro a z hz
        obtain ⟨v, hv, rfl⟩ := (show z ∈ P from hz)
        exact hs a v hv }
  have : Submodule.IsLattice (L i) N := by
    constructor
    · apply Submodule.FG.of_restrictScalars R
      exact (Submodule.IsLattice.fg (A := K) (M := M)).map (LinearMap.proj i)
    · let f : (∀ i, V i) →ₗ[K] V i := LinearMap.proj i
      have h : Submodule.span K (N : Set (V i)) = ⊤ := by
        change Submodule.span K (f '' (M : Set (∀ i, V i))) = ⊤
        rw [← Submodule.map_span, Submodule.IsLattice.span_eq_top, Submodule.map_top,
          LinearMap.range_eq_top.mpr (LinearMap.proj_surjective i)]
      apply top_unique
      intro z _
      exact Submodule.span_subset_span K (L i) (N : Set (V i)) (by rw [h]; trivial : z ∈ _)
  exact exists_basis_lattice_iff (F := L i) N

/-- The factor bases identify a stable lattice with the product of the standard lattices. -/
def TorsionProductLattice (R K : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (ι : Type*) [Fintype ι] (L : ι → Type*) [∀ i, Field (L i)]
    [∀ i, Algebra K (L i)] [∀ i, Algebra R (L i)] [∀ i, IsScalarTower R K (L i)]
    [∀ i, FiniteDimensional K (L i)] [∀ i, Algebra.IsSeparable K (L i)]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, Module (L i) (V i)] [∀ i, IsScalarTower R (L i) (V i)]
    [∀ i, Module K (V i)] [∀ i, IsScalarTower R K (V i)] [∀ i, IsScalarTower K (L i) (V i)]
    (O : ι → Type*) [∀ i, CommRing (O i)] [∀ i, IsDomain (O i)]
    [∀ i, IsPrincipalIdealRing (O i)] [∀ i, Algebra R (O i)] [∀ i, Algebra (O i) (L i)]
    [∀ i, IsFractionRing (O i) (L i)] [∀ i, IsIntegralClosure (O i) R (L i)]
    [∀ i, Module (O i) (V i)] [∀ i, IsScalarTower R (O i) (V i)]
    [∀ i, IsScalarTower (O i) (L i) (V i)] : Prop :=
  ∀ (M : Submodule R (∀ i, V i)) [Submodule.IsLattice K M] (x : ∀ i, L i),
    Function.Surjective (aeval x : K[X] →ₐ[K] (∀ i, L i)) →
    ∀ m : ℕ, IsUnit (m : R) → x ^ m = 1 → (∀ v ∈ M, (fun i => x i • v i) ∈ M) →
    ∃ b : ∀ i, Basis (Fin (finrank (L i) (V i))) (L i) (V i),
      ∀ v, v ∈ M ↔ ∀ i j, (b i).repr (v i) j ∈ Set.range (algebraMap (O i) (L i))

theorem torsionProductLattice (O : ι → Type*) [∀ i, CommRing (O i)] [∀ i, IsDomain (O i)]
    [∀ i, IsPrincipalIdealRing (O i)] [∀ i, Algebra R (O i)] [∀ i, Algebra (O i) (L i)]
    [∀ i, IsFractionRing (O i) (L i)] [∀ i, IsIntegralClosure (O i) R (L i)]
    [∀ i, Module (O i) (V i)] [∀ i, IsScalarTower R (O i) (V i)]
    [∀ i, IsScalarTower (O i) (L i) (V i)] : TorsionProductLattice R K ι L V O := by
  classical
  intro M hM x hx m hm hpow hst
  have single_mem (i : ι) (a : O i) (v : ∀ i, V i) (hv : v ∈ M) :
      Pi.single i (a • v i) ∈ M := by
    let y : ∀ i, L i := Pi.single i (algebraMap (O i) (L i) a)
    have hy (j : ι) : IsIntegral R (y j) := by
      by_cases hj : j = i
      · subst j
        rw [show y i = _ from Pi.single_eq_same i _]
        exact (IsIntegralClosure.isIntegral_iff (A := O i)).mpr ⟨a, rfl⟩
      · rw [show y j = 0 from Pi.single_eq_of_ne hj _]
        exact isIntegral_zero
    have he : Pi.single i (a • v i) = (fun j => y j • v j) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [y, algebraMap_smul]
      · simp [y, Pi.single_eq_of_ne hj]
    rw [he]
    exact torsion_product_smul_mem M x hx hm hpow hst y hy v hv
  have hs (i : ι) (a : O i) (v : ∀ i, V i) (hv : v ∈ M) : ∃ w ∈ M, w i = a • v i :=
    ⟨_, single_mem i a v hv, Pi.single_eq_same i _⟩
  choose b hb using fun i => projected_lattice_basis (K := K) (L := L) M i (O i) (hs i)
  refine ⟨b, fun v => ⟨fun hv i => (hb i (v i)).mp ⟨v, hv, rfl⟩, fun hv => ?_⟩⟩
  rw [← Finset.univ_sum_single v]
  apply M.sum_mem
  intro i _
  obtain ⟨w, hw, he⟩ := (hb i (v i)).mpr (hv i)
  simpa only [one_smul, he] using single_mem i 1 w hw

end Langlands.LinearAlgebra
