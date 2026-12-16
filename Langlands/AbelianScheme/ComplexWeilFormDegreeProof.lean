import Langlands.AbelianScheme.ComplexWeilFormDegreeStatement
import Langlands.AbelianScheme.ComplexRiemannFormRealizationReduction
import Langlands.AbelianScheme.ComplexPolarizationRiemannReduction
import Langlands.AbelianScheme.IsogenyFinrankKernelCard
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Dual.Basis

/-! # From the finite Weil identity to the integral period determinant -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard PolarizedFiniteLevel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace WeilIndex

section Lattice

variable {M X : Type*} [AddCommGroup M] [AddCommGroup X]
  (K : AddSubgroup X) [Finite K] (φ : M →ₗ[ℤ] M) (π : ∀ n : ℕ, 0 < n → M →+ X)
  (hπ : ∀ n hn y, π n hn y = 0 ↔ ∃ z, n • z = y)
  (hK : ∀ n hn y, π n hn y ∈ K ↔ ∃ z, n • z = φ y)

include hπ hK in
private lemma injective {I : Type*} (b : Module.Basis I ℤ M) : Function.Injective φ := by
  apply (injective_iff_map_eq_zero φ).mpr
  intro y hy
  let d := Nat.card K
  have hd : 0 < d := Nat.card_pos
  have hdiv (m : ℕ) (hm : 0 < m) : ∃ z, (m * d) • z = d • y := by
    have hn := mul_pos hm hd
    have hk := (hK (m * d) hn y).mpr ⟨0, by rw [smul_zero, hy]⟩
    have he : d • (⟨π (m * d) hn y, hk⟩ : K) = 0 := card_nsmul_eq_zero'
    apply (hπ _ hn _).mp
    rw [map_nsmul]
    exact congrArg (fun x : K => (x : X)) he
  apply b.repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  by_contra hi
  let m := (b.repr y i).natAbs + 1
  obtain ⟨z, hz⟩ := hdiv m (Nat.succ_pos _)
  have he := congrArg (b.coord i) hz
  rw [mul_smul, map_nsmul, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul,
    nsmul_eq_mul, mul_left_comm] at he
  have hdi : (m : ℤ) ∣ b.repr y i :=
    ⟨b.coord i z, (mul_left_cancel₀ (Int.natCast_ne_zero.mpr hd.ne') he).symm⟩
  have e := Int.natAbs_dvd_natAbs.mpr hdi
  rw [Int.natAbs_natCast] at e
  exact (Nat.not_succ_le_self _) (Nat.le_of_dvd (Int.natAbs_pos.mpr hi) e)

include hπ hK in
private lemma card [Module.Free ℤ M] [Module.Finite ℤ M] (hi : Function.Injective φ)
    (hs : ∀ n hn x, n • x = 0 → ∃ y, π n hn y = x) :
    Nat.card (M ⧸ LinearMap.range φ) = Nat.card K := by
  classical
  let N := LinearMap.range φ
  have : Finite (M ⧸ N) := Submodule.finiteQuotientOfFreeOfRankEq N
    (LinearEquiv.ofInjective φ hi).toAddEquiv.toIntLinearEquiv.finrank_eq.symm
  let n := Nat.card K * Nat.card (M ⧸ N)
  have hn : 0 < n := mul_pos Nat.card_pos Nat.card_pos
  have hm (x : M) : ∃ y, φ y = n • x := by
    change n • x ∈ N
    rw [← Submodule.Quotient.mk_eq_zero, ← N.mkQ_apply, map_nsmul]
    simp only [n, mul_smul, card_nsmul_eq_zero', smul_zero]
  have hrep (q : M ⧸ N) : ∃ x y : M, N.mkQ x = q ∧ φ y = n • x := by
    obtain ⟨x, rfl⟩ := N.mkQ_surjective q
    obtain ⟨y, hy⟩ := hm x
    exact ⟨x, y, rfl, hy⟩
  choose x y hq hy using hrep
  let F : (M ⧸ N) → K := fun q => ⟨π n hn (y q), (hK n hn _).mpr ⟨x q, (hy q).symm⟩⟩
  have hcancel : Function.Injective (fun z : M => n • z) := by
    simp only [← Nat.cast_smul_eq_nsmul ℤ]
    exact smul_right_injective M (Int.natCast_ne_zero.mpr hn.ne')
  have he (q : M ⧸ N) (a z : M) (ha : φ z = n • a) :
      (F q : X) = π n hn z ↔ q = N.mkQ a := by
    change π n hn (y q) = π n hn z ↔ _
    rw [← sub_eq_zero, ← map_sub, hπ]
    conv_rhs => lhs; rw [← hq q]
    rw [N.mkQ_apply, N.mkQ_apply, Submodule.Quotient.eq]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨w, hcancel ?_⟩
      change n • φ w = n • (x q - a)
      rw [← map_nsmul, hw, map_sub, hy, ha, smul_sub]
    · rintro ⟨w, hw⟩
      exact ⟨w, hi (by rw [map_nsmul, hw, smul_sub, map_sub, hy, ha])⟩
  apply Nat.card_congr (Equiv.ofBijective F ?_)
  constructor
  · intro q r e
    exact ((he q (x r) (y r) (hy r)).mp (congrArg Subtype.val e)).trans (hq r)
  · intro t
    have ht : n • t = 0 := by
      unfold n
      rw [mul_comm, mul_smul, card_nsmul_eq_zero', smul_zero]
    obtain ⟨z, hz⟩ := hs n hn t (congrArg (fun u : K => (u : X)) ht)
    obtain ⟨a, ha⟩ := (hK n hn z).mp (by rw [hz]; exact t.property)
    exact ⟨N.mkQ a, Subtype.ext (((he _ a z ha.symm).mpr rfl).trans hz)⟩

end Lattice

section Detection

variable (P : Prerequisites.{0}) {A : AbelianScheme ComplexBase} (u : ComplexExponential A)
    (W : DualWitness A) {ε : ℤ} {f : A ⟶ W.dual P}
    {E : LinearMap.BilinForm ℤ u.periodLattice}

private lemma detect (hε : ε = 1 ∨ ε = -1) (h : IsComplexWeilForm P u W ε f E)
    (n : ℕ) (hn : 0 < n) (y : u.periodLattice) :
    GroupScheme.Tate.levelMap complexTest (groupHom f) n (u.periodTorsionMap n hn y) = 0 ↔
      ∀ x, (n : ℤ) ∣ E x y := by
  let B := finiteWeilLevelBilinearMap P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability W.hasDual W.inverseBundle
    W.evaluation n complexTest
  let z := GroupScheme.Tate.levelMap complexTest (groupHom f) n (u.periodTorsionMap n hn y)
  have he (x : u.periodLattice) : B (u.periodTorsionMap n hn x) z = 0 ↔ (n : ℤ) ∣ E x y := by
    rw [← (complexRootValue_injective n).eq_iff, complexRootValue_zero]
    dsimp only [B, z]
    rw [← complexPolarizationWeilValue_eq_complexRootValue, h n hn x y,
      complex_exp_two_pi_I_int_div, ← zpow_mul, (Complex.isPrimitiveRoot_exp n hn.ne').zpow_eq_one_iff_dvd]
    rcases hε with rfl | rfl <;> simp
  constructor
  · intro hz x
    apply (he x).mp
    change z = 0 at hz
    rw [hz, map_zero]
  · intro hv
    have hNC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    apply (geometricFiniteWeilNondegeneracy.{0} P.preservation P.square P.universality
      P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
      relativeFiniteWeilTransition ComplexBase A W.hasDual W.geometry W.inverseBundle
      W.evaluation ℂ (𝟙 ComplexBase) n hNC).2
    intro w
    obtain ⟨x, rfl⟩ := u.periodTorsionMap_surjective n hn w
    exact (he x).mpr (hv x)

end Detection

section Coordinates

variable {I M : Type*} [Fintype I] [DecidableEq I] [AddCommGroup M]
  (b : Module.Basis I ℤ M) (E : LinearMap.BilinForm ℤ M)

private def column : M →ₗ[ℤ] M := b.toDualEquiv.symm.toLinearMap.comp E.flip

private lemma coord (i : I) (y : M) : b.coord i (column b E y) = E (b i) y := by
  change b.coord i (b.toDualEquiv.symm (E.flip y)) = _
  rw [b.coord_toDualEquiv_symm_apply]
  exact b.dualBasis_repr (E.flip y) i

private lemma divisible (n : ℕ) (y : M) :
    (∀ x, (n : ℤ) ∣ E x y) ↔ ∃ z, n • z = column b E y := by
  constructor
  · intro h
    choose v hv using (fun i => h (b i))
    let z := b.equivFun.symm v
    refine ⟨z, b.equivFun.injective (funext fun i => ?_)⟩
    rw [map_nsmul, show b.equivFun z = v from b.equivFun.apply_symm_apply v, Pi.smul_apply,
      nsmul_eq_mul]
    exact ((coord b E i y).trans (hv i)).symm
  · rintro ⟨z, hz⟩ x
    have e : n • b.toDualEquiv z = E.flip y := by
      rw [← map_nsmul, hz]
      exact b.toDualEquiv.apply_symm_apply _
    exact ⟨b.toDualEquiv z x, by
      have h := DFunLike.congr_fun e x
      rw [LinearMap.smul_apply, nsmul_eq_mul] at h
      exact h.symm⟩

private lemma determinant (hi : Function.Injective (column b E)) :
    (Matrix.of (fun i j => E (b i) (b j))).det.natAbs =
      Nat.card (M ⧸ LinearMap.range (column b E)) := by
  let := Module.Free.of_basis b
  let := Module.Finite.of_basis b
  have he : Matrix.of (fun i j => E (b i) (b j)) = LinearMap.toMatrix b b (column b E) := by
    ext i j
    rw [Matrix.of_apply, LinearMap.toMatrix_apply]
    exact (coord b E i (b j)).symm
  rw [he, LinearMap.det_toMatrix]
  exact Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective (column b E) hi).toAddEquiv

end Coordinates

end WeilIndex

open WeilIndex GroupScheme.Tate

/-- The finite Weil identity computes the degree in every integral period basis. -/
theorem complexWeilFormDegree : ComplexWeilFormDegreeStatement := by
  intro P A u W ε hε f hf E h I _ _ b z
  let K := (GroupScheme.pointsHom (groupHom f) complexTest).ker
  let L : AddSubgroup (Additive (complexTest ⟶ A.X)) := K.toAddSubgroup
  have hfin : Finite K := GroupScheme.IsIsogeny.finite_ker_pointsHom (𝟙 ComplexBase) hf
  have : Finite L := hfin
  let π (n : ℕ) (hn : 0 < n) :=
    (toSection A.toGrp complexTest n).comp (u.periodTorsionMap n hn)
  have hπ (n : ℕ) (hn : 0 < n) (y : u.periodLattice) :
      π n hn y = 0 ↔ ∃ z, n • z = y := by
    rw [← u.periodTorsionMap_eq_zero_iff n hn, ← (toSection_injective A.toGrp complexTest n).eq_iff,
      map_zero]
    rfl
  have hK (n : ℕ) (hn : 0 < n) (y : u.periodLattice) :
      π n hn y ∈ L ↔ ∃ z, n • z = column b E y := by
    rw [← divisible, ← detect P u W hε h n hn,
      ← (toSection_injective (W.dual P).toGrp complexTest n).eq_iff, map_zero]
    rfl
  have hs (n : ℕ) (hn : 0 < n) (x : Additive (complexTest ⟶ A.X)) (hx : n • x = 0) :
      ∃ y, π n hn y = x := by
    let w : Level A.toGrp complexTest n := Additive.ofMul
      ⟨x.toMul, (mem_levelGroup A.toGrp complexTest n _).mpr hx⟩
    obtain ⟨y, hy⟩ := u.periodTorsionMap_surjective n hn w
    exact ⟨y, congrArg (toSection A.toGrp complexTest n) hy⟩
  let := Module.Free.of_basis b
  let := Module.Finite.of_basis b
  have hi := WeilIndex.injective L _ π hπ hK b
  rw [determinant b E hi, WeilIndex.card L _ π hπ hK hi hs,
    IsogenyKernelCard.finrank_eq_natCard_ker f hf z]
  rfl

end Langlands.AbelianScheme
