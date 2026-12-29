import Langlands.Endoscopy.Weighted.OriginMatrixWeights
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Adjoint coefficients of signed Chevalley root elements -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open SplitExistence Finset Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj GeometricLie Classical Langlands.GroupScheme.Lie.FieldLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

section Polynomial

variable {n : ℕ} {L : Type*} [Field L]

local notation "Mat" => Matrix (Fin n) (Fin n) L

/-- For a divided-power family, this operator gives the coefficient of `s ^ m` in
`divExp e (z * s) * X * divExp e (-(z * s))`. -/
def conjugationCoeff (e : ℕ → Matrix (Fin n) (Fin n) ℤ) (z : L) (m : ℕ) : Module.End L Mat where
  toFun X := ∑ p ∈ antidiagonal m, (z ^ p.1 * (-z) ^ p.2) •
    ((e p.1).map (Int.castRingHom L) * X * (e p.2).map (Int.castRingHom L))
  map_add' X Y := by simp only [mul_add, add_mul, smul_add, sum_add_distrib]
  map_smul' c X := by
    simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

variable {e : ℕ → Matrix (Fin n) (Fin n) ℤ} (he : IsDividedPowerFamily e) (z : L)
include he

theorem conjugationCoeff_zero (X : Mat) : conjugationCoeff e z 0 X = X := by
  simp [conjugationCoeff, he.zero]

theorem conjugationCoeff_one (X : Mat) : conjugationCoeff e z 1 X =
    (z • (e 1).map (Int.castRingHom L)) * X - X * (z • (e 1).map (Int.castRingHom L)) := by
  simp [conjugationCoeff, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    he.zero, sub_eq_add_neg, add_comm]

theorem conjugationCoeff_vanish {m : ℕ} (hm : 2 * n < m) : conjugationCoeff e z m = 0 := by
  apply LinearMap.ext
  intro X
  simp only [conjugationCoeff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
  apply sum_eq_zero
  intro p hp
  have := mem_antidiagonal.mp hp
  rcases show n < p.1 ∨ n < p.2 by omega with h | h <;> simp [he.eq_zero _ h]

theorem conjugation_expansion (s : L) (X : Mat) :
    divExp e (z * s) * X * divExp e (-(z * s)) =
      ∑ m ∈ range (2 * n + 1), s ^ m • conjugationCoeff e z m X := by
  let E := fun m => (e m).map (Int.castRingHom L)
  let f : ℕ × ℕ → Mat := fun p => s ^ (p.1 + p.2) •
    ((z ^ p.1 * (-z) ^ p.2) • (E p.1 * X * E p.2))
  have hL : divExp e (z * s) * X * divExp e (-(z * s)) =
      ∑ p ∈ range (n+1) ×ˢ range (n+1), f p := by
    rw [divExp, divExp, sum_mul, sum_mul_sum, sum_product]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    change ((z * s) ^ a • E a) * X * ((-(z * s)) ^ b • E b) = f (a,b)
    rw [smul_mul_assoc, smul_mul_smul_comm]
    simp only [f, smul_smul, pow_add, ← neg_mul, mul_pow]
    congr 1
    ring
  have hR : ∑ m ∈ range (2*n+1), s ^ m • conjugationCoeff e z m X =
      ∑ m ∈ range (2*n+1), ∑ p ∈ antidiagonal m, f p := by
    refine sum_congr rfl fun m _ => ?_
    simp only [conjugationCoeff, LinearMap.coe_mk, AddHom.coe_mk, smul_sum]
    refine sum_congr rfl fun p hp => ?_
    simp only [f, mem_antidiagonal.mp hp, E]
  rw [hL, hR, sum_sigma']
  symm
  refine sum_bij_ne_zero (fun x _ _ => x.2) ?_ ?_ ?_ ?_
  · rintro ⟨m, a, b⟩ _ hf
    simp only [mem_product, mem_range]
    by_contra h
    rcases show n < a ∨ n < b by omega with ha | hb
    · exact hf (by simp [f, E, he.eq_zero a ha])
    · exact hf (by simp [f, E, he.eq_zero b hb])
  · rintro ⟨m, a, b⟩ hx _ ⟨m', a', b'⟩ hx' _ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at hx hx'
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have : m = m' := by omega
    subst this
    rfl
  · rintro ⟨a, b⟩ hp hf
    refine ⟨⟨a+b,a,b⟩, ?_, hf, rfl⟩
    simp only [mem_product, mem_range] at hp
    simp only [mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal, and_true]
    omega
  · intros; rfl

omit he in
private theorem coefficient_unique [Infinite L] {s : Finset ℕ} {f g : ℕ → Mat}
    (h : ∀ t : L, ∑ m ∈ s, t ^ m • f m = ∑ m ∈ s, t ^ m • g m) {m : ℕ} (hm : m ∈ s) :
    f m = g m := by
  ext a b
  have hp : ∑ k ∈ s, Polynomial.monomial k (f k a b) =
      ∑ k ∈ s, Polynomial.monomial k (g k a b) := by
    apply Polynomial.funext
    intro t
    have ht := congrArg (fun A : Mat => A a b) (h t)
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.eval_finsetSum,
      Polynomial.eval_monomial, mul_comm] using ht
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hm] using
    congrArg (fun q : Polynomial L => q.coeff m) hp

omit he in
private theorem product_bound (v : AddValuation L (WithTop ℝ)) {a b : WithTop ℝ} {M N : Mat}
    (hM : ∀ i j, a ≤ v (M i j)) (hN : ∀ i j, b ≤ v (N i j)) (i j : Fin n) :
    a + b ≤ v ((M * N) i j) := by
  rw [Matrix.mul_apply]
  apply AddValuation.map_le_sum
  intro p _
  rw [AddValuation.map_mul]
  exact add_le_add (hM _ _) (hN _ _)

omit he in
theorem conjugationCoeff_bound (v : AddValuation L (WithTop ℝ)) (hz : v z = 0) (m : ℕ)
    {d : WithTop ℝ} {X : Mat} (hX : ∀ i j, d ≤ v (X i j)) (i j : Fin n) :
    d ≤ v (conjugationCoeff e z m X i j) := by
  have hi (k : ℕ) (a b : Fin n) : 0 ≤ v ((e k).map (Int.castRingHom L) a b) :=
    zero_le_addValuation_intCast _ _
  simp only [conjugationCoeff, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply]
  apply AddValuation.map_le_sum
  intro p _
  rw [Matrix.smul_apply, smul_eq_mul, AddValuation.map_mul, AddValuation.map_mul,
    AddValuation.map_pow, AddValuation.map_pow, AddValuation.map_neg, hz, smul_zero,
    smul_zero, zero_add, zero_add]
  simpa only [zero_add, add_zero] using product_bound v (product_bound v (hi p.1) hX) (hi p.2) i j

omit he in
theorem conjugationCoeff_weight {Y : Type*} [AddCommGroup Y] {wt : Fin n → Y} {α χ : Y}
    (hE : ∀ k : ℕ, IsWtHom wt (k • α) (e k)) (m : ℕ) {X : Mat} (hX : IsWtHom wt χ X) :
    IsWtHom wt (χ + m • α) (conjugationCoeff e z m X) := by
  simp only [conjugationCoeff, LinearMap.coe_mk, AddHom.coe_mk]
  apply IsWtHom.sum
  intro p hp
  rw [← mem_antidiagonal.mp hp, add_smul, ← add_assoc]
  exact (((hE _).map (Int.castRingHom L) |>.mul hX).mul'
    ((hE _).map (Int.castRingHom L))).smul _

end Polynomial

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}

local notation "K" => SeparableClosure F
local notation "ord" => LocalField.algebraicExtensionAddValuation F K
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G
attribute [local instance] affineBaseChange

/-- From the rational points over the separable closure to geometric points in the chart. -/
def atChart (C : Chart R P) : rationalPoints (extG C.G) ≃* GeometricLie.Points K C.G :=
  ((AffineWeil.sectionsCoeffEquiv K (extG C.G)).trans
    (Lie.affineBaseChangeEquiv F K C.G K)).trans (MulAut.conj C.g)

theorem atChart_torus (t : rationalPoints C.p.toSplitPinning.torus.toGrp) :
    C.atChart (rationalPoints.map C.p.toSplitPinning.inclusion t) =
      C.point (AffineWeil.sectionsCoeffEquiv K _ t) := by
  simp only [atChart, MulEquiv.trans_apply, MulAut.conj_apply, AffineWeil.sectionsCoeffEquiv_target,
    Chart.point]

namespace SignedModel

variable (T : C.SignedModel)
local notation "V" => Additive (lieKernel (Chart.G C) K)

theorem mat_adjoint (g : rationalPoints (extG C.G)) (X : V) :
    let Q := modelMatrix (p := C.p.toSplitPinning) T.H (AffineWeil.sectionsCoeffEquiv K _ g)
    T.mat (adjoint C.G K (C.atChart g) X) = Q.val * T.mat X * (Q⁻¹).val := by
  let h := AffineWeil.sectionsCoeffEquiv K _ g
  let h' := Lie.affineBaseChangeEquiv F K C.G K h
  have e : adjoint C.G K C.g⁻¹ (adjoint C.G K (C.atChart g) X) =
      adjoint C.G K h' (adjoint C.G K C.g⁻¹ X) := by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
    change adjoint C.G K (C.g⁻¹ * (C.g * h' * C.g⁻¹)) X = _
    rw [← mul_assoc, inv_mul_cancel_left]
  let L := Lie.kernelBaseChangeLinearEquiv F K C.G K
  have eh (Y : V) : L.symm (adjoint C.G K h' Y) =
      adjoint (extG C.G) K h (L.symm Y) := by
    rw [LinearEquiv.symm_apply_eq]
    unfold L
    rw [Lie.kernelBaseChangeLinearEquiv_adjoint, LinearEquiv.apply_symm_apply]
  dsimp only
  rw [mat_apply, e, eh, pinnedLieMatrix_adjoint, mat_apply]

/-- The signed root elements in geometric points. -/
def elem (a : R) : Multiplicative K →* GeometricLie.Points K C.G where
  toFun s := C.atChart (C.p.toSplitPinning.chevalleyRootCoordEquiv T.H (C.L.index.symm a)
    (Multiplicative.ofAdd (T.sign a * s.toAdd))).val
  map_one' := by simp
  map_mul' x y := by simp [mul_add]

theorem root_matrix (j : C.p.rootIndex) (s : K) :
    modelMatrix (p := C.p.toSplitPinning) T.H (AffineWeil.sectionsCoeffEquiv K _
      (C.p.toSplitPinning.chevalleyRootCoordEquiv T.H j (Multiplicative.ofAdd s)).val) = T.E.x j s := by
  rw [← C.p.toSplitPinning.chevalleyRootParametrization_rationalPoint]
  change modelMatrix (p := C.p.toSplitPinning) T.H ((ringTestSelfIso K).hom ≫
    LocalSplitCell.rootPoint (C.p.toSplitPinning.chevalleyRootParametrization T.H j).hom (Over.mk (𝟙 _))
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv s)) = _
  rw [LocalSplitCell.comp_rootPoint, modelMatrix_rootPoint]
  congr 1
  change (ChevalleyData.affSecEquiv K (CommAlgCat.of K K)).symm
    (Scheme.Hom.appTop (𝟙 (Spec (CommRingCat.of K))) ((Scheme.ΓSpecIso (CommRingCat.of K)).inv s)) = s
  rw [Scheme.Hom.id_appTop, CommRingCat.id_apply]
  exact (ChevalleyData.affSecEquiv K (CommAlgCat.of K K)).symm_apply_apply s

/-- Matrix coefficients before restricting the endomorphisms to the Lie algebra. -/
def operator (a : R) := conjugationCoeff (T.E.e (C.L.index.symm a)) (T.sign a)

theorem matrix_expansion (a : R) (s : K) (X : V) :
    T.mat (adjoint C.G K (T.elem a (.ofAdd s)) X) =
      ∑ n ∈ range (2 * T.E.n + 1), s ^ n • T.operator a n (T.mat X) := by
  change T.mat (adjoint C.G K (C.atChart (C.p.toSplitPinning.chevalleyRootCoordEquiv T.H (C.L.index.symm a)
    (.ofAdd (T.sign a * s))).val) X) = _
  rw [mat_adjoint]
  rw [T.root_matrix, ← T.E.x_neg, T.E.coe_x, T.E.coe_x]
  exact conjugation_expansion (T.E.isDividedPowerFamily _) _ _ _

/-- A linear retraction serves to read the coefficients back in the Lie algebra. -/
def retract : Matrix (Fin T.E.n) (Fin T.E.n) K →ₗ[K] V :=
  (T.mat.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr T.injective)).choose

theorem retract_mat (X : V) : T.retract (T.mat X) = X :=
  LinearMap.congr_fun
    (T.mat.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr T.injective)).choose_spec X

def coeff (a : R) (n : ℕ) : Module.End K V := T.retract.comp ((T.operator a n).comp T.mat)

theorem expansion (a : R) (s : K) (X : V) :
    adjoint C.G K (T.elem a (.ofAdd s)) X =
      ∑ n ∈ range (2 * T.E.n + 1), s ^ n • T.coeff a n X := by
  have h := congrArg T.retract (T.matrix_expansion a s X)
  rw [T.retract_mat, map_sum] at h
  simp only [map_smul] at h
  exact h

theorem vanish (a : R) (n : ℕ) (hn : 2 * T.E.n < n) : T.operator a n = 0 :=
  conjugationCoeff_vanish (T.E.isDividedPowerFamily _) _ hn

/-- Uniqueness over the infinite field shows that each matrix coefficient actually
preserves the embedded Lie algebra. -/
theorem mat_coeff (a : R) (n : ℕ) (X : V) :
    T.mat (T.coeff a n X) = T.operator a n (T.mat X) := by
  have := _root_.infinite_of_isSepClosed K
  by_cases hn : 2 * T.E.n < n
  · simp [coeff, T.vanish a n hn]
  refine coefficient_unique (m := n) (f := fun m => T.mat (T.coeff a m X))
    (g := fun m => T.operator a m (T.mat X)) (s := range (2 * T.E.n + 1)) ?_
    (mem_range.mpr (by omega))
  intro s
  have h := T.matrix_expansion a s X
  rw [T.expansion, map_sum] at h
  simp only [map_smul] at h
  exact h

/-- The signed family, with the full polynomial of its adjoint action. -/
def rootElements : C.RootElements where
  elem := T.elem
  coeff := T.coeff
  degree := 2 * T.E.n
  expansion := T.expansion
  coeff_eq_zero a n hn := by simp [coeff, T.vanish a n hn]
  coeff_zero a := by
    apply LinearMap.ext
    intro X
    apply T.injective
    rw [T.mat_coeff, Module.End.one_apply]
    exact conjugationCoeff_zero (T.E.isDividedPowerFamily _) _ _
  coeff_one a X := by
    apply T.injective
    rw [T.mat_coeff, T.mat_lie, T.mat_root]
    exact conjugationCoeff_one (T.E.isDividedPowerFamily _) _ _
  weight a n := by
    intro χ X h
    rw [T.weight_iff, T.mat_coeff]
    exact conjugationCoeff_weight _ (T.power_weight a) n ((T.weight_iff χ X).mp h)
  integral a n := by
    intro X h
    rw [T.bound_iff, T.mat_coeff]
    exact conjugationCoeff_bound _ ord (T.sign_ord a) n ((T.bound_iff 0 X).mp h)

theorem coeff_depth (a : R) (n : ℕ) {d : ℚ} {X : V} (h : C.splitBound 0 d X) :
    C.splitBound 0 d (T.coeff a n X) := by
  rw [T.bound_iff, T.mat_coeff]
  exact conjugationCoeff_bound _ ord (T.sign_ord a) n ((T.bound_iff d X).mp h)

private theorem preserves (a : R) (s : K) (hs : 0 ≤ ord s) (d : ℚ) (X : V)
    (h : C.splitBound 0 d X) : C.splitBound 0 d (adjoint C.G K (T.elem a (.ofAdd s)) X) := by
  rw [T.bound_iff, T.expansion, map_sum]
  intro i j
  rw [Matrix.sum_apply]
  apply AddValuation.map_le_sum
  intro n _
  rw [map_smul, Matrix.smul_apply, smul_eq_mul, AddValuation.map_mul, AddValuation.map_pow]
  exact le_trans (zero_add _).symm.le (add_le_add (nsmul_nonneg hs n)
    ((T.bound_iff d _).mp (T.coeff_depth a n h) i j))

theorem stabilizes (a : R) (s : K) (hs : 0 ≤ ord s) :
    T.elem a (.ofAdd s) ∈ C.splitStabilizer 0 := by
  intro d X
  refine ⟨fun h => ?_, T.preserves a s hs d X⟩
  have h' := T.preserves a (-s) (by rwa [AddValuation.map_neg]) d _ h
  rwa [ofAdd_neg, map_inv, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
    map_one, Module.End.one_apply] at h'

end SignedModel
end Langlands.Endoscopy.Weighted.Facet.Chart
