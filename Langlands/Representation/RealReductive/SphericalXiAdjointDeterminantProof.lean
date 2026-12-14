import Langlands.Representation.RealReductive.SphericalXiAdjointDeterminantStatement
import Batteries.Tactic.OpenPrivate

open Module Set

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

namespace AdjointDet

variable {ι : Type w} [Fintype ι] [DecidableEq ι]

private theorem column_bound {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (A B D : X → Matrix ι ι ℂ) (ha : Continuous A) (hb : Continuous B) (hd : Continuous D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : X) (t : ι → ℝ), (∀ i, 0 < t i) →
      ‖(A x + B x * Matrix.diagonal (fun j => (t j : ℂ))).det * (D x).det‖ ≤
        C * ∏ j, max 1 (t j) := by
  let P := X × (ι → Set.Icc (0 : ℝ) 1) × (ι → Set.Icc (0 : ℝ) 1)
  let M := fun p : P => Matrix.of fun i j =>
    A p.1 i j * ((p.2.1 j : ℝ) : ℂ) + B p.1 i j * ((p.2.2 j : ℝ) : ℂ)
  have hm : Continuous M := by
    apply continuous_matrix
    intro i j
    simp only [M, Matrix.of_apply]
    exact (((ha.comp continuous_fst).matrix_elem i j).mul (by fun_prop)).add
      (((hb.comp continuous_fst).matrix_elem i j).mul (by fun_prop))
  obtain ⟨C,hC⟩ := (isCompact_univ (X := P)).bddAbove_image
    (hm.matrix_det.mul (hd.comp continuous_fst).matrix_det).norm.continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun x t ht => ?_⟩
  let s := fun i => max 1 (t i)
  have hs (i) : 0 < s i := zero_lt_one.trans_le (le_max_left _ _)
  let y : ι → Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨1 / s i, div_nonneg zero_le_one (hs i).le, (div_le_one (hs i)).mpr (le_max_left _ _)⟩
  let z : ι → Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨t i / s i, div_nonneg (ht i).le (hs i).le, (div_le_one (hs i)).mpr (le_max_right _ _)⟩
  let p : P := (x, y, z)
  have hmc : ‖(M p).det * (D x).det‖ ≤ max 0 C :=
    (show ‖(M p).det * (D x).det‖ ≤ C from hC ⟨p, mem_univ _, rfl⟩).trans (le_max_right _ _)
  have he : A x + B x * Matrix.diagonal (fun j => (t j : ℂ)) =
      Matrix.of fun i j => (s j : ℂ) * M p i j := by
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.of_apply, M, p, y, z,
      Complex.ofReal_div, Complex.ofReal_one]
    have hne : (s j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs j).ne'
    field_simp
  rw [he, Matrix.det_mul_row, mul_assoc, norm_mul, norm_prod, mul_comm]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hs _)]
  exact mul_le_mul_of_nonneg_right hmc (Finset.prod_nonneg fun i _ => (hs i).le)

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G)

local notation "𝔤" => R.lieAlgebra

private def mat (a b : Basis ι ℝ 𝔤) (g : G) : Matrix ι ι ℂ :=
  Complex.ofRealHom.mapMatrix (LinearMap.toMatrix b a (R.adjoint g).toLinearMap)

private theorem mat_mul (a b c : Basis ι ℝ 𝔤) (x y : G) :
    mat R a c (x * y) = mat R a b x * mat R b c y := by
  unfold mat
  rw [← map_mul, ← LinearMap.toMatrix_comp, map_mul]
  rfl

private theorem mat_cont (a b : Basis ι ℝ 𝔤) : Continuous (mat R a b) := by
  apply continuous_matrix
  intro i j
  simp only [mat, RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply]
  exact R.continuous_apply_adjoint (Complex.ofRealCLM.toLinearMap.comp (a.coord i)) (b j)

private theorem mat_diag (a : Basis ι ℝ 𝔤) (g : G) (t : ι → ℝ)
    (hg : ∀ i, R.adjoint g (a i) = t i • a i) :
    mat R a a g = Matrix.diagonal (fun i => (t i : ℂ)) := by
  ext i j
  simp only [mat, RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply]
  change ((a.repr (R.adjoint g (a j)) i : ℝ) : ℂ) = _
  rw [hg, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
    Matrix.diagonal_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

private theorem basis_bound (a b : Basis ι ℝ 𝔤) (S : Set (Matrix ι ι ℂ)) (hS : IsCompact S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k l : R.maximalCompact) (g : G) (t : ι → ℝ),
      (∀ j, 0 < t j) → (∀ j, R.adjoint g (b j) = t j • b j) →
      ∀ U ∈ S, ∀ V ∈ S, ‖(U + V * mat R a a ((k : G) * g * (l : G))).det‖ ≤
        C * ∏ j, max 1 (t j) := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let P := fun x : S × S × R.maximalCompact × R.maximalCompact => x.1.val * mat R a b (x.2.2.2.val)⁻¹
  let Q := fun x : S × S × R.maximalCompact × R.maximalCompact => x.2.1.val * mat R a b x.2.2.1.val
  let D := fun x : S × S × R.maximalCompact × R.maximalCompact => mat R b a x.2.2.2.val
  have hp : Continuous P := Continuous.mul (by fun_prop) ((mat_cont R a b).comp (by fun_prop))
  have hq : Continuous Q := Continuous.mul (by fun_prop) ((mat_cont R a b).comp (by fun_prop))
  have hd : Continuous D := (mat_cont R b a).comp (by fun_prop)
  obtain ⟨C,hC,h⟩ := column_bound P Q D hp hq hd
  refine ⟨C,hC,fun k l g t ht he U hu V hv => ?_⟩
  have H := h (⟨U,hu⟩,⟨V,hv⟩,k,l) t ht
  have hi : mat R a a 1 = 1 := by
    unfold mat
    rw [map_one]
    change Complex.ofRealHom.mapMatrix (LinearMap.toMatrix a a LinearMap.id) = _
    rw [LinearMap.toMatrix_id, map_one]
  simp only [P, Q, D] at H
  rw [← Matrix.det_mul, Matrix.add_mul, Matrix.mul_assoc U, ← mat_mul, inv_mul_cancel,
    hi, Matrix.mul_one, ← mat_diag R b g t he, Matrix.mul_assoc V, ← mat_mul,
    Matrix.mul_assoc V, ← mat_mul] at H
  exact H

end AdjointDet

open AdjointDet

namespace RealReductiveGroup.IwasawaCoordinates

open private rootSum rootSum_bijective from
  Langlands.Representation.RealReductive.SphericalXiDiscriminant
open private ad_dagger_root from Langlands.Representation.RealReductive.IwasawaLogDerivativeTrace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup A G} (d : R.IwasawaCoordinates)

local notation "𝔤" => R.lieAlgebra
local notation "N₀" => R.iwasawaNilpotentSpace (d.direction : 𝔤)
local notation "Z₀" => Module.End.eigenspace (LieAlgebra.ad ℝ 𝔤 (d.direction : 𝔤)) 0

private theorem chamber_det {ι : Type w} [Fintype ι] [DecidableEq ι]
    (f : Basis ι ℝ 𝔤) (S : Set (Matrix ι ι ℂ)) (hS : IsCompact S)
    {n : ℕ} (b : Basis (Fin n) ℝ N₀) (α : Fin n → Module.Dual ℝ d.split)
    (hroot : ∀ i (H : d.split), ⁅(H : 𝔤), (b i : 𝔤)⁆ = α i H • (b i : 𝔤))
    (hrho : ∀ H, 2 * d.rho H = ∑ i, α i H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k l : R.maximalCompact) (H : d.split), (∀ i, 0 ≤ α i H) →
      ∀ U ∈ S, ∀ V ∈ S, ‖(U + V * mat R f f ((k : G) * R.exp (H : 𝔤) * (l : G))).det‖ ≤
        C * Real.exp (2 * d.rho H) := by
  let e := LinearEquiv.ofBijective (rootSum d) (rootSum_bijective d)
  let a := Module.finBasis ℝ Z₀
  let u := (b.prod (a.prod b)).map e
  let σ := Fintype.equivOfCardEq ((finrank_eq_card_basis u).symm.trans (finrank_eq_card_basis f))
  obtain ⟨C, hC, hc⟩ := basis_bound R f (u.reindex σ) S hS
  refine ⟨C, hC, fun k l H hH U hu V hv => ?_⟩
  let t : Fin n ⊕ Fin (Module.finrank ℝ Z₀) ⊕ Fin n → ℝ :=
    Sum.elim (fun i => α i H) (Sum.elim 0 (fun i => -α i H))
  have he (j) : ⁅(H : 𝔤), u j⁆ = t j • u j := by
    rcases j with i | i | i
    · have h : u (.inl i) = (b i : 𝔤) := by
        simp [u, e, Module.Basis.prod_apply, rootSum]
      rw [h]; exact hroot i H
    · have h : u (.inr (.inl i)) = (a i : 𝔤) := by
        simp [u, e, Module.Basis.prod_apply, rootSum]
      rw [h]
      change _ = (0 : ℝ) • _
      rw [zero_smul]
      apply (d.isRegular _).mp _ H
      simpa only [LieAlgebra.ad_apply, zero_smul] using
        (Module.End.mem_eigenspace_iff.mp (a i).property :
          LieAlgebra.ad ℝ 𝔤 (d.direction : 𝔤) (a i) = (0 : ℝ) • (a i : 𝔤))
    · have h : u (.inr (.inr i)) = R.daggerLie (b i : 𝔤) := by
        simp [u, e, Module.Basis.prod_apply, rootSum]
      rw [h]; exact ad_dagger_root d b α hroot H i
  have hAd (j) : R.adjoint (R.exp (H : 𝔤)) (u j) = Real.exp (t j) • u j := by
    simpa only [one_smul, one_mul] using adjoint_exp_smul_of_lie_eq_smul (he j) 1
  refine (hc k l _ (fun j => Real.exp (t (σ.symm j))) (fun _ => Real.exp_pos _)
    (fun j => by simp only [Basis.reindex_apply]; exact hAd _) U hu V hv).trans_eq ?_
  rw [σ.symm.prod_comp (fun j => max 1 (Real.exp (t j))), hrho, Real.exp_sum,
    Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [t, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Real.exp_zero,
    max_self, Finset.prod_const_one, max_eq_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hH _))),
    max_eq_right (Real.one_le_exp_iff.mpr (hH _)), mul_one]

end RealReductiveGroup.IwasawaCoordinates

open RealReductiveGroup

/-- Spherical decay offsets square roots of determinants of affine expressions
in the adjoint matrix, uniformly for compact families of coefficients. -/
theorem sphericalXiAdjointDeterminant
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : SphericalXiAdjointDeterminantStatement.{u,v,w} R := by
  intro d ι _ _ a S hS
  obtain ⟨n, b, α, hpos, hroot, hrho⟩ := d.positiveRootBasis
  obtain ⟨C, hC, hc⟩ := d.chamber_det a S hS b α hroot hrho
  obtain ⟨D, m, hD, hd⟩ := d.sphericalXiChamberPolynomialBound b α hpos hroot
  refine ⟨Real.sqrt C * D + 1, m, by positivity, fun g hg U hu V hv => ?_⟩
  obtain ⟨H, _, hH, k, l, he⟩ := d.positiveCartanChamber b α hpos hroot ⟨g,hg⟩
  change g = _ at he
  let X : R.pSpace := ⟨H, d.isMaximalAbelian.prop.1 H.property⟩
  have hle : Real.sqrt ‖(U + V * mat R a a g).det‖ ≤ Real.sqrt C * Real.exp (d.rho H) := by
    rw [he]
    refine (Real.sqrt_le_sqrt (hc k l H hH U hu V hv)).trans_eq ?_
    rw [Real.sqrt_mul hC, two_mul, Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]
  have hlen := R.cartanLength_nonneg g
  refine (mul_le_mul_of_nonneg_right hle (sphericalXi_pos d g).le).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)))
  rw [he, sphericalXi_mul_compact, sphericalXi_compact_mul, R.cartanLength_mul_exp_mul k l X]
  refine (mul_le_mul_of_nonneg_left (hd H hH) (by positivity)).trans_eq ?_
  have ht : Real.exp (d.rho H) * Real.exp (-d.rho H) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  change _ = _ * (1 + R.cartanLength (R.exp (H : R.lieAlgebra))) ^ m
  calc
    _ = Real.exp (d.rho H) * Real.exp (-d.rho H) * (Real.sqrt C * D *
        (1 + R.cartanLength (R.exp (H : R.lieAlgebra))) ^ m) := by ring
    _ = _ := by rw [ht, one_mul]

end Langlands.RealReductive
