import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Langlands.Representation.RealReductive.CartanLengthGeometry
import Langlands.Representation.RealReductive.CartanRootCharacterContinuous
import Langlands.Representation.RealReductive.FullSliceCharacterConjugation
import Langlands.Representation.RealReductive.IwasawaCompactRootBasis
import Langlands.Representation.RealReductive.IwasawaLogDerivativeTrace
import Langlands.Representation.RealReductive.IwasawaPositiveRootBasis
import Langlands.Representation.RealReductive.SphericalXiChamberPolynomialBound
import Langlands.Representation.RealReductive.UnitaryCoefficientDerivative
import Langlands.Representation.RealReductive.WeylDiscriminantRank

/-! # A polynomial majorant for the spherical function times the square root of the discriminant -/

noncomputable section

set_option autoImplicit false

open Set Function Module
open private nilpotent_disjoint_zero_sup_dagger dagger_mem_eigenspace dagger_dagger from
  Langlands.Representation.RealReductive.IwasawaCompactRootBasis
open private ad_dagger_root from Langlands.Representation.RealReductive.IwasawaLogDerivativeTrace

namespace Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates

private theorem coeff_bound (ι : Type*) [Fintype ι] [DecidableEq ι] (l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : Matrix ι ι ℝ) (w : ι → ℝ), (∀ i, 1 ≤ w i) →
      (∀ i j, |M i j| ≤ w j) → |M.charpoly.coeff l| ≤ C * ∏ i, w i := by
  by_cases hl : l ≤ Fintype.card ι
  · let k := Fintype.card ι - l
    let c (s : Finset ι) := ∑ σ : Equiv.Perm s, |((Equiv.Perm.sign σ : ℤ) : ℝ)|
    refine ⟨∑ s ∈ Finset.univ.powersetCard k, c s, by unfold c; positivity, ?_⟩
    intro M w hw hb
    have he := M.charpoly_coeff_eq_sum_minors k (Nat.sub_le _ _)
    rw [show Fintype.card ι - k = l by omega] at he
    rw [he, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    unfold c
    rw [Matrix.det_apply', Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    rw [abs_mul, Finset.abs_prod]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc
      _ ≤ ∏ i : s, w i := Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hb (σ i) i)
      _ = ∏ i ∈ s, w i := Finset.prod_attach s w
      _ ≤ ∏ i, w i := Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
        (fun i _ => zero_le_one.trans (hw i)) (fun i _ _ => hw i)
  · refine ⟨0, le_rfl, fun M w _ _ => ?_⟩
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [Matrix.charpoly_natDegree_eq_dim,
      ← not_le]), abs_zero, zero_mul]

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (d : R.IwasawaCoordinates)

local notation "𝔤" => R.lieAlgebra
local notation "N₀" => R.iwasawaNilpotentSpace (d.direction : 𝔤)
local notation "Z₀" => Module.End.eigenspace (LieAlgebra.ad ℝ 𝔤 (d.direction : 𝔤)) 0

private def rootSum : N₀ × (Z₀ × N₀) →ₗ[ℝ] 𝔤 :=
  (N₀).subtype.coprod ((Z₀).subtype.coprod (R.daggerLie.comp (N₀).subtype))

private theorem rootSum_bijective : Bijective d.rootSum := by
  have hdis := Submodule.disjoint_def.mp (nilpotent_disjoint_zero_sup_dagger d)
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨y,z,w⟩ h
    change (y : 𝔤) + ((z : 𝔤) + R.daggerLie w) = 0 at h
    have hy : y = 0 := by
      refine Subtype.ext (hdis y y.property ?_)
      rw [eq_neg_of_add_eq_zero_left h]
      exact Submodule.neg_mem _ (Submodule.mem_sup.mpr ⟨_, z.property, _, ⟨_, w.property, rfl⟩, rfl⟩)
    subst y
    rw [Submodule.coe_zero, zero_add] at h
    have hw : w = 0 := by
      refine Subtype.ext (hdis w w.property (Submodule.mem_sup_left ?_))
      have hz := dagger_mem_eigenspace d z.property
      rw [neg_zero] at hz
      have he := congrArg R.daggerLie (eq_neg_of_add_eq_zero_right h)
      rw [dagger_dagger, map_neg] at he
      rw [he]
      exact Submodule.neg_mem _ hz
    subst w
    simp only [Submodule.coe_zero, map_zero, add_zero] at h
    have hz : z = 0 := Subtype.ext h
    subst z
    rfl
  · intro X
    have hx : X ∈ N₀ ⊔ Z₀ ⊔ Submodule.map R.daggerLie N₀ := by
      rw [R.iwasawaNilpotentSpace_sup_zero_sup_dagger_eq_top
        (d.isMaximalAbelian.prop.1 d.direction.property)]
      trivial
    obtain ⟨u, hu, _, ⟨w, hw, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hu
    exact ⟨(⟨y,hy⟩, ⟨z,hz⟩, ⟨w,hw⟩), (add_assoc _ _ _).symm⟩

private theorem discriminant_bound_of_basis {ι : Type*} [Fintype ι] (a : Basis ι ℝ 𝔤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : R.maximalCompact) (g : G) (s : ι → ℝ),
      (∀ j, R.adjoint g (a j) = s j • a j) →
      |R.weylDiscriminant ((k : G) * g)| ≤ C * ∏ j, max 1 |s j| := by
  classical
  have h (p : ι × ι) : ∃ A : ℝ, ∀ k : R.maximalCompact,
      |a.coord p.1 (R.adjoint (k : G) (a p.2))| + |a.coord p.1 (a p.2)| ≤ A := by
    have hc : Continuous (fun g : G => a.coord p.1 (R.adjoint g (a p.2))) :=
      (Complex.reCLM.continuous.comp
        (R.continuous_apply_adjoint (Complex.ofRealCLM.toLinearMap.comp (a.coord p.1))
          (a p.2))).congr fun _ => Complex.ofReal_re _
    obtain ⟨A, hA⟩ := (isCompact_univ (X := R.maximalCompact)).bddAbove_image
      ((hc.comp continuous_subtype_val).abs.add
        (continuous_const (y := |a.coord p.1 (a p.2)|))).continuousOn
    exact ⟨A, fun k => hA ⟨k, mem_univ _, rfl⟩⟩
  choose B hB using h
  obtain ⟨A, hA⟩ := (Set.finite_range B).bddAbove
  obtain ⟨C, hC, hc⟩ := coeff_bound ι (LieAlgebra.rank ℝ 𝔤)
  let D := max 1 A
  have hd : 1 ≤ D := le_max_left _ _
  refine ⟨C * D ^ Fintype.card ι, by have := zero_le_one.trans hd; positivity, ?_⟩
  intro k g s hs
  rw [R.weylDiscriminant_eq_coeff_adjointDifference_at_rank, ← LinearMap.charpoly_toMatrix _ a,
    mul_assoc, ← Finset.card_univ (α := ι), ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  refine hc _ _ (fun j => one_le_mul_of_one_le_of_one_le hd (le_max_left _ _)) ?_
  intro i j
  rw [LinearMap.toMatrix_apply, adjointDifference_apply, map_mul, LinearEquiv.mul_apply, hs,
    map_smul]
  change |a.coord i (s j • R.adjoint (k : G) (a j) - a j)| ≤ _
  rw [map_sub, map_smul, smul_eq_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, mul_comm |s j|]
  have he : |a.coord i (R.adjoint (k : G) (a j))| + |a.coord i (a j)| ≤ D :=
    (hB (i,j) k).trans ((hA (mem_range_self (i,j))).trans (le_max_right _ _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (zero_le_one.trans (le_max_left _ _)))
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
    (le_mul_of_one_le_right (abs_nonneg _) (le_max_left _ _))

set_option maxHeartbeats 600000 in
private theorem chamber_discriminant {n : ℕ} (b : Basis (Fin n) ℝ N₀)
    (α : Fin n → Module.Dual ℝ d.split)
    (hroot : ∀ i (H : d.split), ⁅(H : 𝔤), (b i : 𝔤)⁆ = α i H • (b i : 𝔤))
    (hrho : ∀ H, 2 * d.rho H = ∑ i, α i H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : R.maximalCompact) (H : d.split), (∀ i, 0 ≤ α i H) →
      |R.weylDiscriminant ((k : G) * R.exp (H : 𝔤))| ≤ C * Real.exp (2 * d.rho H) := by
  let e := LinearEquiv.ofBijective d.rootSum d.rootSum_bijective
  let a := Module.finBasis ℝ Z₀
  let u := (b.prod (a.prod b)).map e
  obtain ⟨C, hC, hc⟩ := discriminant_bound_of_basis u
  refine ⟨C, hC, fun k H hH => ?_⟩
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
  refine (hc k _ _ hAd).trans_eq ?_
  rw [hrho, Real.exp_sum, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [t, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, abs_of_pos (Real.exp_pos _),
    Real.exp_zero, abs_one, max_self, Finset.prod_const_one,
    max_eq_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hH _))),
    max_eq_right (Real.one_le_exp_iff.mpr (hH _)), mul_one]

end Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- An upper bound by a nonnegative constant times a natural power of one plus
Cartan length, restricted to a set. -/
def HasCartanPolynomialBoundOn (R : RealReductiveGroup 𝔸 G) (f : G → ℝ) (s : Set G) : Prop :=
  ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ g ∈ s, f g ≤ C * (1 + R.cartanLength g) ^ n

/-- The exponential decay of the spherical function absorbs the growth of the
square root of the absolute Weyl discriminant on the norm-one group. -/
theorem IwasawaCoordinates.sphericalXi_discriminant {R : RealReductiveGroup 𝔸 G}
    (d : R.IwasawaCoordinates) :
    R.HasCartanPolynomialBoundOn
      (fun g => Real.sqrt |R.weylDiscriminant g| * sphericalXi d g) R.zeroGroup := by
  obtain ⟨n, b, α, hpos, hroot, hrho⟩ := d.positiveRootBasis
  obtain ⟨C, hC, hc⟩ := d.chamber_discriminant b α hroot hrho
  obtain ⟨D, m, hD, hd⟩ := d.sphericalXiChamberPolynomialBound b α hpos hroot
  refine ⟨Real.sqrt C * D, m, by positivity, fun g hg => ?_⟩
  obtain ⟨H, _, hH, k, l, he⟩ := d.positiveCartanChamber b α hpos hroot ⟨g,hg⟩
  change g = _ at he
  let X : R.pSpace := ⟨H, d.isMaximalAbelian.prop.1 H.property⟩
  have heq : R.weylDiscriminant g =
      R.weylDiscriminant (((l * k : R.maximalCompact) : G) * R.exp (H : R.lieAlgebra)) := by
    rw [← R.weylDiscriminant_mul_mul_inv (l : G) g, he, Subgroup.coe_mul]
    congr 1
    group
  have hle : Real.sqrt |R.weylDiscriminant g| ≤ Real.sqrt C * Real.exp (d.rho H) := by
    rw [heq]
    refine (Real.sqrt_le_sqrt (hc (l * k) H hH)).trans_eq ?_
    rw [Real.sqrt_mul hC, two_mul, Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]
  have hxi := sphericalXi_pos d g
  apply le_trans (mul_le_mul_of_nonneg_right hle hxi.le)
  rw [he, sphericalXi_mul_compact, sphericalXi_compact_mul, R.cartanLength_mul_exp_mul k l X]
  refine (mul_le_mul_of_nonneg_left (hd H hH) (by positivity)).trans_eq ?_
  have ht : Real.exp (d.rho H) * Real.exp (-d.rho H) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  change _ = _ * (1 + R.cartanLength (R.exp (H : R.lieAlgebra))) ^ m
  calc
    _ = Real.exp (d.rho H) * Real.exp (-d.rho H) * (Real.sqrt C * D *
        (1 + R.cartanLength (R.exp (H : R.lieAlgebra))) ^ m) := by ring
    _ = _ := by rw [ht, one_mul]

end Langlands.RealReductive.RealReductiveGroup

