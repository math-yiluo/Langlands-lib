import Langlands.Representation.RealReductive.CayleyChainVector
import Langlands.Representation.RealReductive.RealCartanInverseCayleyIteration
import Langlands.Representation.RealReductive.RealCartanRankOneFixed
import Langlands.Representation.RealReductive.CartanRootFrameProof
import Langlands.Representation.RealReductive.CartanAdaptedPositiveSystem

/-! # The compact centralizer for a product of real rank-one singular systems -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Classical Langlands.RealReductive TensorProduct
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {h : LieSubalgebra ℝ R.lieAlgebra} {n : ℕ}
set_option maxHeartbeats 1000000

/-- The centralizer of `x` in the compact Lie algebra is abelian. Using the
ambient algebra for `x` allows the same test in nested Levi subgroups. -/
def HasAbelianCompactCentralizer (R : RealReductiveGroup A G) (x : A) : Prop :=
  ∀ Y : R.lieAlgebra, Y ∈ R.realKAlgebra → Commute x (Y : A) →
  ∀ Z : R.lieAlgebra, Z ∈ R.realKAlgebra → Commute x (Z : A) → ⁅Y, Z⁆ = 0

open RealCartanRootTriple
open private tmul_one_positive_mem_rootSpace tmul_one_negative_mem_rootSpace
  tmul_one_ne_zero exists_smul_of_mem_rootSpace
  from Langlands.Representation.RealReductive.RealCartanRankOneFixed

private theorem compact_part_mem_of_real_pair (hh : R.IsThetaStableCartan h)
    {α β : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α) (hα : R.IsRealCartanRoot h α)
    (hβ : R.IsCartanRoot h β) (he : β = α ∨ β = -α)
    {U : Submodule ℝ R.lieAlgebra} (hu : P.compactDirection ∈ U)
    {v : R.complexLieAlgebra} (hv : v ∈ R.cartanRootSpace h β) :
    let Z := R.complexLieAlgebraCoefficient Complex.reLm v
    Z - R.daggerLie Z ∈ U := by
  have aux {Y : R.lieAlgebra} (hy : Y ≠ 0)
      (hm : (1 : ℂ) ⊗ₜ[ℝ] Y ∈ R.cartanRootSpace h β) (hY : Y - R.daggerLie Y ∈ U) :
      let Z := R.complexLieAlgebraCoefficient Complex.reLm v
      Z - R.daggerLie Z ∈ U := by
    obtain ⟨z, hz⟩ := exists_smul_of_mem_rootSpace hh hβ hv hm (tmul_one_ne_zero hy)
    rw [← hz, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    change z.re • Y - R.daggerLie (z.re • Y) ∈ U
    rw [map_smul, ← smul_sub]
    exact U.smul_mem _ hY
  rcases he with rfl | rfl
  · exact aux P.isSl2Triple.e_ne_zero (tmul_one_positive_mem_rootSpace P hα) hu
  · apply aux P.isSl2Triple.f_ne_zero (tmul_one_negative_mem_rootSpace P hα)
    rw [R.daggerLie_daggerLie', ← neg_sub]
    exact U.neg_mem hu

private theorem mem_of_compact_centralizer (hh : R.IsThetaStableCartan h)
    (α : Fin n → h →ₗ[ℝ] ℂ) (P : ∀ i, R.RealCartanRootTriple h (α i))
    (hreal : ∀ i, R.IsRealCartanRoot h (α i)) (X : h)
    (hs : ∀ β, R.IsCartanRoot h β → β X = 0 → ∃ i, β = α i ∨ β = -α i)
    (U : Submodule ℝ R.lieAlgebra) (ht : ∀ Z : h, (Z : R.lieAlgebra) ∈ R.realKAlgebra →
      (Z : R.lieAlgebra) ∈ U) (hu : ∀ i, (P i).compactDirection ∈ U)
    (Y : R.lieAlgebra) (hY : Y ∈ R.realKAlgebra) (hc : Commute ((X : R.lieAlgebra) : A) (Y : A)) :
    Y ∈ U := by
  obtain ⟨B⟩ := cartanRootFrame R h hh
  let x : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)
  let y : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] Y
  have hxy : ⁅x, y⁆ = 0 := by
    have e : ⁅(X : R.lieAlgebra), Y⁆ = 0 := Subtype.ext (sub_eq_zero.mpr hc.eq)
    rw [show x = _ from rfl, show y = _ from rfl, LieAlgebra.ExtendScalars.bracket_tmul, e,
      TensorProduct.tmul_zero]
  have he (i) : ⁅x, B.b i⁆ = B.root i X • B.b i := (R.mem_cartanRootSpace h).mp (B.mem i) X
  have hz := congrArg (LieAlgebra.ad ℂ R.complexLieAlgebra x) (B.b.sum_repr y)
  simp only [map_sum, map_smul, LieAlgebra.ad_apply, he, hxy, smul_smul] at hz
  have hcoeff := Fintype.linearIndependent_iff.mp B.b.linearIndependent _ hz
  let f := R.complexLieAlgebraCoefficient Complex.reLm
  have hterm (i) : f (B.b.repr y i • B.b i) - R.daggerLie (f (B.b.repr y i • B.b i)) ∈ U := by
    by_cases hc' : B.b.repr y i = 0
    · simp [hc']
    have hm := (R.cartanRootSpace h (B.root i)).smul_mem (B.b.repr y i) (B.mem i)
    by_cases hi : B.root i = 0
    · rw [hi] at hm
      obtain ⟨V,W,hVW⟩ := R.exists_cartan_parts_of_mem_zeroRootSpace hh.1 hm
      have hf : f (B.b.repr y i • B.b i) = (V : R.lieAlgebra) := by rw [hVW]; simp [f]
      rw [hf]
      refine ht ⟨_, h.sub_mem V.property (daggerLie_mem_of_isThetaStableCartan hh _ V.property)⟩ ?_
      apply R.mem_realKAlgebra.mpr
      apply congrArg Subtype.val (show R.daggerLie ((V : R.lieAlgebra) - R.daggerLie V) =
        -((V : R.lieAlgebra) - R.daggerLie V) by rw [map_sub, R.daggerLie_daggerLie', neg_sub])
    · have hb : R.IsCartanRoot h (B.root i) :=
        ⟨hi, fun e => B.b.ne_zero i (by simpa [e] using B.mem i)⟩
      obtain ⟨j,hj⟩ := hs _ hb ((mul_eq_zero.mp (hcoeff i)).resolve_left hc')
      exact compact_part_mem_of_real_pair hh (P j) (hreal j) hb hj (hu j) hm
  have hsum := U.sum_mem (t := Finset.univ) (fun i _ => hterm i)
  rw [Finset.sum_sub_distrib, ← map_sum R.daggerLie, ← map_sum f, B.b.sum_repr] at hsum
  have hd : R.daggerLie Y = -Y := Subtype.ext (R.mem_realKAlgebra.mp hY)
  have hf : f y = Y := by simp [f, y]
  rw [hf, hd, sub_neg_eq_add, ← two_smul ℝ] at hsum
  exact (U.smul_mem_iff (by norm_num : (2 : ℝ) ≠ 0)).mp hsum

/-- If a strongly orthogonal real family covers all roots vanishing at `X`
up to sign, the compact centralizer of `X` is abelian. -/
theorem hasAbelianCompactCentralizer_of_real_roots (hh : R.IsThetaStableCartan h)
    (α : Fin n → h →ₗ[ℝ] ℂ) (hreal : ∀ i, R.IsRealCartanRoot h (α i))
    (horth : Pairwise fun i j => R.AreStronglyOrthogonalCartanRoots h (α i) (α j))
    (X : h) (hs : ∀ β, R.IsCartanRoot h β → β X = 0 → ∃ i, β = α i ∨ β = -α i) :
    R.HasAbelianCompactCentralizer ((X : R.lieAlgebra) : A) := by
  let P := fun i => Classical.choice (R.nonempty_realCartanRootTriple hh (hreal i))
  obtain ⟨C, hC, hm, -⟩ := exists_iteratedInverseCayleyCartan n hh α P hreal horth
  have ht (Z : h) (hZ : (Z : R.lieAlgebra) ∈ R.realKAlgebra) : (Z : R.lieAlgebra) ∈ C :=
    (hm _).mpr ⟨Z, fun i => cartanRoot_re_eq_zero_of_mem_realKAlgebra hh (hreal i).1 Z hZ,
      0, by simp⟩
  have hu (i) : (P i).compactDirection ∈ C := by
    refine (hm _).mpr ⟨0, by simp, fun j => if j = i then 1 else 0, ?_⟩
    simp [ite_smul]
  have hmem := mem_of_compact_centralizer hh α P hreal X hs C.toSubmodule ht hu
  intro Y hy hxy Z hz hxz
  exact Subtype.ext (sub_eq_zero.mpr
    (R.commute_of_mem_thetaStableCartan hC (hmem Y hy hxy) (hmem Z hz hxz)).eq)

variable {t : LieSubalgebra ℝ R.lieAlgebra} {lam : t →ₗ[ℝ] ℂ}

/-- A singular compact root would give compact centralizing vectors
which do not commute with the entire compact Cartan. -/
theorem HasAbelianCompactCentralizer.regular (ht : R.IsCompactCartan t) {X : t}
    (hc : R.HasAbelianCompactCentralizer ((X : R.lieAlgebra) : A))
    (α : t →ₗ[ℝ] ℂ) (ha : R.IsCompactRoot t α) : α X ≠ 0 := by
  intro hz
  obtain ⟨v,hv,hne⟩ := (R.rootSpace t α).ne_bot_iff.mp ha.1.2
  obtain ⟨Y,Z,hv'⟩ := R.exists_eq_one_tmul_add_I_tmul v
  have hk := R.mem_kAlgebra_iff_complexLieCartan.mp (ha.2 hv)
  rw [hv', map_add, R.complexLieCartan_tmul, R.complexLieCartan_tmul] at hk
  have hy : Y ∈ R.realKAlgebra := R.mem_realKAlgebra_iff_lieCartan.mpr (by
    simpa using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) hk)
  have hZ : Z ∈ R.realKAlgebra := R.mem_realKAlgebra_iff_lieCartan.mpr (by
    simpa using congrArg (R.complexLieAlgebraCoefficient Complex.imLm) hk)
  have hb := (R.mem_rootSpace t).mp hv X
  rw [hz, zero_smul, hv', LieRing.lie_add, LieAlgebra.ExtendScalars.bracket_tmul,
    LieAlgebra.ExtendScalars.bracket_tmul, one_mul, one_mul] at hb
  have hbY : ⁅(X : R.lieAlgebra), Y⁆ = 0 := by
    simpa using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) hb
  have hbZ : ⁅(X : R.lieAlgebra), Z⁆ = 0 := by
    simpa using congrArg (R.complexLieAlgebraCoefficient Complex.imLm) hb
  apply ha.1.1
  ext1 D
  have hD := hc D (ht.2 D.property) (R.commute_of_mem_cartan ht.1 X.property D.property)
  have hdY := hD Y hy (sub_eq_zero.mp (congrArg Subtype.val hbY))
  have hdZ := hD Z hZ (sub_eq_zero.mp (congrArg Subtype.val hbZ))
  have he : α D • v = 0 := by
    rw [← (R.mem_rootSpace t).mp hv D, hv', LieRing.lie_add, LieAlgebra.ExtendScalars.bracket_tmul,
      LieAlgebra.ExtendScalars.bracket_tmul, hdY, hdZ, TensorProduct.tmul_zero,
      TensorProduct.tmul_zero, add_zero]
  exact (smul_eq_zero.mp he).resolve_right hne

/-- Compact regularity is intrinsic to the ambient dual vector, independently
of the choice of compact Cartan containing it. -/
theorem isRegularOnCompactRoots_iff_abelianCompactCentralizer (ht : R.IsCompactCartan t) :
    R.IsRegularOnCompactRoots lam ↔
      R.HasAbelianCompactCentralizer ((R.corootVector t lam : R.lieAlgebra) : A) := by
  let X := R.corootVector t lam
  constructor
  · intro hr
    obtain ⟨D,hD,-⟩ := R.exists_isDominant_positiveRootsOf ht lam
    have hp : R.IsPositiveSystem t (R.positiveRootsOf t D) := ⟨D,hD,rfl⟩
    have hx : ∀ α, R.IsCompactRoot t α → α X ≠ 0 := by
      intro α hα he
      apply hr α hα
      rw [R.rootPairing_eq_im_apply_corootVector t ht.1, show α (R.corootVector t lam) = 0 from he,
        Complex.zero_im]
    have hm (Y : R.lieAlgebra) (hy : Y ∈ R.realKAlgebra) (hc : Commute ((X : R.lieAlgebra) : A) (Y : A)) :
        Y ∈ t := R.mem_cartan_of_commute_of_compactRegular ht hp hx hy
      (Subtype.ext (sub_eq_zero.mpr hc.eq))
    intro Y hy hxy Z hz hxz
    exact Subtype.ext (sub_eq_zero.mpr (R.commute_of_mem_cartan ht.1 (hm Y hy hxy) (hm Z hz hxz)).eq)
  · intro hc α hα hz
    rw [R.rootPairing_eq_im_apply_corootVector t ht.1] at hz
    exact hc.regular ht α hα (Complex.ext ((compactCartanRootNegation R t ht α hα.1).1 X) hz)

end Langlands.RealReductive.RealReductiveGroup
