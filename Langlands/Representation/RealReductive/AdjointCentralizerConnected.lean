import Langlands.Representation.RealReductive.AdjointCentralizerGroup
import Langlands.LinearAlgebra.WeightedBasisBigCell
import Langlands.LinearAlgebra.WeightedBasisLie
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Compactness.Lindelof

/-!
# Centralizers of a hyperbolic element: the big-cell argument

Let `L` be a finite-dimensional complex Lie algebra with a basis `b` of eigenvectors of an
endomorphism `A`, with real eigenvalues `w` (`A (b i) = w i • b i`), such that the bracket is
graded by `w` (`IsGradedBracket b w`). Let `Z ⊆ L` be killed by `A` and `C` a set of
endomorphisms commuting with `A`. Let `u = exp (ad Y₁) ⋯ exp (ad Yₙ)` where every `ad Yᵢ` kills
`Z` and commutes with `C`, and suppose that `u` commutes with `A`. Then `u` lies in the identity
component of `centralizerGroup L Z (insert A C)` (`mem_connectedComponentOfOne`), and hence in
every subgroup containing the exponentials of the Lie algebra of that group
(`mem_of_forall_expUnit_mem`).

The proof: the curve `φ z = exp (z ad Y₁) ⋯ exp (z ad Yₙ)`, `z ∈ ℂ`, is holomorphic, so the
determinant `bigCellDet b w (φ z)` is a holomorphic function of `z` that is `1` at `z = 0`; its
zeros are isolated, hence countable, and their complement `Ω` in `ℂ` is connected and contains `0`
and `1`. For `z ∈ Ω`, `φ z` is in the big cell, and the block-diagonal part `bigCellLevi b w (φ z)`
of its upper factor lies in `centralizerGroup L Z (insert A C)` (`bigCellLevi_mem`, by the weight
arguments of `WeightedBasisLie`). The map `z ↦ bigCellLevi b w (φ z)` is continuous on `Ω`, and
takes the values `1` at `0` and `u` at `1`.
-/

noncomputable section

set_option autoImplicit false

open Module Langlands.LinearLieGroup Langlands.RealReductive.AdjointEnd
  Langlands.LinearAlgebra.WeightedBasis

namespace Langlands.RealReductive.AdjointCentralizer

open scoped Classical

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [Module ℝ L]
  [IsScalarTower ℝ ℂ L] [SMulCommClass ℂ ℝ L]

attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal

/-! ## Weights given by an eigenbasis -/

section Weights

variable {ι : Type*} [Fintype ι] {b : Basis ι ℂ L} {w : ι → ℝ} {A : Module.End ℂ L}

omit [FiniteDimensional ℂ L] [Module ℝ L] [IsScalarTower ℝ ℂ L] [SMulCommClass ℂ ℝ L] in
theorem repr_apply_eigen (hA : ∀ i, A (b i) = (w i : ℂ) • b i) (x : L) (i : ι) :
    b.repr (A x) i = (w i : ℂ) * b.repr x i := by
  conv_lhs => rw [← b.sum_repr x]
  rw [map_sum, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, hA, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i), mul_comm]

omit [FiniteDimensional ℂ L] [Module ℝ L] [IsScalarTower ℝ ℂ L] [SMulCommClass ℂ ℝ L] in
theorem mem_wt_of_apply_eq (hA : ∀ i, A (b i) = (w i : ℂ) • b i) {x : L} {c : ℝ}
    (h : A x = (c : ℂ) • x) : x ∈ Wt b w c := by
  intro i hi
  have := repr_apply_eigen hA x i
  rw [h, map_smul, Finsupp.smul_apply, smul_eq_mul] at this
  have hne : (w i : ℂ) - c ≠ 0 := sub_ne_zero.mpr (fun he => hi (Complex.ofReal_injective he))
  have : ((w i : ℂ) - c) * b.repr x i = 0 := by rw [sub_mul, ← this, sub_self]
  exact (mul_eq_zero.mp this).resolve_left hne

omit [FiniteDimensional ℂ L] [Module ℝ L] [IsScalarTower ℝ ℂ L] [SMulCommClass ℂ ℝ L] in
theorem apply_of_mem_wt (hA : ∀ i, A (b i) = (w i : ℂ) • b i) {x : L} {c : ℝ}
    (hx : x ∈ Wt b w c) : A x = (c : ℂ) • x := by
  apply b.repr.injective
  ext i
  rw [repr_apply_eigen hA, map_smul, Finsupp.smul_apply, smul_eq_mul]
  by_cases hi : w i = c
  · rw [hi]
  · rw [hx i hi, mul_zero, mul_zero]

omit [FiniteDimensional ℂ L] [Module ℝ L] [IsScalarTower ℝ ℂ L] [SMulCommClass ℂ ℝ L] in
theorem isWeightZero_of_commute (hA : ∀ i, A (b i) = (w i : ℂ) • b i) {T : Module.End ℂ L}
    (h : T * A = A * T) : IsWeightZero b w T := fun j => by
  refine mem_wt_of_apply_eq hA ?_
  rw [← Module.End.mul_apply, ← h, Module.End.mul_apply, hA, map_smul]

omit [FiniteDimensional ℂ L] [Module ℝ L] [IsScalarTower ℝ ℂ L] [SMulCommClass ℂ ℝ L] in
theorem commute_of_isWeightZero (hA : ∀ i, A (b i) = (w i : ℂ) • b i) {T : Module.End ℂ L}
    (h : IsWeightZero b w T) : T * A = A * T := by
  apply b.ext
  intro j
  rw [Module.End.mul_apply, Module.End.mul_apply, hA, map_smul, apply_of_mem_wt hA (h j)]

omit [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [Module ℝ L] [IsScalarTower ℝ ℂ L]
  [SMulCommClass ℂ ℝ L] in
theorem isWeightZero_gr {V : Type*} [AddCommGroup V] [Module ℂ V] {b : Basis ι ℂ V}
    (T : Module.End ℂ V) : IsWeightZero b w (gr b w T) := fun j => by
  rw [gr_basis]
  exact proj_mem_supp b _ _

end Weights

/-! ## The block-diagonal part of the upper factor -/

section BigCell

variable {ι : Type*} [Fintype ι] {b : Basis ι ℂ L} {w : ι → ℝ} {A : Module.End ℂ L}

omit [FiniteDimensional ℂ L] [Module ℝ L] [IsScalarTower ℝ ℂ L] [SMulCommClass ℂ ℝ L] in
/-- **The block-diagonal part of the upper factor of an element of the big cell lies in the
centralizer of `A`.** -/
theorem bigCellLevi_mem (hg : IsGradedBracket b w) (hA : ∀ i, A (b i) = (w i : ℂ) • b i)
    {Z : Set L} (hZ : ∀ z ∈ Z, A z = 0) {C : Set (Module.End ℂ L)} (hC : ∀ c ∈ C, c * A = A * c)
    {g : (Module.End ℂ L)ˣ} (hgM : g ∈ centralizerGroup L Z C)
    (hK : ∀ k, IsUnit (compression b w (g : Module.End ℂ L) (w k))) :
    ∃ v : (Module.End ℂ L)ˣ, (v : Module.End ℂ L) = bigCellLevi b w (g : Module.End ℂ L) ∧
      v ∈ centralizerGroup L Z (insert A C) := by
  obtain ⟨-, hpU, hpunit⟩ := bigCell_factorization g.isUnit hK
  set p := hpunit.unit
  have hpval : (p : Module.End ℂ L) = Ring.inverse (bigCellUpper b w (g : Module.End ℂ L)) :=
    hpunit.unit_spec
  set ℓ : (Module.End ℂ L)ˣ := g * p⁻¹
  have hℓp : ℓ * p = g := inv_mul_cancel_right g p
  have hUval : (↑p⁻¹ : Module.End ℂ L) = bigCellUpper b w (g : Module.End ℂ L) := by
    have hU := isUnit_bigCellUpper g.isUnit hK
    obtain ⟨U, hU⟩ := hU
    rw [← hU, Ring.inverse_unit] at hpval
    have : p = U⁻¹ := Units.ext hpval
    rw [this, inv_inv, hU]
  have hℓval : (ℓ : Module.End ℂ L) = (g : Module.End ℂ L) * bigCellUpper b w g := by
    rw [Units.val_mul, hUval]
  have hℓ : IsUpper b (-w) (ℓ : Module.End ℂ L) := hℓval ▸ isUpper_neg_mul_bigCellUpper hK
  have hℓgr : gr b w (ℓ : Module.End ℂ L) = 1 := hℓval ▸ gr_mul_bigCellUpper hK
  have hp : IsUpper b w (p : Module.End ℂ L) := hpval ▸ hpU
  have hgr : gr b w (p : Module.End ℂ L) = bigCellLevi b w (g : Module.End ℂ L) := by
    rw [hpval]; rfl
  obtain ⟨h1, h2⟩ := gr_mul_gr_inv (b := b) (w := w) hp
  refine ⟨⟨gr b w (p : Module.End ℂ L), gr b w (↑p⁻¹ : Module.End ℂ L), h1, h2⟩, hgr, ?_⟩
  have hlie := gr_lie_of_factorization hg hℓ hℓgr hp (fun x y => by
    rw [hℓp]; exact hgM.lie x y)
  refine isCentralizing_of_lie hlie (fun z hz => ?_) (fun c hc => ?_)
  · have hz0 : z ∈ Wt b w 0 := mem_wt_of_apply_eq hA (by rw [hZ z hz, Complex.ofReal_zero,
      zero_smul])
    exact gr_apply_of_factorization hℓ hℓgr hz0 (by rw [hℓp]; exact hgM.2.1 z hz)
  · rcases hc with rfl | hc
    · exact commute_of_isWeightZero hA (isWeightZero_gr _)
    · have hcw := isWeightZero_of_commute hA (hC c hc)
      exact gr_commute_of_factorization hℓ hℓgr hp hcw.isUpper hcw.isUpper_neg hcw.gr_eq
        (by rw [hℓp]; exact hgM.2.2 c hc)

end BigCell

/-! ## The holomorphic curve -/

section Curve

/-- The curve `z ↦ exp (z ad Y₁) ⋯ exp (z ad Yₙ)`. -/
def curve (Ys : List L) (z : ℂ) : Module.End ℂ L :=
  (Ys.map fun Y => NormedSpace.exp (z • LieAlgebra.ad ℂ L Y)).prod

omit [Module ℝ L] [IsScalarTower ℝ ℂ L] [SMulCommClass ℂ ℝ L] in
theorem differentiable_curve (Ys : List L) : Differentiable ℂ (curve Ys) := by
  induction Ys with
  | nil => exact differentiable_const (1 : Module.End ℂ L)
  | cons Y Ys ih =>
    have hY : Differentiable ℂ fun z : ℂ => NormedSpace.exp (z • LieAlgebra.ad ℂ L Y) :=
      fun z => (hasDerivAt_exp_smul_const (𝕂 := ℂ) (LieAlgebra.ad ℂ L Y) z).differentiableAt
    have : curve (Y :: Ys) = fun z => NormedSpace.exp (z • LieAlgebra.ad ℂ L Y) * curve Ys z := by
      funext z; simp only [curve, List.map_cons, List.prod_cons]
    rw [this]
    exact hY.mul ih

omit [Module ℝ L] [IsScalarTower ℝ ℂ L] [SMulCommClass ℂ ℝ L] in
theorem curve_zero (Ys : List L) : curve Ys 0 = 1 := by
  simp only [curve, zero_smul, NormedSpace.exp_zero, List.map_const', List.prod_replicate,
    one_pow]

omit [Module ℝ L] [IsScalarTower ℝ ℂ L] [SMulCommClass ℂ ℝ L] in
theorem curve_one (Ys : List L) :
    curve Ys 1 = (Ys.map fun Y => NormedSpace.exp (LieAlgebra.ad ℂ L Y)).prod := by
  simp only [curve, one_smul]

/-- The points of the curve are units in `centralizerGroup L Z C`. -/
theorem exists_curve_mem {Z : Set L} {C : Set (Module.End ℂ L)} {Ys : List L}
    (hYZ : ∀ Y ∈ Ys, ∀ z ∈ Z, ⁅Y, z⁆ = 0)
    (hYC : ∀ Y ∈ Ys, ∀ c ∈ C, LieAlgebra.ad ℂ L Y * c = c * LieAlgebra.ad ℂ L Y) (z : ℂ) :
    ∃ g : (Module.End ℂ L)ˣ, (g : Module.End ℂ L) = curve Ys z ∧ g ∈ centralizerGroup L Z C := by
  induction Ys with
  | nil => exact ⟨1, by simp [curve], Subgroup.one_mem _⟩
  | cons Y Ys ih =>
    obtain ⟨g, hg, hgM⟩ := ih (fun Y' hY' => hYZ Y' (List.mem_cons_of_mem _ hY'))
      (fun Y' hY' => hYC Y' (List.mem_cons_of_mem _ hY'))
    have hYZ' : ∀ x ∈ Z, ⁅z • Y, x⁆ = 0 := fun x hx => by
      rw [smul_lie, hYZ Y List.mem_cons_self x hx, smul_zero]
    have hYC' : ∀ c ∈ C, LieAlgebra.ad ℂ L (z • Y) * c = c * LieAlgebra.ad ℂ L (z • Y) :=
      fun c hc => by rw [map_smul, smul_mul_assoc, hYC Y List.mem_cons_self c hc, mul_smul_comm]
    refine ⟨expUnit (Module.End ℂ L) (LieAlgebra.ad ℂ L (z • Y)) * g, ?_,
      Subgroup.mul_mem _ (expUnit_ad_mem_centralizerGroup hYZ' hYC') hgM⟩
    rw [Units.val_mul, coe_expUnit, hg, map_smul]
    simp only [curve, List.map_cons, List.prod_cons]

end Curve

/-! ## Countably many points outside the big cell -/

section Analytic

variable {ι : Type*} [Fintype ι] {b : Basis ι ℂ L} {w : ι → ℝ}

omit [Module ℝ L] [IsScalarTower ℝ ℂ L] [SMulCommClass ℂ ℝ L] in
/-- The determinant of a holomorphic family of endomorphisms is holomorphic. -/
theorem differentiable_det {F : ℂ → Module.End ℂ L} (hF : Differentiable ℂ F) :
    Differentiable ℂ fun z => LinearMap.det (F z) := by
  let b := Module.finBasis ℂ L
  let ent : Fin (finrank ℂ L) → Fin (finrank ℂ L) → Module.End ℂ L →L[ℂ] ℂ := fun i j =>
    LinearMap.toContinuousLinearMap ((b.coord i).comp (LinearMap.applyₗ (b j)))
  have hent : ∀ i j, Differentiable ℂ fun z => ent i j (F z) := fun i j =>
    (ent i j).differentiable.comp hF
  have heq : (fun z => LinearMap.det (F z)) =
      fun z => ∑ σ : Equiv.Perm (Fin (finrank ℂ L)),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, ent (σ i) i (F z) := by
    funext z
    rw [← LinearMap.det_toMatrix b, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [LinearMap.toMatrix_apply]
    rfl
  rw [heq]
  refine Differentiable.fun_sum fun σ _ => (differentiable_const _).mul ?_
  exact Differentiable.fun_finsetProd fun i _ => hent (σ i) i

omit [Module ℝ L] [IsScalarTower ℝ ℂ L] [SMulCommClass ℂ ℝ L] in
theorem differentiable_bigCellDet {F : ℂ → Module.End ℂ L} (hF : Differentiable ℂ F) :
    Differentiable ℂ fun z => bigCellDet b w (F z) := by
  have hc : ∀ k, Differentiable ℂ fun z => compression b w (F z) (w k) := fun k => by
    simp only [compression]
    exact ((differentiable_const _).mul hF).mul (differentiable_const _) |>.add
      (differentiable_const _)
  simp only [bigCellDet]
  exact Differentiable.fun_finsetProd fun k _ => differentiable_det (hc k)

omit [Module ℝ L] [IsScalarTower ℝ ℂ L] [SMulCommClass ℂ ℝ L] in
/-- If a holomorphic family `F` with `F 0` in the big cell, then only countably many `F z` lie
outside the big cell. -/
theorem countable_not_bigCell {F : ℂ → Module.End ℂ L} (hF : Differentiable ℂ F)
    (h0 : bigCellDet b w (F 0) ≠ 0) : {z | bigCellDet b w (F z) = 0}.Countable := by
  set f := fun z => bigCellDet b w (F z)
  have hf : AnalyticOnNhd ℂ f Set.univ := fun z _ => (differentiable_bigCellDet hF).analyticAt z
  rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h | h
  · exact absurd (h (Set.mem_univ 0)) h0
  · have hd := isDiscrete_of_codiscreteWithin (U := Set.univ) (s := {z | f z = 0}) (by
      rw [Set.compl_ofPred]; exact h)
    rw [Set.inter_univ] at hd
    exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hd

end Analytic

/-! ## The identity component -/

section Main

variable {ι : Type*} [Fintype ι] {b : Basis ι ℂ L} {w : ι → ℝ} {A : Module.End ℂ L}

omit [Module ℝ L] [IsScalarTower ℝ ℂ L] [SMulCommClass ℂ ℝ L] in
theorem continuousAt_ringInverse {X : Type*} [TopologicalSpace X] {G : X → Module.End ℂ L}
    {x : X} (hG : ContinuousAt G x) (hu : IsUnit (G x)) :
    ContinuousAt (fun y => Ring.inverse (G y)) x := by
  obtain ⟨u, hu⟩ := hu
  have := NormedRing.inverse_continuousAt u
  rw [hu] at this
  exact this.comp hG

omit [Module ℝ L] [IsScalarTower ℝ ℂ L] [SMulCommClass ℂ ℝ L] in
theorem continuous_gr : Continuous (gr b w : Module.End ℂ L → Module.End ℂ L) := by
  have : (gr b w : Module.End ℂ L → Module.End ℂ L) =
      fun T => ∑ k, coordEnd b k * T * proj b (fun j => w j = w k) := by
    funext T; rfl
  rw [this]
  exact continuous_finsetSum _ fun k _ => (continuous_const.mul continuous_id).mul continuous_const

omit [Module ℝ L] [IsScalarTower ℝ ℂ L] [SMulCommClass ℂ ℝ L] in
/-- `T ↦ bigCellLevi b w T` is continuous at every unit `T` of the big cell. -/
theorem continuousAt_bigCellLevi {X : Type*} [TopologicalSpace X] {G : X → Module.End ℂ L}
    {x : X} (hG : ContinuousAt G x) (hGu : IsUnit (G x))
    (hK : ∀ k, IsUnit (compression b w (G x) (w k))) :
    ContinuousAt (fun y => bigCellLevi b w (G y)) x := by
  have hcomp : ∀ k, ContinuousAt (fun y => compression b w (G y) (w k)) x := fun k => by
    simp only [compression]
    exact ((continuousAt_const.mul hG).mul continuousAt_const).add continuousAt_const
  have hU : ContinuousAt (fun y => bigCellUpper b w (G y)) x := by
    simp only [bigCellUpper]
    exact tendsto_finsetSum _ fun k _ =>
      (continuousAt_ringInverse (hcomp k) (hK k)).mul continuousAt_const
  have hUu : IsUnit (bigCellUpper b w (G x)) := isUnit_bigCellUpper hGu hK
  exact continuous_gr.continuousAt.comp (continuousAt_ringInverse hU hUu)

/-- **The big-cell argument.** Let `b` be an eigenbasis of `A` with real eigenvalues `w` grading
the bracket, `Z` killed by `A`, `C` commuting with `A`, and `u = exp (ad Y₁) ⋯ exp (ad Yₙ)` with
every `ad Yᵢ` killing `Z` and commuting with `C`. If `u` commutes with `A`, then `u` lies in the
identity component of `centralizerGroup L Z (insert A C)`. -/
theorem mem_connectedComponentOfOne (hg : IsGradedBracket b w)
    (hA : ∀ i, A (b i) = (w i : ℂ) • b i) {Z : Set L} (hZ : ∀ z ∈ Z, A z = 0)
    {C : Set (Module.End ℂ L)} (hC : ∀ c ∈ C, c * A = A * c) {Ys : List L}
    (hYZ : ∀ Y ∈ Ys, ∀ z ∈ Z, ⁅Y, z⁆ = 0)
    (hYC : ∀ Y ∈ Ys, ∀ c ∈ C, LieAlgebra.ad ℂ L Y * c = c * LieAlgebra.ad ℂ L Y)
    {u : (Module.End ℂ L)ˣ}
    (hu : (u : Module.End ℂ L) = (Ys.map fun Y => NormedSpace.exp (LieAlgebra.ad ℂ L Y)).prod)
    (huA : (u : Module.End ℂ L) * A = A * u) :
    ∃ hmem : u ∈ centralizerGroup L Z (insert A C),
      (⟨u, hmem⟩ : centralizerGroup L Z (insert A C)) ∈
        Subgroup.connectedComponentOfOne (centralizerGroup L Z (insert A C)) := by
  set M := centralizerGroup L Z (insert A C)
  have huw : IsWeightZero b w (u : Module.End ℂ L) := isWeightZero_of_commute hA huA
  have hone : IsWeightZero b w ((1 : (Module.End ℂ L)ˣ) : Module.End ℂ L) := fun j => by
    rw [Units.val_one, Module.End.one_apply]; exact basis_mem_supp b rfl
  -- `u` lies in `M`
  obtain ⟨g₁, hg₁, hg₁M⟩ := exists_curve_mem (Z := Z) (C := C) hYZ hYC 1
  have hg₁u : g₁ = u := Units.ext (by rw [hg₁, curve_one, hu])
  have huM : u ∈ M := by
    rw [← hg₁u]
    refine ⟨hg₁M.1, hg₁M.2.1, fun c hc => ?_⟩
    rcases hc with rfl | hc
    · rw [hg₁u]; exact huA
    · exact hg₁M.2.2 c hc
  refine ⟨huM, ?_⟩
  -- the set `Ω` of parameters in the big cell
  set Ω := {z : ℂ | bigCellDet b w (curve Ys z) ≠ 0}
  have h0Ω : (0 : ℂ) ∈ Ω := by
    show bigCellDet b w (curve Ys 0) ≠ 0
    rw [curve_zero, ← forall_isUnit_compression_iff]
    exact hone.bigCell.1
  have h1Ω : (1 : ℂ) ∈ Ω := by
    show bigCellDet b w (curve Ys 1) ≠ 0
    rw [curve_one, ← hu, ← forall_isUnit_compression_iff]
    exact huw.bigCell.1
  have hΩc : IsConnected Ω := by
    have hcount := countable_not_bigCell (b := b) (w := w) (differentiable_curve Ys) h0Ω
    have : Ω = {z | bigCellDet b w (curve Ys z) = 0}ᶜ := by ext z; simp [Ω]
    rw [this]
    exact hcount.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  -- the map `Ω → M`
  have hpt : ∀ z : Ω, ∃ v : (Module.End ℂ L)ˣ,
      (v : Module.End ℂ L) = bigCellLevi b w (curve Ys z) ∧ v ∈ M := fun z => by
    obtain ⟨g, hg', hgM⟩ := exists_curve_mem (Z := Z) (C := C) hYZ hYC z
    have hK : ∀ k, IsUnit (compression b w (g : Module.End ℂ L) (w k)) := by
      rw [forall_isUnit_compression_iff, hg']; exact z.2
    obtain ⟨v, hv, hvM⟩ := bigCellLevi_mem hg hA hZ hC hgM hK
    exact ⟨v, hv.trans (by rw [hg']), hvM⟩
  let Fm : Ω → M := fun z => ⟨(hpt z).choose, (hpt z).choose_spec.2⟩
  have hFm : ∀ z, (((Fm z : M) : (Module.End ℂ L)ˣ) : Module.End ℂ L) =
      bigCellLevi b w (curve Ys z) :=
    fun z => (hpt z).choose_spec.1
  have hFmc : Continuous Fm := by
    rw [isEmbedding_coe_coe.continuous_iff]
    have : (fun x : M => ((x : (Module.End ℂ L)ˣ) : Module.End ℂ L)) ∘ Fm =
        fun z : Ω => bigCellLevi b w (curve Ys z) := funext hFm
    rw [this, continuous_iff_continuousAt]
    intro z
    obtain ⟨g, hg', -⟩ := exists_curve_mem (Z := Z) (C := C) hYZ hYC z
    have hK : ∀ k, IsUnit (compression b w (curve Ys z) (w k)) := by
      rw [forall_isUnit_compression_iff]; exact z.2
    exact continuousAt_bigCellLevi (G := fun z : Ω => curve Ys z)
      ((differentiable_curve Ys).continuous.comp continuous_subtype_val).continuousAt
      (hg' ▸ g.isUnit) hK
  have : ConnectedSpace Ω := isConnected_iff_connectedSpace.mp hΩc
  have hF0 : Fm ⟨0, h0Ω⟩ = 1 := by
    apply Subtype.ext; apply Units.ext
    rw [hFm, curve_zero]
    exact hone.bigCellLevi
  have hF1 : Fm ⟨1, h1Ω⟩ = ⟨u, huM⟩ := by
    apply Subtype.ext; apply Units.ext
    rw [hFm, curve_one, ← hu]
    exact huw.bigCellLevi
  have hrange := (isPreconnected_range hFmc).subset_connectedComponent
    (x := (1 : M)) ⟨⟨0, h0Ω⟩, hF0⟩
  exact hrange ⟨⟨1, h1Ω⟩, hF1⟩

/-- **Consequence**: under the hypotheses of `mem_connectedComponentOfOne`, `u` lies in every
subgroup of the units containing `exp D` for all `D` in the Lie algebra of
`centralizerGroup L Z (insert A C)`. -/
theorem mem_of_forall_expUnit_mem (hg : IsGradedBracket b w)
    (hA : ∀ i, A (b i) = (w i : ℂ) • b i) {Z : Set L} (hZ : ∀ z ∈ Z, A z = 0)
    {C : Set (Module.End ℂ L)} (hC : ∀ c ∈ C, c * A = A * c) {Ys : List L}
    (hYZ : ∀ Y ∈ Ys, ∀ z ∈ Z, ⁅Y, z⁆ = 0)
    (hYC : ∀ Y ∈ Ys, ∀ c ∈ C, LieAlgebra.ad ℂ L Y * c = c * LieAlgebra.ad ℂ L Y)
    {u : (Module.End ℂ L)ˣ}
    (hu : (u : Module.End ℂ L) = (Ys.map fun Y => NormedSpace.exp (LieAlgebra.ad ℂ L Y)).prod)
    (huA : (u : Module.End ℂ L) * A = A * u) (S : Subgroup (Module.End ℂ L)ˣ)
    (hS : ∀ D ∈ lieSubmodule (centralizerGroup L Z (insert A C))
      (isClosed_centralizerGroup Z (insert A C)), expUnit (Module.End ℂ L) D ∈ S) :
    u ∈ S := by
  obtain ⟨huM, hcc⟩ := mem_connectedComponentOfOne hg hA hZ hC hYZ hYC hu huA
  set M := centralizerGroup L Z (insert A C)
  have h := isExpLieAlgebra_of_isClosed M (isClosed_centralizerGroup Z (insert A C))
  rw [← h.closure_range_expG] at hcc
  have key : ∀ x : M, x ∈ Subgroup.closure (Set.range h.expG) → (x : (Module.End ℂ L)ˣ) ∈ S := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨D, rfl⟩ := hy
      exact hS D D.2
    | one => exact S.one_mem
    | mul y z _ _ hy hz => exact S.mul_mem hy hz
    | inv y _ hy => exact S.inv_mem hy
  exact key _ hcc

end Main

end Langlands.RealReductive.AdjointCentralizer
