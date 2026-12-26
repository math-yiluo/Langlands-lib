import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviSplit
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenLeviFactors

/-!
# The split part of archimedean even orthogonal Levi subgroups in block coordinates

For the standard Levi subgroups `∏_k GL_{width k} × SO_{2(m - c.last) + 2}` of real
`SO(m+1,m+1)`, `SO(m+2,m)` and complex `SO_{2m+2}`, identified with the product by
`evenLeviEquiv`, this module writes the split part `𝔞_M` in block coordinates
(`evenBlockSplit`, together with the extra direction `planeSplit` when the residual group is the
split `SO(1,1)` or complex `SO_2`), computes the split coordinate `H_M(g, h)`
(`splitCoord_evenLeviEquiv`, `splitCoord_evenLeviEquiv_plane`), characterizes the zero Levi
subgroup (`evenLeviEquiv_mem_zeroLevi_iff`) and reconstructs a representation with split
character `exp ξ` from its restriction to the zero Levi subgroup (`even_action_eq`,
`even_action_eq_plane`). For a Hilbert block model with nonzero total space, `even_block_action`
and `even_plane_action` give the corresponding scalar actions on the factors. Compare Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, arXiv:2410.13504, §1.3 and §1.7.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura SmoothModel SelfDualBlocks
open EvenOrthogonal.MatrixModel SplitBC
open scoped _root_.Matrix
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

section Pair

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- An element of the Levi subgroup lies in the zero Levi subgroup if and only if its split
coordinate vanishes. -/
theorem mem_zeroLevi_iff_splitCoord_eq_zero (P : ParabolicPair R) (z : P.leviSubgroup) :
    (z : G) ∈ P.zeroLeviSubgroup ↔ P.splitCoord z = 0 := by
  refine ⟨P.splitCoord_of_mem, fun he => ?_⟩
  have hm := P.mul_splitPartExp_inv_mem z
  rwa [he, P.splitPartExp_zero, inv_one, mul_one] at hm

end Pair

section Exp

variable {N : ℕ} {K : Type*} [RCLike K] [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Fin N) (Fin N) K) G} {lab : Fin N → ℤ}

/-- The exponential of a real diagonal split element is the diagonal matrix of the
exponentials of its entries. -/
theorem toUnits_splitPartExp_diagonal (P : FlagPair R lab) (X : P.pair.splitPart) (d : Fin N → ℝ)
    (hX : (X : Matrix (Fin N) (Fin N) K) = Matrix.diagonal fun i => algebraMap ℝ K (d i)) :
    ((R.toUnits (P.pair.splitPartExp X : G)) : Matrix (Fin N) (Fin N) K) =
      Matrix.diagonal fun i => algebraMap ℝ K (Real.exp (d i)) := by
  rw [ParabolicPair.coe_splitPartExp, R.coe_toUnits_exp]
  change NormedSpace.exp (X : Matrix (Fin N) (Fin N) K) = _
  rw [hX, Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
  exact (NormedSpace.map_exp (algebraMap ℝ K) (continuous_algebraMap _ _) _).symm

end Exp

section Factors

universe u v w uM

variable {ι : Type*} (A : ι → Type u) [∀ k, Group (A k)] [∀ k, TopologicalSpace (A k)]
  (H : Type u) [Group H] [TopologicalSpace H] {M : Type uM} [Group M] [TopologicalSpace M]

theorem LeviFactor.optionEquiv_mulSingle_none [DecidableEq ι] (h : H) :
    LeviFactor.optionEquiv A H (Pi.mulSingle none h) = (1, h) := by
  refine Prod.ext (funext fun k' => ?_) ?_
  · exact Pi.mulSingle_eq_of_ne (M := LeviFactor A H) (Option.some_ne_none k')
      (h : LeviFactor A H none)
  · exact Pi.mulSingle_eq_same (M := LeviFactor A H) none (h : LeviFactor A H none)

variable {A H}

/-- In a Hilbert block model of a nonzero representation `π`, if `e (1, h)` acts on `π`
by `c`, then `h` acts on `σ` by `c`. -/
theorem IsHilbertBlockModel.residual_action_eq_smul [Fintype ι] [DecidableEq ι]
    {e : ((∀ k, A k) × H) ≃ₜ* M} {π : HilbertRepresentation.{uM, w} M} [Nontrivial π.Space]
    {τ : ∀ k, HilbertRepresentation.{u, v} (A k)} {σ : HilbertRepresentation.{u, v} H}
    (hm : IsHilbertBlockModel A H e π τ σ) (h : H) (c : ℂ)
    (hπ : ∀ x, π.action (e (1, h)) x = c • x) (z : σ.Space) :
    σ.action h z = c • z := by
  obtain ⟨R⟩ := hm
  have : Nontrivial (leviPullback A H e π).Space := ‹Nontrivial π.Space›
  refine R.factor_action_eq_smul none h c (fun x => ?_) z
  change π.action (e (LeviFactor.optionEquiv A H (Pi.mulSingle none h))) x = c • x
  rw [LeviFactor.optionEquiv_mulSingle_none]
  exact hπ x

end Factors

section EvenSplit

variable {m : ℕ} (c : EvenOrthogonal.Cuts m) {K : Type*} [RCLike K] (split : Bool)
  [IsModuleTopology ℝ (evenMat m K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)

/-- The split element of the standard Levi subgroup of `SO_{2m+2}` for the widened cuts `c` with
entry `x k` on the block `k`, `-x k` on the dual block and `0` on the middle coordinates. -/
def evenBlockSplit : (c.widen.ends → ℝ) →ₗ[ℝ]
    (specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair.splitPart where
  toFun x := labelSplit (specialLie m split K hp) (cutLabel .sp c.widen) (evenPerm_widen m split c)
    (blockLabel c.widen x) (blockLabel_neg c.widen x)
  map_add' x y := Subtype.ext (by
    change labelDiagonal K _ _ = labelDiagonal K _ _ + labelDiagonal K _ _
    simp only [labelDiagonal, blockLabel_add, map_add, Matrix.diagonal_add])
  map_smul' a x := Subtype.ext (by
    change labelDiagonal K _ _ = a • labelDiagonal K _ _
    simp only [labelDiagonal, blockLabel_smul, map_mul]
    rw [Algebra.smul_def, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_mul_diagonal]
    rfl)

theorem coe_evenBlockSplit (x : c.widen.ends → ℝ) :
    ((evenBlockSplit c split hp x : evenMat m K)) =
      Matrix.diagonal fun i => algebraMap ℝ K (blockLabel c.widen x (cutLabel .sp c.widen i)) :=
  rfl

/-- The diagonal of a split element is odd under `evenPerm`. -/
theorem even_split_diag_odd
    (X : (specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair.splitPart)
    (i : Coord m) :
    (X : evenMat m K) (evenPerm m split i) (evenPerm m split i) = -(X : evenMat m K) i i := by
  have h := ((specialLie m split K hp).mem X).mp
    ((specialFlag m split K hp _ (evenPerm_widen m split c)).pair.splitPart_le X.2) i i
  change (X : evenMat m K) (evenPerm m split i) (evenPerm m split i) * 1 +
    1 * (X : evenMat m K) i i = 0 at h
  linear_combination h

/-- The diagonal entries of a split element are real. -/
theorem even_split_diag_re
    (X : (specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair.splitPart)
    (i : Coord m) :
    algebraMap ℝ K (RCLike.re ((X : evenMat m K) i i)) = (X : evenMat m K) i i := by
  have h := (specialFlag m split K hp _ (evenPerm_widen m split c)).pair.dagger_eq X X.2
  rw [(specialLie m split K hp).dagger] at h
  exact RCLike.conj_eq_iff_re.mp (congrArg (fun A : evenMat m K => A i i) h)

variable (hreal : split = false → ∀ a : K, star a = a)

include hreal in
/-- The split elements are diagonal. -/
theorem even_split_isDiag
    (X : (specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair.splitPart) :
    (X : evenMat m K).IsDiag := by
  cases split
  · exact (special_scalar m false K hp hreal _ _ (fun h => absurd h (by decide)) X X.2).1
  · exact FlagPair.split_diagonal_of_rev _ (specialLie m true K hp) rfl X X.2

include hreal in
/-- A split element is scalar on each label block of nonzero label. -/
theorem even_split_entry_eq
    (X : (specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair.splitPart)
    {i j : Coord m} (hij : cutLabel .sp c.widen i = cutLabel .sp c.widen j)
    (h0 : cutLabel .sp c.widen i ≠ 0) : (X : evenMat m K) i i = (X : evenMat m K) j j := by
  have hs : (specialLie m split K hp).Signs := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  refine (specialLie m split K hp).split_entry_eq _ hs (evenPerm_widen m split c) X.2
    (even_split_isDiag c split hp hreal X) hij (fun e => h0 ?_)
  have := evenPerm_widen m split c j
  change cutLabel .sp c.widen (evenPerm m split j) = _ at this
  change evenPerm m split j = i at e
  rw [e] at this
  omega

include hreal in
/-- On the block `k`, a split element has the real constant entry of the first position. -/
theorem even_split_block
    (X : (specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair.splitPart)
    (k : c.widen.ends) (i : Fin (c.widen.width k)) :
    (X : evenMat m K) (blockPos .sp c.widen k i) (blockPos .sp c.widen k i) =
      algebraMap ℝ K (RCLike.re ((X : evenMat m K)
        (blockPos .sp c.widen k ⟨0, width_pos c.widen k⟩)
        (blockPos .sp c.widen k ⟨0, width_pos c.widen k⟩))) := by
  rw [even_split_diag_re]
  refine even_split_entry_eq c split hp hreal X
    (by rw [LeviBlocks.cutLabel_blockPos, LeviBlocks.cutLabel_blockPos]) ?_
  rw [LeviBlocks.cutLabel_blockPos]
  exact (LeviBlocks.key_neg c.widen k.2).ne

include hreal in
/-- On the cells of the blocks and dual blocks, a split element agrees with the block split
element of its entries at the first positions of the blocks. -/
theorem even_split_cell
    (X : (specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair.splitPart)
    (u : LeviBlocks.Coord .sp c.widen) (hu : LeviBlocks.coordLabel c.widen u ≠ 0) :
    (X : evenMat m K) (LeviBlocks.cellPos c.widen u) (LeviBlocks.cellPos c.widen u) =
      algebraMap ℝ K (blockLabel c.widen (fun k => RCLike.re ((X : evenMat m K)
        (blockPos .sp c.widen k ⟨0, width_pos c.widen k⟩)
        (blockPos .sp c.widen k ⟨0, width_pos c.widen k⟩))) (LeviBlocks.coordLabel c.widen u)) := by
  rcases u with ⟨k, i⟩ | y | ⟨k, i⟩
  · exact (even_split_block c split hp hreal X k i).trans (by rw [LeviBlocks.coordLabel,
      blockLabel_key])
  · exact absurd rfl hu
  · have he := evenPerm_cellPos c split (.inl ⟨k, i⟩)
    change evenPerm m split (blockPos .sp c.widen k i) = LeviBlocks.cellPos c.widen (.inr (.inr ⟨k, i⟩))
      at he
    rw [← he, even_split_diag_odd, even_split_block c split hp hreal X k i, LeviBlocks.coordLabel,
      blockLabel_neg, blockLabel_key, map_neg]

/-- The real entries of a split element at the first positions of the blocks. -/
def evenBlockCoord
    (X : (specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair.splitPart) :
    c.widen.ends → ℝ :=
  fun k => RCLike.re ((X : evenMat m K) (blockPos .sp c.widen k ⟨0, width_pos c.widen k⟩)
    (blockPos .sp c.widen k ⟨0, width_pos c.widen k⟩))

include hreal in
/-- Without a residual plane of the split form, every split element of the standard Levi
subgroup is `evenBlockSplit x`, where `x k` is the common real diagonal entry on the block
`k`. -/
theorem split_eq_evenBlockSplit (hn : split = true → ¬IsResidualPlane (cutLabel .sp c.widen))
    (X : (specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair.splitPart) :
    X = evenBlockSplit c split hp (evenBlockCoord c split hp X) := by
  have hs := special_scalar m split K hp hreal (cutLabel .sp c.widen) (evenPerm_widen m split c) hn
  apply Subtype.ext
  rw [coe_evenBlockSplit]
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    by_cases hz : cutLabel .sp c.widen i = 0
    · rw [hz, blockLabel_zero, map_zero]
      have h1 := even_split_diag_odd c split hp X i
      have h2 := (hs X X.2).2 (evenPerm m split i) i (by rw [evenPerm_widen, hz, neg_zero])
      rw [h2] at h1
      have h3 : (2 : K) * (X : evenMat m K) i i = 0 := by linear_combination h1
      exact (mul_eq_zero.mp h3).resolve_left two_ne_zero
    · obtain ⟨u, rfl⟩ := LeviBlocks.cellPos_surjective c.widen i
      rw [LeviBlocks.cutLabel_cellPos] at hz ⊢
      exact even_split_cell c split hp hreal X u hz
  · rw [even_split_isDiag c split hp hreal X hij, Matrix.diagonal_apply_ne _ hij]

end EvenSplit

section EvenPlane

variable {m : ℕ} (c : EvenOrthogonal.Cuts m) {K : Type*} [RCLike K]
  [IsModuleTopology ℝ (evenMat m K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)

/-- The extra split direction `diag(…, 1, -1, …)` on a residual plane of split `SO_{2m+2}`. -/
def planeSplit (D : ResidualPlane (cutLabel .sp c.widen)) :
    (specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair.splitPart :=
  ⟨D.direction K, D.direction_mem (specialLie m true K hp) rfl rfl rfl _⟩

theorem coe_planeSplit (D : ResidualPlane (cutLabel .sp c.widen)) :
    ((planeSplit c hp D :
      (specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair.splitPart) :
        evenMat m K) = D.direction K := rfl

/-- With a residual plane `D` of the split form, every split element of the standard Levi
subgroup is `evenBlockSplit x + t • planeSplit D`, where `x k` is the common real diagonal entry
on the block `k` and `t` the real entry at the axis `D.a`. -/
theorem split_eq_evenBlockSplit_add (D : ResidualPlane (cutLabel .sp c.widen))
    (X : (specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair.splitPart) :
    X = evenBlockSplit c true hp (evenBlockCoord c true hp X) +
      RCLike.re ((X : evenMat m K) D.a D.a) • planeSplit c hp D := by
  have hreal : true = false → ∀ a : K, star a = a := fun h => absurd h (by decide)
  apply Subtype.ext
  rw [Submodule.coe_add, Submodule.coe_smul, coe_evenBlockSplit, coe_planeSplit]
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, ResidualPlane.direction,
      Matrix.diagonal_apply_eq, Algebra.smul_def]
    by_cases hz : cutLabel .sp c.widen i = 0
    · rw [hz, blockLabel_zero, map_zero, zero_add]
      obtain rfl | rfl := D.only i hz
      · rw [ResidualPlane.weight, ite_eq_left rfl, ite_eq_right D.ne, sub_zero, map_one, mul_one,
          even_split_diag_re]
      · rw [ResidualPlane.weight, ite_eq_right D.ne.symm, ite_eq_left rfl, zero_sub, map_neg, map_one]
        have h1 := even_split_diag_odd c true hp X D.a
        change (X : evenMat m K) D.a.rev D.a.rev = _ at h1
        rw [mul_neg_one, even_split_diag_re, h1]
    · have hwa : i ≠ D.a := fun e => hz (e ▸ D.zero)
      have hwr : i ≠ D.a.rev := fun e => hz (e ▸ D.zero_rev)
      rw [ResidualPlane.weight, ite_eq_right hwa, ite_eq_right hwr, sub_zero, map_zero, mul_zero, add_zero]
      obtain ⟨u, rfl⟩ := LeviBlocks.cellPos_surjective c.widen i
      rw [LeviBlocks.cutLabel_cellPos] at hz ⊢
      exact even_split_cell c true hp hreal X u hz
  · rw [even_split_isDiag c true hp (fun h => absurd h (by decide)) X hij, Matrix.add_apply,
      Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij, ResidualPlane.direction,
      Matrix.diagonal_apply_ne _ hij, smul_zero, add_zero]

end EvenPlane


section EvenZero

variable {m : ℕ} (c : EvenOrthogonal.Cuts m) {K : Type*} [RCLike K] (split : Bool)
  [IsModuleTopology ℝ (evenMat m K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)
  (hreal : split = false → ∀ a : K, star a = a)

/-- The family of positive scalar blocks `exp (x k)` with trivial residual component is the
exponential of the split element `evenBlockSplit x`. -/
theorem evenLeviEquiv_posScalar (x : c.widen.ends → ℝ) :
    evenLeviEquiv c split hp hreal (fun k => posScalar (c.widen.width k) K (x k), 1) =
      (specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair.splitPartExp (evenBlockSplit c split hp x) := by
  have h := toUnits_splitPartExp_labelSplit (specialLie m split K hp) (cutLabel .sp c.widen)
    (evenPerm_widen m split c) (blockLabel c.widen x) (blockLabel_neg c.widen x)
  refine Subtype.ext (Subtype.ext (Units.ext ((?_ : _ = Matrix.diagonal _).trans h.symm)))
  change (LeviBlocks.leviHom .sp c.widen K (fun k => posScalar (c.widen.width k) K (x k),
    resEquiv c K 1) : Matrix (Coord m) (Coord m) K) = _
  rw [map_one]
  ext i j
  obtain ⟨u, rfl⟩ := LeviBlocks.cellPos_surjective c.widen i
  obtain ⟨v, rfl⟩ := LeviBlocks.cellPos_surjective c.widen j
  rw [LeviBlocks.leviHom_apply, Matrix.diagonal_apply, LeviBlocks.cutLabel_cellPos]
  simp only [(LeviBlocks.cellPos_injective c.widen).eq_iff]
  rcases u with ⟨k, i⟩ | y | ⟨k, i⟩ <;> rcases v with ⟨k', j⟩ | y' | ⟨k', j⟩
  · rw [LeviBlocks.coordMatrix_inl]
    by_cases hk : k = k'
    · subst hk
      rw [LeviBlocks.cellMatrix_apply_eq]
      rw [coe_posScalar, Matrix.diagonal_apply]
      simp only [LeviBlocks.coordLabel, blockLabel_key, Sum.inl.injEq, Sigma.mk.inj_iff,
        heq_eq_eq, true_and]
    · rw [LeviBlocks.cellMatrix_apply_ne c.widen _ hk, ite_eq_right]
      intro he
      exact hk (congrArg Sigma.fst (Sum.inl_injective he))
  · rw [ite_eq_right (by simp)]
    rfl
  · rw [ite_eq_right (by simp)]
    rfl
  · rw [ite_eq_right (by simp)]
    rfl
  · rw [LeviBlocks.coordMatrix_mid, Units.val_one, Matrix.one_apply]
    simp only [LeviBlocks.coordLabel, blockLabel_zero, Real.exp_zero, map_one, Sum.inr.injEq,
      Sum.inl.injEq]
  · rw [ite_eq_right (by simp)]
    rfl
  · rw [ite_eq_right (by simp)]
    rfl
  · rw [ite_eq_right (by simp)]
    rfl
  · rw [LeviBlocks.coordMatrix_inr]
    by_cases hk : k = k'
    · subst hk
      rw [LeviBlocks.cellMatrix_apply_eq, Pi.inv_apply]
      rw [posScalar_inv, coe_posScalar, Matrix.diagonal_apply]
      simp only [LeviBlocks.coordLabel, blockLabel_neg, blockLabel_key, Sum.inr.injEq,
        Sigma.mk.inj_iff, heq_eq_eq, true_and, eq_comm]
    · rw [LeviBlocks.cellMatrix_apply_ne c.widen _ (Ne.symm hk), ite_eq_right]
      intro he
      exact hk (congrArg Sigma.fst (Sum.inr_injective (Sum.inr_injective he)))

include hreal in
/-- The label block of the first position of the block `k`: all split directions are scalar on
it, also in the presence of a residual plane. -/
def evenSplitBlock (k : c.widen.ends) :
    (specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).SplitBlock (blockPos .sp c.widen k ⟨0, width_pos c.widen k⟩) where
  indices := Finset.univ.filter fun j =>
    cutLabel .sp c.widen j = cutLabel .sp c.widen (blockPos .sp c.widen k ⟨0, width_pos c.widen k⟩)
  mem := by simp
  diag X hX := even_split_isDiag c split hp hreal ⟨X, hX⟩
  scalar X hX j hj := even_split_entry_eq c split hp hreal ⟨X, hX⟩ (Finset.mem_filter.mp hj).2
    (by
      rw [(Finset.mem_filter.mp hj).2, LeviBlocks.cutLabel_blockPos]
      exact (LeviBlocks.key_neg c.widen k.2).ne)
  support z j hj l hl := (specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).block_of_mem_levi z.property j l (by
    intro e
    exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.symm.trans (Finset.mem_filter.mp hj).2⟩))

/-- The real entry of the split coordinate of `(g, h)` at the first position of the block `k` is
`log |det g_k| / (d · width k)`, where `|·|` is the normalized absolute value of `K` and
`d = [K : ℝ]`. -/
theorem evenBlockCoord_splitCoord (g : c.widen.Blocks K) (h : evenSO (m - c.last) split K) :
    evenBlockCoord c split hp ((specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair.splitCoord (evenLeviEquiv c split hp hreal (g, h))) =
      fun k => Real.log (localAbs ((g k : Matrix (Fin (c.widen.width k)) (Fin (c.widen.width k)) K).det)) /
          ((Module.finrank ℝ K : ℝ) * c.widen.width k) := by
  funext k
  let B := evenSplitBlock c split hp hreal k
  dsimp only [evenBlockCoord]
  rw [B.splitCoord_apply (specialLie m split K hp).dagger, RCLike.ofReal_re]
  let e : Fin (c.widen.width k) ≃ B.indices := Equiv.ofBijective
    (fun i => ⟨blockPos .sp c.widen k i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [LeviBlocks.cutLabel_blockPos, LeviBlocks.cutLabel_blockPos]⟩⟩)
    ⟨fun i j hij => LeviBlocks.blockPos_injective' c.widen k (congrArg Subtype.val hij), fun x => by
      obtain ⟨i, hi⟩ := LeviBlocks.exists_blockPos_of_cutLabel c.widen
        ((Finset.mem_filter.mp x.2).2.trans (LeviBlocks.cutLabel_blockPos c.widen k _))
      exact ⟨i, Subtype.ext hi⟩⟩
  have hcard : B.indices.card = c.widen.width k := by
    rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
  have hdet : (B.determinant (evenLeviEquiv c split hp hreal (g, h)) : K) =
      (g k : Matrix (Fin (c.widen.width k)) (Fin (c.widen.width k)) K).det := by
    rw [FlagPair.SplitBlock.determinant_val, ← Matrix.det_submatrix_equiv_self e]
    congr 1
    ext i j
    exact LeviBlocks.leviHom_blockPos c.widen g (resEquiv c K h) k i j
  rw [hdet, hcard]

/-- Without a residual plane of the split form, the split coordinate of `(g, h)` is
`evenBlockSplit` of the normalized logarithms `log |det g_k| / (d · width k)`. -/
theorem splitCoord_evenLeviEquiv (hn : split = true → ¬IsResidualPlane (cutLabel .sp c.widen))
    (g : c.widen.Blocks K) (h : evenSO (m - c.last) split K) :
    (specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair.splitCoord (evenLeviEquiv c split hp hreal (g, h)) =
      evenBlockSplit c split hp (fun k => Real.log (localAbs ((g k : Matrix (Fin (c.widen.width k)) (Fin (c.widen.width k)) K).det)) /
          ((Module.finrank ℝ K : ℝ) * c.widen.width k)) := by
  rw [← evenBlockCoord_splitCoord c split hp hreal g h]
  exact split_eq_evenBlockSplit c split hp hreal hn _

/-- The entries of `(g, h)` at the middle coordinates are the entries of `h`. -/
theorem evenLeviEquiv_apply_middlePos (g : c.widen.Blocks K) (h : evenSO (m - c.last) split K)
    (i j : Coord (m - c.last)) :
    ((((evenLeviEquiv c split hp hreal (g, h) : (specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair.leviSubgroup) : evenSO m split K) :
        GeneralLinear (size .sp (m + 1)) K) : Matrix (Coord m) (Coord m) K)
      (middlePos .sp c.widen (resCoord c i)) (middlePos .sp c.widen (resCoord c j)) =
      ((h : GeneralLinear (size .sp (m - c.last + 1)) K) :
          Matrix (Coord (m - c.last)) (Coord (m - c.last)) K) i j := by
  rw [evenLeviEquiv_apply, LeviBlocks.leviHom_middlePos, resEquiv_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]

theorem evenBlockSplit_apply_blockPos (x : c.widen.ends → ℝ) (k : c.widen.ends) :
    (evenBlockSplit c split hp x : evenMat m K) (blockPos .sp c.widen k ⟨0, width_pos c.widen k⟩)
      (blockPos .sp c.widen k ⟨0, width_pos c.widen k⟩) = algebraMap ℝ K (x k) := by
  rw [coe_evenBlockSplit, Matrix.diagonal_apply_eq, LeviBlocks.cutLabel_blockPos, blockLabel_key]

theorem evenBlockSplit_apply_of_label_eq_zero (x : c.widen.ends → ℝ) {i : Coord m}
    (hi : cutLabel .sp c.widen i = 0) : (evenBlockSplit c split hp x : evenMat m K) i i = 0 := by
  rw [coe_evenBlockSplit, Matrix.diagonal_apply_eq, hi, blockLabel_zero, map_zero]

theorem evenBlockSplit_eq_zero_iff (x : c.widen.ends → ℝ) :
    evenBlockSplit c split hp x = 0 ↔ x = 0 := by
  refine ⟨fun h => funext fun k => ?_, fun h => by rw [h, map_zero]⟩
  have h1 := congrArg (fun X : (specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair.splitPart => (X : evenMat m K)
    (blockPos .sp c.widen k ⟨0, width_pos c.widen k⟩)
    (blockPos .sp c.widen k ⟨0, width_pos c.widen k⟩)) h
  simp only [evenBlockSplit_apply_blockPos, ZeroMemClass.coe_zero, Matrix.zero_apply] at h1
  exact (algebraMap ℝ K).injective (h1.trans (map_zero _).symm)

/-- The widened cuts leave exactly two middle coordinates when `m - c.last = 0`. -/
theorem isResidualPlane_of_residual_eq_zero (hc : m - c.last = 0) :
    IsResidualPlane (cutLabel .sp c.widen) := by
  have hs : size .sp (m + 1 - c.widen.last) = 2 := by
    rw [← size_residual c, hc]
    rfl
  let x : Fin 2 → Index .sp (m + 1 - c.widen.last) := fun i => ⟨i, by omega⟩
  refine ⟨middlePos .sp c.widen (x 0), middlePos .sp c.widen (x 1), fun e => ?_,
    LeviBlocks.cutLabel_middlePos c.widen _, LeviBlocks.cutLabel_middlePos c.widen _,
    fun k hk => ?_⟩
  · have h := congrArg Fin.val (LeviBlocks.middlePos_injective c.widen e)
    simp [x] at h
  · obtain ⟨y, rfl⟩ := LeviBlocks.exists_middlePos_of_cutLabel c.widen hk
    have hy : (y : ℕ) < 2 := lt_of_lt_of_eq y.2 hs
    rcases (by omega : (y : ℕ) = 0 ∨ (y : ℕ) = 1) with h0 | h1
    · exact Or.inl (congrArg _ (Fin.ext (by simp [x, h0])))
    · exact Or.inr (congrArg _ (Fin.ext (by simp [x, h1])))

end EvenZero

section EvenPlaneZero

variable {m : ℕ} (c : EvenOrthogonal.Cuts m) {K : Type*} [RCLike K]
  [IsModuleTopology ℝ (evenMat m K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)
  (hreal : true = false → ∀ a : K, star a = a)

theorem planeSplit_apply_of_label_ne_zero (D : ResidualPlane (cutLabel .sp c.widen)) {i : Coord m}
    (hi : cutLabel .sp c.widen i ≠ 0) :
    ((planeSplit c hp D : (specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair.splitPart) : evenMat m K) i i = 0 := by
  rw [coe_planeSplit, ResidualPlane.direction, Matrix.diagonal_apply_eq, ResidualPlane.weight,
    ite_eq_right (fun e : i = D.a => hi (e ▸ D.zero)),
    ite_eq_right (fun e : i = D.a.rev => hi (e ▸ D.zero_rev)),
    sub_zero, map_zero]

theorem planeSplit_apply_axis (D : ResidualPlane (cutLabel .sp c.widen)) :
    ((planeSplit c hp D : (specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair.splitPart) : evenMat m K) D.a D.a = 1 := by
  rw [coe_planeSplit, ResidualPlane.direction, Matrix.diagonal_apply_eq, ResidualPlane.weight,
    ite_eq_left rfl, ite_eq_right D.ne, sub_zero, map_one]

theorem evenBlockSplit_add_planeSplit_eq_zero_iff (D : ResidualPlane (cutLabel .sp c.widen))
    (x : c.widen.ends → ℝ) (t : ℝ) :
    evenBlockSplit c true hp x + t • planeSplit c hp D = 0 ↔ x = 0 ∧ t = 0 := by
  constructor
  · intro h
    have hk : ∀ k, x k = 0 := by
      intro k
      have hl : cutLabel .sp c.widen (blockPos .sp c.widen k ⟨0, width_pos c.widen k⟩) ≠ 0 := by
        rw [LeviBlocks.cutLabel_blockPos]
        exact (LeviBlocks.key_neg c.widen k.2).ne
      have h1 := congrArg (fun X : (specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair.splitPart => (X : evenMat m K)
        (blockPos .sp c.widen k ⟨0, width_pos c.widen k⟩)
        (blockPos .sp c.widen k ⟨0, width_pos c.widen k⟩)) h
      simp only [Submodule.coe_add, Submodule.coe_smul, Matrix.add_apply, Matrix.smul_apply,
        evenBlockSplit_apply_blockPos, planeSplit_apply_of_label_ne_zero c hp D hl, smul_zero,
        add_zero, ZeroMemClass.coe_zero, Matrix.zero_apply] at h1
      exact (algebraMap ℝ K).injective (h1.trans (map_zero _).symm)
    have hx : x = 0 := funext hk
    refine ⟨hx, ?_⟩
    rw [hx, map_zero, zero_add] at h
    have h1 := congrArg (fun X : (specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair.splitPart => (X : evenMat m K) D.a D.a) h
    simp only [Submodule.coe_smul, Matrix.smul_apply, planeSplit_apply_axis,
      ZeroMemClass.coe_zero, Matrix.zero_apply] at h1
    exact (smul_eq_zero.mp h1).resolve_right one_ne_zero
  · rintro ⟨rfl, rfl⟩
    rw [map_zero, zero_smul, add_zero]

/-- With a residual plane `D` of the split form, the split coordinate of `(g, h)` is
`evenBlockSplit` of the normalized logarithms `log |det g_k| / (d · width k)` plus
`log |h_ii| / d` times the extra split direction `planeSplit D`, where `i` is the residual
coordinate at the axis `D.a`. -/
theorem splitCoord_evenLeviEquiv_plane (D : ResidualPlane (cutLabel .sp c.widen))
    (g : c.widen.Blocks K) (h : evenSO (m - c.last) true K) (i : Coord (m - c.last))
    (hi : middlePos .sp c.widen (resCoord c i) = D.a) :
    (specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair.splitCoord (evenLeviEquiv c true hp hreal (g, h)) =
      evenBlockSplit c true hp (fun k => Real.log (localAbs ((g k : Matrix (Fin (c.widen.width k)) (Fin (c.widen.width k)) K).det)) /
          ((Module.finrank ℝ K : ℝ) * c.widen.width k)) +
        (Real.log (localAbs (((h : GeneralLinear (size .sp (m - c.last + 1)) K) :
          Matrix (Coord (m - c.last)) (Coord (m - c.last)) K) i i)) / (Module.finrank ℝ K : ℝ)) • planeSplit c hp D := by
  have ha : RCLike.re (((specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair.splitCoord (evenLeviEquiv c true hp hreal (g, h)) :
      evenMat m K) D.a D.a) = Real.log (localAbs (((h : GeneralLinear (size .sp (m - c.last + 1)) K) :
          Matrix (Coord (m - c.last)) (Coord (m - c.last)) K) i i)) / (Module.finrank ℝ K : ℝ) := by
    rw [FlagPair.splitCoord_axis _ (specialLie m true K hp) rfl rfl rfl D, RCLike.ofReal_re]
    have he := evenLeviEquiv_apply_middlePos c true hp hreal g h i i
    rw [hi] at he
    exact congrArg (fun a => Real.log (localAbs a) / (Module.finrank ℝ K : ℝ)) he
  rw [← ha, ← evenBlockCoord_splitCoord c true hp hreal g h]
  exact split_eq_evenBlockSplit_add c hp D _

/-- In `SO(1,1)`, written with the antidiagonal form, the two diagonal entries are inverse to
each other. -/
theorem evenSO_plane_diag_mul (k : ℕ) (hk : k = 0) {h : GeneralLinear (size .sp (k + 1)) K}
    (hh : h ∈ evenSO k true K) {i j : Coord k} (hij : i ≠ j) :
    (h : Matrix (Coord k) (Coord k) K) i i * (h : Matrix (Coord k) (Coord k) K) j j = 1 := by
  subst hk
  have hd : (h : Matrix (Coord 0) (Coord 0) K).det = 1 := by
    have h1 : GeneralLinear.determinant h = 1 := hh.2
    have := congrArg Units.val h1
    rwa [Matrix.GeneralLinearGroup.val_det_apply] at this
  have ho : ∀ i j : Coord 0, i ≠ j → (h : Matrix (Coord 0) (Coord 0) K) i j = 0 :=
    fun i j hij => evenSO_plane_apply_of_ne 0 rfl hh hij
  let A : Matrix (Fin 2) (Fin 2) K := h.val
  have hA : A.det = 1 := hd
  have hAo : ∀ i j : Fin 2, i ≠ j → A i j = 0 := ho
  rw [Matrix.det_fin_two, hAo 0 1 (by decide), hAo 1 0 (by decide), mul_zero, sub_zero] at hA
  have key : ∀ i j : Fin 2, i ≠ j → A i i * A j j = 1 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hA
    · change A 1 1 * A 0 0 = 1
      rw [mul_comm]
      exact hA
    · exact absurd rfl hij
  exact key i j hij

end EvenPlaneZero

section EvenZeroLevi

variable {m : ℕ} (c : EvenOrthogonal.Cuts m) {K : Type*} [RCLike K] (split : Bool)
  [IsModuleTopology ℝ (evenMat m K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)
  (hreal : split = false → ∀ a : K, star a = a)

/-- An element `(g, h)` of the standard Levi subgroup of `SO_{2m+2}` lies in the zero Levi
subgroup if and only if every block `g_k` has determinant of absolute value `1` and, when the
residual group is the split `SO(1,1)`, the diagonal entries of `h` have absolute value `1`. -/
theorem evenLeviEquiv_mem_zeroLevi_iff (g : c.widen.Blocks K) (h : evenSO (m - c.last) split K) :
    ((evenLeviEquiv c split hp hreal (g, h) : (specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair.leviSubgroup) : evenSO m split K) ∈
        (specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair.zeroLeviSubgroup ↔
      (∀ k, localAbs ((g k : Matrix (Fin (c.widen.width k)) (Fin (c.widen.width k)) K).det) = 1) ∧
        (split = true → m - c.last = 0 → ∀ i, localAbs (((h : GeneralLinear (size .sp (m - c.last + 1)) K) :
          Matrix (Coord (m - c.last)) (Coord (m - c.last)) K) i i) = 1) := by
  have hb : (fun k => Real.log (localAbs ((g k : Matrix (Fin (c.widen.width k)) (Fin (c.widen.width k)) K).det)) /
          ((Module.finrank ℝ K : ℝ) * c.widen.width k)) = 0 ↔ ∀ k, localAbs ((g k : Matrix (Fin (c.widen.width k)) (Fin (c.widen.width k)) K).det) = 1 := by
    rw [funext_iff]
    refine forall_congr' fun k => ?_
    have hw : (0 : ℝ) < (Module.finrank ℝ K : ℝ) * c.widen.width k := by
      have := width_pos c.widen k
      have : 0 < Module.finrank ℝ K := Module.finrank_pos
      positivity
    rw [Pi.zero_apply, div_eq_zero_iff, or_iff_left hw.ne']
    exact ⟨Real.eq_one_of_pos_of_log_eq_zero (localAbs_pos (Matrix.GeneralLinearGroup.det (g k))),
      fun e => by rw [e, Real.log_one]⟩
  rw [mem_zeroLevi_iff_splitCoord_eq_zero]
  by_cases hn : split = true → ¬IsResidualPlane (cutLabel .sp c.widen)
  · rw [splitCoord_evenLeviEquiv c split hp hreal hn g h, evenBlockSplit_eq_zero_iff, hb]
    exact ⟨fun h1 => ⟨h1, fun hs hc => absurd (isResidualPlane_of_residual_eq_zero c hc) (hn hs)⟩,
      fun h1 => h1.1⟩
  · obtain ⟨hs, hr⟩ := not_imp.mp hn
    subst hs
    obtain ⟨D⟩ := ResidualPlane.nonempty_of_even (cutLabel_isSelfDual c.widen) (not_not.mp hr)
    have hc := residual_eq_zero c D
    obtain ⟨y, hy⟩ := LeviBlocks.exists_middlePos_of_cutLabel c.widen D.zero
    obtain ⟨x, hx⟩ := LeviBlocks.exists_middlePos_of_cutLabel c.widen D.zero_rev
    have hne : (resCoord c).symm y ≠ (resCoord c).symm x := fun e =>
      D.ne (by rw [← hx, ← hy, (resCoord c).symm.injective e])
    rw [splitCoord_evenLeviEquiv_plane c hp hreal D g h ((resCoord c).symm y)
      (by rw [Equiv.apply_symm_apply, hy]), evenBlockSplit_add_planeSplit_eq_zero_iff, hb]
    refine and_congr_right' ?_
    have hd : (0 : ℝ) < Module.finrank ℝ K := by exact_mod_cast Module.finrank_pos
    have hmul := evenSO_plane_diag_mul _ hc h.2 hne
    have h0 : ((h : GeneralLinear (size .sp (m - c.last + 1)) K) :
          Matrix (Coord (m - c.last)) (Coord (m - c.last)) K) ((resCoord c).symm y) ((resCoord c).symm y) ≠ 0 := left_ne_zero_of_mul_eq_one hmul
    have hpos : 0 < localAbs (((h : GeneralLinear (size .sp (m - c.last + 1)) K) :
          Matrix (Coord (m - c.last)) (Coord (m - c.last)) K) ((resCoord c).symm y) ((resCoord c).symm y)) :=
      localAbs_pos (Units.mk0 _ h0)
    rw [div_eq_zero_iff, or_iff_left hd.ne']
    constructor
    · intro hl _ _ i
      have ha := Real.eq_one_of_pos_of_log_eq_zero hpos hl
      by_cases e : i = (resCoord c).symm y
      · rw [e]
        exact ha
      · have h2 := congrArg localAbs (evenSO_plane_diag_mul _ hc h.2 e)
        rw [localAbs_mul, ha, mul_one] at h2
        rw [h2]
        simp [localAbs]
    · intro h1
      rw [h1 rfl hc, Real.log_one]

end EvenZeroLevi


section EvenAction

universe w v

variable {m : ℕ} (c : EvenOrthogonal.Cuts m) {K : Type*} [RCLike K] (split : Bool)
  [IsModuleTopology ℝ (evenMat m K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)
  (hreal : split = false → ∀ a : K, star a = a)

/-- The coefficient formula `ξ (evenBlockSplit x) = ∑_k x_k ξ(e_k)`. -/
theorem apply_evenBlockSplit (ξ : (specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair.ComplexDual) (x : c.widen.ends → ℝ) :
    ξ (evenBlockSplit c split hp x) =
      ∑ k, (x k : ℂ) * ξ (evenBlockSplit c split hp (Pi.single k 1)) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (Pi.single k (x k) : c.widen.ends → ℝ) = x k • Pi.single k 1 by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, map_smul, Complex.real_smul]

/-- In a Hilbert block model of a nonzero representation `π` of the standard Levi subgroup on which
the split part acts by the character `exp ξ`, the positive scalar `exp t` of the block `k`
acts on the block representation `τ k` by `exp (t ξ(e_k))`, where
`e_k = evenBlockSplit (δ_k)`. -/
theorem even_block_action
    {π : HilbertRepresentation.{_, w} (specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair.leviSubgroup} [Nontrivial π.Space]
    {τ : ∀ k : c.widen.ends,
      HilbertRepresentation.{_, v} (Matrix.GeneralLinearGroup (Fin (c.widen.width k)) K)}
    {σ : HilbertRepresentation.{_, v} (evenSO (m - c.last) split K)}
    (hm : IsHilbertBlockModel _ _ (evenLeviEquiv c split hp hreal) π τ σ)
    {ξ : (specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair.ComplexDual} (hξ : Component.SplitAction π ξ)
    (k : c.widen.ends) (t : ℝ) (z : (τ k).Space) :
    (τ k).action (posScalar (c.widen.width k) K t) z =
      Complex.exp (t * ξ (evenBlockSplit c split hp (Pi.single k 1))) • z := by
  refine hm.block_action_eq_smul k _ _ (fun v => ?_) z
  have he : ((Pi.mulSingle k (posScalar (c.widen.width k) K t) : c.widen.Blocks K),
      (1 : evenSO (m - c.last) split K)) =
      ((fun k' => posScalar (c.widen.width k') K ((Pi.single k t : c.widen.ends → ℝ) k')), 1) := by
    refine Prod.ext (funext fun k' => ?_) rfl
    change (Pi.mulSingle k (posScalar (c.widen.width k) K t) : c.widen.Blocks K) k' =
      posScalar (c.widen.width k') K ((Pi.single k t : c.widen.ends → ℝ) k')
    by_cases e : k' = k
    · subst e
      rw [Pi.mulSingle_eq_same, Pi.single_eq_same]
    · rw [Pi.mulSingle_eq_of_ne e, Pi.single_eq_of_ne e, posScalar_zero]
  have hs : (Pi.single k t : c.widen.ends → ℝ) = t • Pi.single k 1 := by
    ext k'
    by_cases e : k' = k
    · subst e
      simp
    · simp [Pi.single_eq_of_ne e]
  have h1 : evenLeviEquiv c split hp hreal (Pi.mulSingle k (posScalar (c.widen.width k) K t), 1) =
      (specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair.splitPartExp (evenBlockSplit c split hp (t • Pi.single k 1)) := by
    rw [he, evenLeviEquiv_posScalar, hs]
  refine (congrArg (fun y => π.action y v) h1).trans ((hξ _ v).trans ?_)
  rw [map_smul, map_smul, Complex.real_smul]

/-- Without a residual plane of the split form: reconstruction of a representation of the
standard Levi subgroup with split character `exp ξ` from its restriction to the zero Levi
subgroup, in the block coordinates. -/
theorem even_action_eq (hn : split = true → ¬IsResidualPlane (cutLabel .sp c.widen))
    {π : HilbertRepresentation.{_, w} (specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair.leviSubgroup}
    {ξ : (specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair.ComplexDual} (hξ : Component.SplitAction π ξ)
    (g : c.widen.Blocks K) (h : evenSO (m - c.last) split K) (x : π.Space) :
    π.action (evenLeviEquiv c split hp hreal (g, h)) x =
      Complex.exp (∑ k, ((Real.log (localAbs ((g k : Matrix (Fin (c.widen.width k)) (Fin (c.widen.width k)) K).det)) /
          ((Module.finrank ℝ K : ℝ) * c.widen.width k) : ℝ) : ℂ) * ξ (evenBlockSplit c split hp (Pi.single k 1))) •
        (Component.onZero π).action
          ((specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair.zeroLeviPart (evenLeviEquiv c split hp hreal (g, h))) x := by
  refine (hξ.action _ x).trans (congrArg (fun s : ℂ => Complex.exp s • (Component.onZero π).action
    ((specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair.zeroLeviPart (evenLeviEquiv c split hp hreal (g, h))) x) ?_)
  rw [splitCoord_evenLeviEquiv c split hp hreal hn]
  exact apply_evenBlockSplit c split hp ξ _

end EvenAction

section EvenPlaneAction

universe w v

variable {m : ℕ} (c : EvenOrthogonal.Cuts m) {K : Type*} [RCLike K]
  [IsModuleTopology ℝ (evenMat m K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)
  (hreal : true = false → ∀ a : K, star a = a)

/-- With a residual plane `D` of the split form: reconstruction of a representation of the
standard Levi subgroup with split character `exp ξ` from its restriction to the zero Levi
subgroup; the extra split direction `planeSplit D` contributes `log |h_ii| / d`, where `i` is
the residual coordinate at the axis `D.a`. -/
theorem even_action_eq_plane (D : ResidualPlane (cutLabel .sp c.widen))
    {π : HilbertRepresentation.{_, w} (specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair.leviSubgroup}
    {ξ : (specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair.ComplexDual} (hξ : Component.SplitAction π ξ)
    (g : c.widen.Blocks K) (h : evenSO (m - c.last) true K) (i : Coord (m - c.last))
    (hi : middlePos .sp c.widen (resCoord c i) = D.a) (x : π.Space) :
    π.action (evenLeviEquiv c true hp hreal (g, h)) x =
      Complex.exp (∑ k, ((Real.log (localAbs ((g k : Matrix (Fin (c.widen.width k)) (Fin (c.widen.width k)) K).det)) /
          ((Module.finrank ℝ K : ℝ) * c.widen.width k) : ℝ) : ℂ) * ξ (evenBlockSplit c true hp (Pi.single k 1)) +
          ((Real.log (localAbs (((h : GeneralLinear (size .sp (m - c.last + 1)) K) :
          Matrix (Coord (m - c.last)) (Coord (m - c.last)) K) i i)) / (Module.finrank ℝ K : ℝ) : ℝ) : ℂ) *
            ξ (planeSplit c hp D)) •
        (Component.onZero π).action
          ((specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair.zeroLeviPart (evenLeviEquiv c true hp hreal (g, h))) x := by
  refine (hξ.action _ x).trans (congrArg (fun s : ℂ => Complex.exp s • (Component.onZero π).action
    ((specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair.zeroLeviPart (evenLeviEquiv c true hp hreal (g, h))) x) ?_)
  rw [splitCoord_evenLeviEquiv_plane c hp hreal D g h i hi, map_add, map_smul,
    apply_evenBlockSplit, Complex.real_smul]

theorem coe_smul_planeSplit (D : ResidualPlane (cutLabel .sp c.widen)) (t : ℝ) :
    ((t • planeSplit c hp D : (specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair.splitPart) : evenMat m K) =
      Matrix.diagonal fun i => algebraMap ℝ K (t * D.weight i) := by
  rw [Submodule.coe_smul, coe_planeSplit, ResidualPlane.direction]
  simp only [map_mul]
  rw [Algebra.smul_def, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_mul_diagonal]
  rfl

theorem plane_weight_eq_zero_of_label_ne_zero (D : ResidualPlane (cutLabel .sp c.widen)) {i : Coord m}
    (hi : cutLabel .sp c.widen i ≠ 0) : D.weight i = 0 := by
  rw [ResidualPlane.weight, ite_eq_right (fun e : i = D.a => hi (e ▸ D.zero)),
    ite_eq_right (fun e : i = D.a.rev => hi (e ▸ D.zero_rev)), sub_zero]

/-- The block components of `exp (t · planeSplit D)` are trivial. -/
theorem evenLeviEquiv_symm_planeExp_fst (D : ResidualPlane (cutLabel .sp c.widen)) (t : ℝ) :
    ((evenLeviEquiv c true hp hreal).symm ((specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair.splitPartExp (t • planeSplit c hp D))).1 = 1 := by
  have hz := (evenLeviEquiv c true hp hreal).apply_symm_apply
    ((specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair.splitPartExp (t • planeSplit c hp D))
  generalize (evenLeviEquiv c true hp hreal).symm
    ((specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair.splitPartExp (t • planeSplit c hp D)) = q at hz ⊢
  have h2 : (((((specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair.splitPartExp (t • planeSplit c hp D) : (specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair.leviSubgroup) :
      evenSO m true K) : GeneralLinear (size .sp (m + 1)) K) : Matrix (Coord m) (Coord m) K) =
      Matrix.diagonal fun i => algebraMap ℝ K (Real.exp (t * D.weight i)) :=
    toUnits_splitPartExp_diagonal (specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)) _ _ (coe_smul_planeSplit c hp D t)
  funext k
  apply Units.ext
  ext i j
  have h1 : ((q.1 k : Matrix.GeneralLinearGroup (Fin (c.widen.width k)) K) :
      Matrix (Fin (c.widen.width k)) (Fin (c.widen.width k)) K) i j =
      (((((specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair.splitPartExp (t • planeSplit c hp D) : (specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair.leviSubgroup) : evenSO m true K) :
        GeneralLinear (size .sp (m + 1)) K) : Matrix (Coord m) (Coord m) K)
        (blockPos .sp c.widen k i) (blockPos .sp c.widen k j) := by
    rw [← hz, evenLeviEquiv_apply, LeviBlocks.leviHom_blockPos]
  have hl : cutLabel .sp c.widen (blockPos .sp c.widen k i) ≠ 0 := by
    rw [LeviBlocks.cutLabel_blockPos]
    exact (LeviBlocks.key_neg c.widen k.2).ne
  rw [h1, h2, Matrix.diagonal_apply, Pi.one_apply, Units.val_one, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp [plane_weight_eq_zero_of_label_ne_zero c D hl]
  · rw [ite_eq_right (fun e => hij (LeviBlocks.blockPos_injective' c.widen k e)), ite_eq_right hij]

include hreal in
/-- The residual component of `exp (t · planeSplit D)`: the element `diag(e^t, e^{-t})` of the
split `SO(1,1)`, with `e^t` at the residual coordinate of the axis `D.a`. -/
def planeResidual (D : ResidualPlane (cutLabel .sp c.widen)) (t : ℝ) :
    evenSO (m - c.last) true K :=
  ((evenLeviEquiv c true hp hreal).symm ((specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair.splitPartExp (t • planeSplit c hp D))).2

theorem evenLeviEquiv_planeResidual (D : ResidualPlane (cutLabel .sp c.widen)) (t : ℝ) :
    evenLeviEquiv c true hp hreal (1, planeResidual c hp hreal D t) =
      (specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair.splitPartExp (t • planeSplit c hp D) := by
  have he : ((1 : c.widen.Blocks K), planeResidual c hp hreal D t) =
      (evenLeviEquiv c true hp hreal).symm ((specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair.splitPartExp (t • planeSplit c hp D)) :=
    Prod.ext (evenLeviEquiv_symm_planeExp_fst c hp hreal D t).symm rfl
  rw [he, ContinuousMulEquiv.apply_symm_apply]

/-- The entries of `planeResidual D t`: it is diagonal, with entry `exp (t · w)` at the residual
coordinate `i`, where `w = ±1` is the weight of the extra split direction there. -/
theorem planeResidual_apply (D : ResidualPlane (cutLabel .sp c.widen)) (t : ℝ)
    (i j : Coord (m - c.last)) :
    (((planeResidual c hp hreal D t : evenSO (m - c.last) true K) :
        GeneralLinear (size .sp (m - c.last + 1)) K) :
        Matrix (Coord (m - c.last)) (Coord (m - c.last)) K) i j =
      if i = j then
        algebraMap ℝ K (Real.exp (t * D.weight (middlePos .sp c.widen (resCoord c i))))
      else 0 := by
  have h2 : (((((specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair.splitPartExp (t • planeSplit c hp D) : (specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair.leviSubgroup) :
      evenSO m true K) : GeneralLinear (size .sp (m + 1)) K) : Matrix (Coord m) (Coord m) K) =
      Matrix.diagonal fun i => algebraMap ℝ K (Real.exp (t * D.weight i)) :=
    toUnits_splitPartExp_diagonal (specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)) _ _ (coe_smul_planeSplit c hp D t)
  have h1 := evenLeviEquiv_apply_middlePos c true hp hreal 1 (planeResidual c hp hreal D t) i j
  rw [evenLeviEquiv_planeResidual, h2] at h1
  rw [← h1, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [ite_eq_right (fun e => hij ((resCoord c).injective
      (LeviBlocks.middlePos_injective c.widen e))), ite_eq_right hij]

/-- In a Hilbert block model of a nonzero representation `π` of the standard Levi subgroup on which
the split part acts by the character `exp ξ`, the element `planeResidual D t` of the residual
`SO(1,1)` acts on the residual representation `σ` by `exp (t ξ(planeSplit D))`. -/
theorem even_plane_action (D : ResidualPlane (cutLabel .sp c.widen))
    {π : HilbertRepresentation.{_, w} (specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair.leviSubgroup} [Nontrivial π.Space]
    {τ : ∀ k : c.widen.ends,
      HilbertRepresentation.{_, v} (Matrix.GeneralLinearGroup (Fin (c.widen.width k)) K)}
    {σ : HilbertRepresentation.{_, v} (evenSO (m - c.last) true K)}
    (hm : IsHilbertBlockModel _ _ (evenLeviEquiv c true hp hreal) π τ σ)
    {ξ : (specialFlag m true K hp (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair.ComplexDual} (hξ : Component.SplitAction π ξ) (t : ℝ) (z : σ.Space) :
    σ.action (planeResidual c hp hreal D t) z =
      Complex.exp (t * ξ (planeSplit c hp D)) • z := by
  refine hm.residual_action_eq_smul (planeResidual c hp hreal D t)
    (Complex.exp (t * ξ (planeSplit c hp D))) (fun v => ?_) z
  refine (congrArg (fun y => π.action y v) (evenLeviEquiv_planeResidual c hp hreal D t)).trans
    ((hξ _ v).trans ?_)
  rw [map_smul, Complex.real_smul]

end EvenPlaneAction

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
