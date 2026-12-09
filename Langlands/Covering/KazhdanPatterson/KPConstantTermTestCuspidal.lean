import Langlands.Covering.GenuineBlockAverageCalculus
import Langlands.Covering.KazhdanPatterson.BlockLogHeightInvariance
import Langlands.Representation.Aubert.CutTransitionMaps

/-!
# The test function of a constant term is a cuspidal test function

This module proves `KPConstantTermTestCuspidalStatement`: for a smooth metaplectic form `φ` whose
constant terms along all strictly finer block shapes than `P` vanish, the test function
`kpConstantTermTest D hOpen hπ hA σ hσ P φ b` is a cuspidal test function along `P`.

See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open NumberField
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

set_option linter.style.haveILetI false

universe u v w

section Cuts

variable {r : ℕ} (P : BlockShape r)

/-- A cut `c` of `P` separates the coordinates `i ≤ c` from the coordinates `j > c`. -/
theorem blockIndex_lt_of_cut {c : Fin (r - 1)} (hc : c ∈ P.cuts) {i j : Fin r}
    (hi : i.val ≤ c.val) (hj : c.val < j.val) :
    Geometric.blockIndex P i < Geometric.blockIndex P j := by
  refine lt_of_le_of_ne (Geometric.blockIndex_monotone P (Fin.le_def.mpr (by omega)))
    fun heq => ?_
  have := ((Geometric.blockIndex_eq_iff_cut_sides P i j).mp heq c hc).mp hi
  omega

/-- Coordinates in different blocks are separated by a cut. -/
theorem exists_cut_of_blockIndex_lt {i j : Fin r}
    (hlt : Geometric.blockIndex P i < Geometric.blockIndex P j) :
    ∃ c ∈ P.cuts, i.val ≤ c.val ∧ c.val < j.val := by
  have hij : i.val < j.val := by
    by_contra hn
    exact (not_le_of_gt hlt) (Geometric.blockIndex_monotone P (Fin.le_def.mpr (by omega)))
  by_contra hno
  push Not at hno
  refine hlt.ne ((Geometric.blockIndex_eq_iff_cut_sides P i j).mpr fun c hc => ?_)
  have := hno c hc
  constructor
  · intro hic
    have := this hic
    omega
  · intro hjc
    omega

/-- The rational points of the parabolic of shape `P` have zero lower left block for every cut
step of `P`. -/
theorem hasZeroLowerLeftBlock_of_mem_parabolic {R : Type*} [CommRing R]
    {γ : GeneralLinear r R} (hγ : γ ∈ P.parabolic R) {k : ℕ} (hk : IsCutStep P k) :
    HasZeroLowerLeftBlock (r - k) γ.val := by
  obtain ⟨c, hc, hck⟩ := hk
  intro i j hi hj
  exact (Geometric.mem_parabolic_iff_blockIndex R P γ).mp hγ i j
    (blockIndex_lt_of_cut P hc (by omega) (by omega))

/-- The block unipotent elements of the shape `(c + 1, r - c - 1)` of a cut `c` of `P` lie in the
unipotent radical of `P`. -/
theorem blockUnipotent_mem_unipotentSubgroup {R : Type*} [CommRing R] {a b : ℕ}
    (h : a + b = r) {c : Fin (r - 1)} (hc : c ∈ P.cuts) (hca : c.val + 1 = a)
    (X : Matrix (Fin a) (Fin b) R) : blockUnipotent h X ∈ P.unipotentSubgroup R := by
  rw [Aubert.mem_unipotentSubgroup_iff_blockIndex]
  intro i j hji
  rw [blockUnipotent_apply, dite_eq_right]
  intro hij
  exact absurd hji (not_le_of_gt (blockIndex_lt_of_cut P hc (by omega) (by omega)))

end Cuts

section Invariance

variable {K : Type u} [Field K] [NumberField K] {E : Type v} [Group E] [TopologicalSpace E]
  {r : ℕ} {p : E →* AdelicGL K r} {s : RationalGL K r →* E} (U : UnipotentLiftFamily p s)
  {ℓ : upperUnipotent r (Adeles K) →* E} (hl : IsCompatibleBorelLift U ℓ)

include hl in
/-- Left invariance under the lifted radicals of the cut shapes of `P` implies left invariance
under every lifted block unipotent element whose image lies in the unipotent radical of `P`. -/
theorem invariant_lift_of_mem_unipotentSubgroup (P : BlockShape r) (f : E → ℂ)
    (hf : ∀ {a b : ℕ} (h : a + b = r) (c : Fin (r - 1)), c ∈ P.cuts → c.val + 1 = a →
      ∀ Y g, f (U.lift h Y * g) = f g)
    {a b : ℕ} (h : a + b = r) (X : AdelicBlockUnipotent K a b)
    (hX : blockUnipotent h (Multiplicative.toAdd X) ∈ P.unipotentSubgroup (Adeles K)) (g : E) :
    f (U.lift h X * g) = f g := by
  let Fix : E → Prop := fun y => ∀ g, f (y * g) = f g
  have hmul : ∀ y z, Fix (U.lift h y) → Fix (U.lift h z) → Fix (U.lift h (y * z)) :=
    fun y z hy hz g => by rw [map_mul, mul_assoc, hy, hz]
  have hone : Fix (U.lift h 1) := fun g => by rw [map_one, one_mul]
  have hX' : X = ∏ i, ∏ j, Multiplicative.ofAdd
      (Matrix.single i j (Multiplicative.toAdd X i j)) := by
    simp_rw [← ofAdd_sum]
    exact congrArg Multiplicative.ofAdd (Matrix.matrix_eq_sum_single (Multiplicative.toAdd X))
  suffices hFix : Fix (U.lift h X) from hFix g
  rw [hX']
  refine Finset.prod_induction _ (fun y => Fix (U.lift h y)) hmul hone fun i _ => ?_
  refine Finset.prod_induction _ (fun y => Fix (U.lift h y)) hmul hone fun j _ => ?_
  show Fix (U.lift h (Multiplicative.ofAdd (Matrix.single i j (Multiplicative.toAdd X i j))))
  set x := Multiplicative.toAdd X i j with hxdef
  by_cases hx : x = 0
  · rw [hx, Matrix.single_zero, ofAdd_zero]
    exact hone
  let p₀ : Fin r := ⟨i.val, by omega⟩
  let q₀ : Fin r := ⟨a + j.val, by omega⟩
  have hpq : p₀ ≠ q₀ := fun he => by
    have := congrArg Fin.val he
    simp only [p₀, q₀] at this
    omega
  have hent : (blockUnipotent h (Multiplicative.toAdd X) : Matrix (Fin r) (Fin r) (Adeles K))
      p₀ q₀ = x := by
    rw [blockUnipotent_apply, dite_eq_left ⟨by simp [p₀], by simp [q₀]⟩, hxdef]
    simp only [p₀, q₀, Nat.add_sub_cancel_left, Fin.eta]
  have hlt : Geometric.blockIndex P p₀ < Geometric.blockIndex P q₀ := by
    by_contra hn
    have h0 := (Aubert.mem_unipotentSubgroup_iff_blockIndex P _).mp hX p₀ q₀ (not_lt.mp hn)
    rw [hent, ite_eq_right hpq] at h0
    exact hx h0
  obtain ⟨c, hc, hic, hcj⟩ := exists_cut_of_blockIndex_lt P hlt
  simp only [p₀, q₀] at hic hcj
  have hcr := c.isLt
  have h₂ : (c.val + 1) + (r - (c.val + 1)) = r := by omega
  let Y : Matrix (Fin (c.val + 1)) (Fin (r - (c.val + 1))) (Adeles K) :=
    Matrix.single ⟨i.val, by omega⟩ ⟨a + j.val - (c.val + 1), by omega⟩ x
  have hmat : blockUnipotent h (Matrix.single i j x) = blockUnipotent h₂ Y := by
    ext p' q'
    rw [blockUnipotent_apply, blockUnipotent_apply]
    simp only [Y, Matrix.single_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  have hlift : U.lift h (Multiplicative.ofAdd (Matrix.single i j x)) =
      U.lift h₂ (Multiplicative.ofAdd Y) := by
    rw [← hl h, ← hl h₂]
    congr 1
    exact Subtype.ext hmat
  rw [hlift]
  exact fun g => hf h₂ c hc rfl _ g

end Invariance

section Fold

variable {K : Type u} [Field K] [NumberField K] {E : Type v} [Group E] [TopologicalSpace E]
  [ContinuousMul E] [CompactSpace (AdeleQuotient K)]
  {r : ℕ} {p : E →* AdelicGL K r} {s : RationalGL K r →* E} (U : UnipotentLiftFamily p s)
  (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {m : ℕ} (hm : 0 < m)
  (hker : ∀ x, p x = 1 → x ^ m = 1)
  {ℓ : upperUnipotent r (Adeles K) →* E} (hl : IsCompatibleBorelLift U ℓ)

include hcent hm hker hl in
/-- The constant term along `P` is left invariant under the lifted radical of each cut shape. -/
theorem blockConstantTerm_lift_mul_of_cut {f : E → ℂ} (hf : IsBorelGood s f) (P : BlockShape r)
    {a b : ℕ} (h : a + b = r) (c : Fin (r - 1)) (hc : c ∈ P.cuts) (hca : c.val + 1 = a)
    (Y : AdelicBlockUnipotent K a b) (g : E) :
    blockConstantTerm U P f (U.lift h Y * g) = blockConstantTerm U P f g := by
  have hcr := c.isLt
  have hb : b < r := by omega
  obtain rfl : a = r - b := by omega
  exact stepFold_lift_mul U hcent hm hker hl hf (fun k : Fin r => IsCutStep P k) ⟨b, hb⟩
    ⟨c, hc, by simp only; omega⟩ Y g

end Fold

/-- **The test function of a constant term is a cuspidal test function.** -/
theorem kpConstantTermTestCuspidal : KPConstantTermTestCuspidalStatement.{u, w} := by
  intro K _ _ _ n _ r A _ _ D _ _ hOpen hπ hA σ hσ ε φ P b
  letI := D.adelicTopology
  letI := D.adelic_isTopologicalGroup hOpen
  intro hφ hQ hb
  have hcent := kpNumberFieldAdelicProjection_ker_commute D
  have hm : 0 < n := Nat.pos_of_neZero n
  have hker := kpNumberFieldAdelicProjection_ker_pow D hA
  obtain ⟨ℓ, hl⟩ : ∃ ℓ, IsCompatibleBorelLift (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
      ℓ := ⟨_, isCompatibleBorelLift_splitting _ hm (kpNumberFieldAdelicProjection_ker_le_center D)
        (fun z hz => kpNumberFieldAdelicProjection_ker_pow D hA z hz)
        (kpNumberFieldAdelicProjection_surjective D)⟩
  have hgood : IsBorelGood σ φ := ⟨hφ.1, fun γ _ g => hφ.2.2.1 γ g⟩
  have hΦgood := hgood.stepFold (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) hcent hm hker
    (fun k : Fin r => IsCutStep P k) (List.finRange r)
  have hpc := kpNumberFieldAdelicProjection_continuous D hOpen hπ
  have hβu : ∀ {a b' : ℕ} (h : a + b' = r) (Y : AdelicBlockUnipotent K a b')
      (g : D.cocycle.Extension),
      (b (blockLogHeight P (kpNumberFieldAdelicProjection D
        ((kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ).lift h Y * g))) : ℂ) =
      (b (blockLogHeight P (kpNumberFieldAdelicProjection D g)) : ℂ) := by
    intro a b' h Y g
    rw [map_mul, show kpNumberFieldAdelicProjection D
        ((kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ).lift h Y) =
        blockUnipotent h (Multiplicative.toAdd Y) from
      (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ).isUnipotentLift h _,
      blockLogHeight_mul_of_unitriangular P _ (blockUnipotent_isUpperTriangular h _)
        (fun i => by rw [blockUnipotent_apply, dite_eq_right (by omega), ite_eq_left rfl])]
  dsimp only [IsKPCuspidalTest]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Complex.continuous_conj.comp hΦgood.1).mul
      (Complex.continuous_ofReal.comp (hb.comp ((continuous_blockLogHeight P).comp hpc)))
  · intro γ hγ g
    simp only [kpConstantTermTest]
    rw [blockConstantTerm_eq_stepFold, stepFold_section_mul _ hcent hm hker hgood _ γ
      (fun k hk => hasZeroLowerLeftBlock_of_mem_parabolic P hγ hk) (hφ.2.2.1 γ), map_mul, hσ,
      blockLogHeight_rational_mul P γ hγ]
  · intro a b' h X hX g
    rw [show kpNumberFieldAdelicProjection D
        ((kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ).lift h X) =
        blockUnipotent h (Multiplicative.toAdd X) from
      (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ).isUnipotentLift h _] at hX
    simp only [kpConstantTermTest]
    rw [hβu h X g, invariant_lift_of_mem_unipotentSubgroup _ hl P _
      (fun h c hc hca Y g => blockConstantTerm_lift_mul_of_cut _ hcent hm hker hl hgood P h c hc
        hca Y g) h X hX g]
  · intro a b' h ha hb' hnot
    have hc₀r : a - 1 < r - 1 := by omega
    let c₀ : Fin (r - 1) := ⟨a - 1, hc₀r⟩
    have hc₀ : c₀ ∉ P.cuts := fun hc => hnot fun X => by
      rw [show kpNumberFieldAdelicProjection D
          ((kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ).lift h X) =
          blockUnipotent h (Multiplicative.toAdd X) from
        (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ).isUnipotentLift h _]
      exact blockUnipotent_mem_unipotentSubgroup P h hc (by simp only [c₀]; omega) _
    obtain rfl : a = r - b' := by omega
    let k : Fin r := ⟨b', by omega⟩
    let Q : BlockShape r := (BlockShape.cutEquiv r).symm (insert c₀ P.cuts)
    have hQcuts : Q.cuts = insert c₀ P.cuts := BlockShape.cuts_cutEquiv_symm _
    have hbk : ¬ IsCutStep P (k : ℕ) := by
      rintro ⟨c, hc, hck⟩
      have hcc : c = c₀ := Fin.ext (by simp only [c₀, k] at hck ⊢; omega)
      exact hc₀ (hcc ▸ hc)
    have hS' : ∀ k' : Fin r, IsCutStep Q (k' : ℕ) ↔ IsCutStep P (k' : ℕ) ∨ k' = k := by
      intro k'
      simp only [IsCutStep, hQcuts, Finset.mem_insert]
      constructor
      · rintro ⟨c, hc | hc, hck⟩
        · right
          subst hc
          exact Fin.ext (by simp only [c₀, k] at hck ⊢; omega)
        · exact Or.inl ⟨c, hc, hck⟩
      · rintro (⟨c, hc, hck⟩ | rfl)
        · exact ⟨c, Or.inr hc, hck⟩
        · exact ⟨c₀, Or.inl rfl, by simp only [c₀, k]; omega⟩
    have hins := stepFold_insert (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) hcent hm
      hker hl hgood k (fun k : Fin r => IsCutStep P k) hbk (fun k : Fin r => IsCutStep Q k) hS'
      (List.finRange r) (List.nodup_finRange r)
    rw [ite_eq_left (List.mem_finRange k)] at hins
    have hzero := hQ Q (by rw [hQcuts]; exact Finset.ssubset_insert hc₀)
    have hstep : stepAverage (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) k
        (blockConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) P φ) = 0 :=
      hins.symm.trans hzero
    funext g
    refine (blockUnipotentAverage_conj_mul _
      (blockConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) P φ)
      (fun e => (b (blockLogHeight P (kpNumberFieldAdelicProjection D e)) : ℂ)) (hβu h) g).trans ?_
    change starRingEnd ℂ (stepAverage (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) k
        (blockConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) P φ) g) * _ = 0
    rw [hstep]
    simp

end Langlands.KazhdanPatterson
