import Langlands.Global.SimilitudeFiniteCongruenceHaar
import Langlands.Shimura.PEL.HarrisKottwitzTamagawa

/-! # Finite product volumes of similitude congruence subgroups -/

noncomputable section

open Filter Function MeasureTheory Module Set
open scoped NNReal ENNReal Pointwise TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Global Langlands.Shimura.KottwitzGlobal

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)

local notation "V" => FinitePlace ℚ
local notation "K" v:max => FiniteCompletion ℚ v
local notation "Bv" v:max => (K v ⊗[ℚ] B)

private local instance (v : V) : TopologicalSpace (Bv v) := moduleTopology (K v) _
private local instance (v : V) : IsTopologicalRing (Bv v) :=
  IsModuleTopology.isTopologicalRing (K v) _
private local instance (v : V) : MeasurableSpace (σ.Points (K v)) := borel _
attribute [local instance] finiteAdelicBorel

local notation "J" v:max Λ:max N:max =>
  AlgebraInvolution.orderCongruenceSubgroup (AlgebraInvolution.baseChange σ (K v))
    (localCompletedOrder Λ v) N
local notation "U" v:max Λ:max N:max => SetLike.coe (J v Λ N)

/-- A convergence-normalized product on the finite adelic similitude group
whose base compact opens are the level-one subgroups of a full order. -/
def IsCongruenceTamagawaFiniteProduct (Λ : Subring B)
    (localHaar : ∀ v : V, Measure (σ.Points (K v))) (factor : V → ℝ≥0)
    (residue : ℝ≥0) (μ : Measure σ.FiniteAdelicPoints) : Prop :=
  IsTamagawaFiniteProduct (fun v g => σ.finiteLocalMap v g) (fun v => U v Λ 1)
    localHaar factor residue μ

/-- A positive integer level is equivalent to level one at almost every place. -/
theorem eventually_orderCongruenceSubgroup_eq_one (Λ : Subring B)
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {N : ℕ} (hN : N ≠ 0) : ∀ᶠ v : V in cofinite, J v Λ N = J v Λ 1 := by
  obtain ⟨b, hb⟩ := exists_order_basis_span Λ hfg hspan
  have hInv := (algebraMap ℚ (FiniteAdeles ℚ) (N : ℚ)⁻¹).cofinite_mem_adicCompletionIntegers
  filter_upwards [hInv] with v hv
  change algebraMap ℚ (K v) ((N : ℚ)⁻¹) ∈ v.adicCompletionIntegers ℚ at hv
  rw [map_inv₀, map_natCast] at hv
  let R := v.adicCompletionIntegers ℚ
  have hne : (N : K v) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ (K v))]
    exact (algebraMap ℚ (K v)).injective.ne (Nat.cast_ne_zero.mpr hN)
  have hsmul : (N : K v) • (localCompletedOrder Λ v : Set (Bv v)) = localCompletedOrder Λ v := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change y ∈ localCompletedOrder Λ v at hy
      change (N : K v) • y ∈ localCompletedOrder Λ v
      rw [mem_localCompletedOrder hb] at hy ⊢
      intro i
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact R.toSubring.mul_mem (natCast_mem R.toSubring N) (hy i)
    · intro hx
      refine ⟨(N : K v)⁻¹ • x, ?_, smul_inv_smul₀ hne x⟩
      change x ∈ localCompletedOrder Λ v at hx
      change (N : K v)⁻¹ • x ∈ localCompletedOrder Λ v
      rw [mem_localCompletedOrder hb] at hx ⊢
      intro i
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact R.toSubring.mul_mem hv (hx i)
  ext g
  simp only [mem_orderCongruenceSubgroup, Nat.cast_one, one_smul, hsmul]

variable [Nontrivial B]

/-- The local completed-order congruence subgroup is compact and open at
every positive integer level. -/
theorem isCompact_isOpen_localCompletedOrderCongruence (Λ : Subring B)
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {N : ℕ} (hN : N ≠ 0) (v : V) :
    IsCompact (U v Λ N) ∧ IsOpen (U v Λ N) := by
  classical
  obtain ⟨b, hb⟩ := exists_order_basis_span Λ hfg hspan
  have himg : σ.finiteLocalMap v '' σ.congruencePoints Λ N = U v Λ N := by
    ext g
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (σ.mem_congruencePoints_iff_local hb hN x).mp hx v
    · intro hg
      let a := Function.update (fun w : V => (1 : σ.Points (K w))) v g
      obtain ⟨x, hx⟩ := σ.exists_finiteAdelicPoints_insert {v} a
      have hxv : σ.finiteLocalMap v x = g := by simpa [a] using hx v
      refine ⟨x, (σ.mem_congruencePoints_iff_local hb hN x).mpr fun w => ?_, hxv⟩
      by_cases hw : w = v
      · subst w
        rwa [hxv]
      · rw [hx, ite_eq_right (by simpa using hw)]
        exact Subgroup.one_mem _
  refine ⟨himg ▸ (σ.isCompact_isOpen_congruencePoints Λ hfg hspan hN).1.image
    (σ.finiteLocalMap v).continuous, ?_⟩
  let e := (b.baseChange (K v)).equivFun.toLinearMap
  have horder : (localCompletedOrder Λ v : Set (Bv v)) =
      e ⁻¹' Set.pi univ (fun _ => (v.adicCompletionIntegers ℚ : Set (K v))) := by
    ext x
    simpa [e, Basis.equivFun_apply] using mem_localCompletedOrder hb v x
  have hopen : IsOpen (localCompletedOrder Λ v : Set (Bv v)) := by
    rw [horder]
    exact (isOpen_set_pi finite_univ
      (fun _ _ => Valued.isOpen_valuationSubring _)).preimage
        (IsModuleTopology.continuous_of_linearMap e)
  have hne : (N : K v) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ (K v))]
    exact (algebraMap ℚ (K v)).injective.ne (Nat.cast_ne_zero.mpr hN)
  let : ContinuousSMul (K v) (Bv v) := IsModuleTopology.toContinuousSMul (K v) _
  have hscaled : IsOpen ((N : K v) • (localCompletedOrder Λ v : Set (Bv v))) := by
    rw [← preimage_smul_inv₀ hne]
    exact hopen.preimage (continuous_const_smul _)
  let u := (σ.baseChange (K v)).underlyingUnit
  have hu : Continuous (u : σ.Points (K v) → (Bv v)ˣ) :=
    continuous_fst.comp continuous_subtype_val
  have hf : Continuous (fun g : σ.Points (K v) => (u g : Bv v) - 1) :=
    (Units.continuous_val.comp hu).sub continuous_const
  exact (hscaled.preimage hf).inter (hscaled.preimage (hf.comp continuous_inv))

/-- The convergence-normalized finite adelic mass of a positive-level
congruence subgroup is obtained from its local masses. -/
theorem IsCongruenceTamagawaFiniteProduct.exists_hasProd_congruencePoints
    {Λ : Subring B} (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {localHaar : ∀ v : V, Measure (σ.Points (K v))} {factor : V → ℝ≥0}
    {residue : ℝ≥0} {μ : Measure σ.FiniteAdelicPoints}
    (hμ : σ.IsCongruenceTamagawaFiniteProduct Λ localHaar factor residue μ)
    {N : ℕ} (hN : N ≠ 0) :
    ∃ volume : ℝ≥0, HasProd (fun v => factor v * (localHaar v (U v Λ N)).toNNReal) volume ∧
      μ (σ.congruencePoints Λ N) = ((volume / residue : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨b, hb⟩ := exists_order_basis_span Λ hfg hspan
  have hB : {g | ∀ v : V, σ.finiteLocalMap v g ∈ U v Λ N} =
      σ.congruencePoints Λ N := Set.ext fun g => (σ.mem_congruencePoints_iff_local hb hN g).symm
  have hU (v : V) := σ.isCompact_isOpen_localCompletedOrderCongruence Λ hfg hspan hN v
  have heq : ∀ᶠ v : V in cofinite, U v Λ N = U v Λ 1 :=
    (σ.eventually_orderCongruenceSubgroup_eq_one Λ hfg hspan hN).mono
      fun _ h => congrArg SetLike.coe h
  obtain ⟨hc, ho⟩ := σ.isCompact_isOpen_congruencePoints Λ hfg hspan hN
  exact hB ▸ hμ.2.2.2.2.2 (fun v => U v Λ N) hU heq (hB.symm ▸ hc) (hB.symm ▸ ho)

end Langlands.Shimura.AlgebraInvolution
