import Langlands.Global.LocalLatticeTraceHaar
import Langlands.Global.SimilitudeFiniteLieHaar
import Langlands.Global.SimilitudeLieBaseChange

/-! # Local additive Haar on the similitude Lie algebra -/

noncomputable section

open Function MeasureTheory Module Set
open scoped ENNReal Pointwise TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Global Langlands.Global.RationalLattice

local notation "Af" => FiniteAdeles ℚ
local notation "V" => FinitePlace ℚ
local notation "K" v:max => FiniteCompletion ℚ v

section Evaluation

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

private abbrev tensorEvaluation (v : V) : Af ⊗[ℚ] W →ₗ[ℚ] K v ⊗[ℚ] W :=
  TensorProduct.map (finiteEvaluation v).toLinearMap LinearMap.id

private theorem repr_tensorEvaluation {ι : Type*} (b : Basis ι ℚ W) (v : V)
    (x : Af ⊗[ℚ] W) (i : ι) :
    (b.baseChange (K v)).repr (tensorEvaluation v x) i =
      finiteEvaluation v ((b.baseChange Af).repr x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul a w => simp [Algebra.smul_def]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

private local instance : TopologicalSpace (Af ⊗[ℚ] W) := moduleTopology Af _

private theorem mem_completedIntegralLattice_iff_evaluation [Module.Finite ℚ W]
    {L : Submodule ℤ W} [Submodule.IsLattice ℚ L] {ι : Type*} [Fintype ι] (b : Basis ι ℤ L)
    (x : Af ⊗[ℚ] W) :
    x ∈ completedIntegralLattice L ↔ ∀ v : V,
      tensorEvaluation v x ∈ localCoordinateLattice v ((b.extendOfIsLattice ℚ).baseChange (K v)) := by
  change x ∈ (completedIntegralLattice L : Set (Af ⊗[ℚ] W)) ↔ _
  rw [completedIntegralLattice_eq_adelicIntegralSpan L b, adelicIntegralSpan_basis]
  simp only [localCoordinateLattice, mem_ofPred_eq, Basis.equivFun_apply,
    repr_tensorEvaluation, mem_integralFiniteAdeles]
  exact forall_comm

private theorem exists_tensor_supported_at {ι : Type*} [Fintype ι] (b : Basis ι ℚ W)
    (v : V) (y : K v ⊗[ℚ] W) :
    ∃ x : Af ⊗[ℚ] W, tensorEvaluation v x = y ∧
      ∀ w : V, w ≠ v → tensorEvaluation w x = 0 := by
  classical
  let a (i : ι) : Af := RestrictedProduct.single (fun w : V => w.adicCompletionIntegers ℚ)
    v ((b.baseChange (K v)).repr y i)
  let x := (b.baseChange Af).equivFun.symm a
  have hx (i : ι) : (b.baseChange Af).repr x i = a i := by
    rw [← Basis.equivFun_apply]
    exact congrFun ((b.baseChange Af).equivFun.apply_symm_apply a) i
  refine ⟨x, ?_, ?_⟩
  · apply (b.baseChange (K v)).repr.injective
    apply Finsupp.ext
    intro i
    rw [repr_tensorEvaluation, hx]
    change (a i) v = _
    exact RestrictedProduct.single_eq_same (fun w : V => w.adicCompletionIntegers ℚ) _ _
  · intro w hw
    apply (b.baseChange (K w)).repr.injective
    apply Finsupp.ext
    intro i
    rw [repr_tensorEvaluation, hx, map_zero, Finsupp.zero_apply]
    change (a i) w = 0
    exact RestrictedProduct.single_eq_of_ne (fun w : V => w.adicCompletionIntegers ℚ) _ hw

end Evaluation

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)

local notation "Bv" v:max => (K v ⊗[ℚ] B)
local notation "LieTensor" v:max => (K v ⊗[ℚ] σ.lieAlgebra)
local notation "LieLocal" v:max =>
  AlgebraInvolution.similitudeLieAlgebra (AlgebraInvolution.baseChange σ (K v))
local notation "LieFinite" => (Af ⊗[ℚ] σ.lieAlgebra)

private local instance (v : V) : TopologicalSpace (Bv v) := moduleTopology (K v) _
private local instance (v : V) : TopologicalSpace (LieTensor v) := moduleTopology (K v) _
private local instance : TopologicalSpace LieFinite := moduleTopology Af _

omit [Module.Finite ℚ B] in
private theorem changeCoefficients_lieSubtype (v : V) (x : LieFinite) :
    changeCoefficients (finiteEvaluation v) (σ.lieAlgebra.subtype.baseChange Af x) =
      (σ.lieBaseChangeEquiv (K v) (tensorEvaluation v x) : Bv v) := by
  rw [lieBaseChangeEquiv_val]
  induction x using TensorProduct.inductionOn with
  | tmul a w => simp [LinearMap.baseChange_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- In the scalar-extension equivalence, the local order Lie lattice is the
coordinate lattice in a base-changed integral congruence Lie basis. -/
theorem preimage_localOrderLieLattice_eq (v : V) (Λ : Subring B)
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {N : ℕ} (hN : N ≠ 0) {ι : Type*} [Fintype ι]
    (b : Basis ι ℤ (σ.congruenceLieLatticeInLie Λ N)) :
    letI := σ.congruenceLieLatticeInLie_isLattice Λ hfg hspan hN
    (σ.lieBaseChangeEquiv (K v) : LieTensor v → LieLocal v) ⁻¹'
      (σ.baseChange (K v)).orderLieAddSubgroup (localCompletedOrder Λ v) (N : K v) =
      localCoordinateLattice v ((b.extendOfIsLattice ℚ).baseChange (K v)) := by
  classical
  let L := σ.congruenceLieLatticeInLie Λ N
  let : Submodule.IsLattice ℚ L := σ.congruenceLieLatticeInLie_isLattice Λ hfg hspan hN
  let c := b.extendOfIsLattice ℚ
  let C (w : V) := localCoordinateLattice w (c.baseChange (K w))
  let T (w : V) := (σ.lieBaseChangeEquiv (K w) : LieTensor w → LieLocal w) ⁻¹'
    (σ.baseChange (K w)).orderLieAddSubgroup (localCompletedOrder Λ w) (N : K w)
  obtain ⟨a, ha⟩ := exists_order_basis_span Λ hfg hspan
  have hcriterion (x : LieFinite) :
      (∀ w : V, tensorEvaluation w x ∈ T w) ↔ (∀ w : V, tensorEvaluation w x ∈ C w) := by
    rw [← mem_completedIntegralLattice_iff_evaluation b x]
    have hmem : σ.lieAlgebra.subtype.baseChange Af x ∈ σ.completedCongruenceLieLattice Λ N ↔
        x ∈ completedIntegralLattice L := by
      change σ.lieAlgebra.subtype.baseChange Af x ∈ (σ.completedCongruenceLieLattice Λ N : Set _) ↔ _
      rw [← σ.image_completedIntegralLattice_eq_completedCongruenceLieLattice Λ hfg hspan hN]
      refine ⟨fun ⟨z, hz, he⟩ => ?_, fun hx => ⟨x, hx, rfl⟩⟩
      have hzx : z = x := (σ.lieBaseChangeEquiv Af).injective (Subtype.ext he)
      exact hzx ▸ hz
    rw [← hmem, σ.mem_completedCongruenceLieLattice_iff_local ha hfg hspan hN]
    simp only [σ.changeCoefficients_lieSubtype]
    exact ⟨fun h w => ⟨h w, Subtype.prop _⟩, fun h w => (h w).1⟩
  change T v = C v
  ext y
  obtain ⟨x, hx, hx0⟩ := exists_tensor_supported_at c v y
  have htest (U : ∀ w : V, Set (LieTensor w)) (h0 : ∀ w, 0 ∈ U w) :
      (∀ w : V, tensorEvaluation w x ∈ U w) ↔ y ∈ U v := by
    refine ⟨fun h => hx ▸ h v, fun h w => ?_⟩
    by_cases hw : w = v
    · subst w
      exact hx.symm ▸ h
    · rw [hx0 w hw]
      exact h0 w
  have hT (w : V) : 0 ∈ T w := by
    change ((σ.lieBaseChangeEquiv (K w) 0 : LieLocal w) : Bv w) ∈ (N : K w) •
      (localCompletedOrder Λ w : Set _)
    rw [map_zero]
    exact ⟨0, (localCompletedOrder Λ w).zero_mem, smul_zero _⟩
  have hC (w : V) : 0 ∈ C w := by
    intro i
    rw [map_zero, Finsupp.zero_apply]
    exact zero_mem _
  exact (htest T hT).symm.trans ((hcriterion x).trans (htest C hC))

section Haar

private local instance (v : V) : MeasurableSpace (LieTensor v) := borel _
private local instance (v : V) : BorelSpace (LieTensor v) := ⟨rfl⟩
private local instance (v : V) : MeasurableSpace (LieLocal v) := borel _
private local instance (v : V) : BorelSpace (LieLocal v) := ⟨rfl⟩
attribute [local instance] finiteLieBorel

/-- Scalar extension identifies the local tensor Lie algebra with the topological
Lie algebra of the local similitude group. -/
def localLieBaseChangeEquiv (v : V) : LieTensor v ≃L[K v] LieLocal v := by
  letI : NontriviallyNormedField (K v) := completionNormedField v
  letI : IsTopologicalAddGroup (Bv v) := IsModuleTopology.isTopologicalAddGroup (K v) _
  letI : IsTopologicalAddGroup (LieTensor v) := IsModuleTopology.isTopologicalAddGroup (K v) _
  letI : IsTopologicalAddGroup (LieLocal v) :=
    isTopologicalAddGroup_induced (σ.baseChange (K v)).similitudeLieAlgebra.subtype
  let b := (finBasis ℚ σ.lieAlgebra).baseChange (K v)
  letI : T2Space (LieTensor v) := T2Space.of_injective_continuous b.equivFun.injective
    (IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap)
  letI : T2Space (Bv v) := ((coordinateEquiv (K v) (finBasis ℚ B)).toHomeomorph.isEmbedding).t2Space
  exact (σ.lieBaseChangeEquiv (K v)).toContinuousLinearEquiv

/-- The local additive Haar whose pullback has the Gram normalization for the
scalar extension of the rational regular trace form. -/
def HasLocalLieTraceNormalization (v : V) (μ : Measure (LieLocal v)) : Prop :=
  μ.IsAddHaarMeasure ∧
    HasLocalGramHaarNormalization v (σ.lieAlgebraTraceForm.baseChange (K v))
      (μ.map (σ.localLieBaseChangeEquiv v).symm)

/-- The regular trace pairing of a simple rational algebra determines local
additive Haar normalizations at every finite place. -/
theorem exists_hasLocalLieTraceNormalization [IsSimpleRing B] (v : V) :
    ∃ μ : Measure (LieLocal v), σ.HasLocalLieTraceNormalization v μ := by
  obtain ⟨μ, hμ, hnorm⟩ := exists_addHaar_baseChange_localGramNormalization v
    σ.lieAlgebraTraceForm σ.lieAlgebraTraceForm_nondegenerate
  let : μ.IsAddHaarMeasure := hμ
  let : IsTopologicalAddGroup (Bv v) := IsModuleTopology.isTopologicalAddGroup (K v) _
  let : IsTopologicalAddGroup (LieTensor v) := IsModuleTopology.isTopologicalAddGroup (K v) _
  let : IsTopologicalAddGroup (LieLocal v) :=
    isTopologicalAddGroup_induced (σ.baseChange (K v)).similitudeLieAlgebra.subtype
  let e := σ.localLieBaseChangeEquiv v
  have hmap : (μ.map e).map e.symm = μ := e.toHomeomorph.toMeasurableEquiv.map_symm_map
  exact ⟨μ.map e, e.isAddHaarMeasure_map μ, hmap.symm ▸ hnorm⟩

/-- In the regular trace normalization the finite adelic congruence Lie lattice
has mass equal to the product of the actual local order Lie lattice masses. -/
theorem measure_completedCongruenceLieLattice_eq_finprod_local [IsSimpleRing B]
    (η : Measure LieFinite) (hη : σ.HasFiniteLieTraceNormalization η)
    (μ : ∀ v : V, Measure (LieLocal v)) (hμ : ∀ v, σ.HasLocalLieTraceNormalization v (μ v))
    (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {N : ℕ} (hN : N ≠ 0) :
    η (completedIntegralLattice (σ.congruenceLieLatticeInLie Λ N)) =
      ∏ᶠ v : V, μ v ((σ.baseChange (K v)).orderLieAddSubgroup (localCompletedOrder Λ v) (N : K v)) := by
  let L := σ.congruenceLieLatticeInLie Λ N
  let : Submodule.IsLattice ℚ L := σ.congruenceLieLatticeInLie_isLattice Λ hfg hspan hN
  let b := finBasis ℤ L
  rw [measure_completedIntegralLattice_eq_finprod_local σ.lieAlgebraTraceForm
    σ.lieAlgebraTraceForm_nondegenerate b η (hη.2 L b)
    (fun v => (μ v).map (σ.localLieBaseChangeEquiv v).symm) (fun v => (hμ v).2)]
  congr 1
  funext v
  rw [← σ.preimage_localOrderLieLattice_eq v Λ hfg hspan hN b]
  let e := σ.localLieBaseChangeEquiv v
  let S : Set (LieLocal v) :=
    (σ.baseChange (K v)).orderLieAddSubgroup (localCompletedOrder Λ v) (N : K v)
  change (μ v).map e.symm (e ⁻¹' S) = μ v S
  calc
    _ = μ v (e.symm ⁻¹' (e ⁻¹' S)) := e.symm.toHomeomorph.toMeasurableEquiv.map_apply _
    _ = _ := by
      congr 1
      ext x
      simp

end Haar

end Langlands.Shimura.AlgebraInvolution
