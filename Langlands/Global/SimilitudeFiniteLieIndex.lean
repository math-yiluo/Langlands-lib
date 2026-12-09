import Langlands.Global.SimilitudeCongruenceLieLattice
import Langlands.Global.SimilitudeFiniteCongruenceIndex
import Langlands.Global.SimilitudeLocalCongruenceIndex

/-! # Finite place factors of similitude Lie lattice indices -/

noncomputable section

open Function MeasureTheory Module Set
open scoped BigOperators Classical Pointwise TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open Global Global.RationalLattice

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]

local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "V" => FinitePlace ℚ
local notation "Fᵥ[" v "]" => FiniteCompletion ℚ v
local notation "Bᵥ[" v "]" => (Fᵥ[v] ⊗[ℚ] B)

private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf

section LieEquation

omit [Module.Finite ℚ B]

private abbrev scalarSubmodule : Submodule ℚ B := LinearMap.range (Algebra.linearMap ℚ B)

variable {S : Type} [CommRing S] [Algebra ℚ S]

private theorem baseChange_ker_eq {W W' : Type} [AddCommGroup W] [Module ℚ W]
    [AddCommGroup W'] [Module ℚ W'] (f : W →ₗ[ℚ] W') :
    (LinearMap.ker f).baseChange S = LinearMap.ker (f.baseChange S) :=
  (Module.Flat.ker_lTensor_eq S S f).symm

private theorem scalarSubmodule_baseChange :
    (scalarSubmodule (B := B)).baseChange S = LinearMap.range (Algebra.linearMap S (S ⊗[ℚ] B)) := by
  rw [Submodule.baseChange_eq_span]
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    refine ⟨algebraMap ℚ S q, ?_⟩
    change algebraMap S (S ⊗[ℚ] B) (algebraMap ℚ S q) = (1 : S) ⊗ₜ[ℚ] algebraMap ℚ B q
    rw [← IsScalarTower.algebraMap_apply ℚ S (S ⊗[ℚ] B)]
    exact ((Algebra.TensorProduct.includeRight : B →ₐ[ℚ] S ⊗[ℚ] B).commutes q).symm
  · rintro _ ⟨r, rfl⟩
    have h : ((1 : S) ⊗ₜ[ℚ] (1 : B)) ∈ Submodule.span S
        ((scalarSubmodule (B := B)).map (TensorProduct.mk ℚ S B 1) : Set (S ⊗[ℚ] B)) :=
      Submodule.subset_span ⟨1, ⟨1, _root_.map_one (algebraMap ℚ B)⟩, rfl⟩
    change algebraMap S (S ⊗[ℚ] B) r ∈ _
    rw [Algebra.TensorProduct.algebraMap_apply]
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.algebraMap_self,
      RingHom.id_apply] using Submodule.smul_mem _ r h

variable (σ : AlgebraInvolution ℚ B)

private abbrev lieEquation : B →ₗ[ℚ] (B ⧸ scalarSubmodule (B := B)) :=
  (scalarSubmodule (B := B)).mkQ.comp (LinearMap.id + σ.linear)

private theorem lieAlgebra_eq_ker :
    σ.lieAlgebra = LinearMap.ker (lieEquation σ) := by
  ext x
  change (∃ q : ℚ, x + σ x = algebraMap ℚ B q) ↔
    (scalarSubmodule (B := B)).mkQ (x + σ x) = 0
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact ⟨fun ⟨q, h⟩ => ⟨q, h.symm⟩, fun ⟨q, h⟩ => ⟨q, h.symm⟩⟩

private theorem mem_baseChange_lieAlgebra_iff (x : S ⊗[ℚ] B) :
    x ∈ σ.lieAlgebra.baseChange S ↔ ∃ r : S, x + σ.baseChange S x = algebraMap S (S ⊗[ℚ] B) r := by
  rw [σ.lieAlgebra_eq_ker, baseChange_ker_eq, LinearMap.mem_ker, lieEquation, LinearMap.baseChange_comp,
    LinearMap.comp_apply, LinearMap.baseChange_add, LinearMap.baseChange_id, LinearMap.add_apply,
    LinearMap.id_apply]
  change (scalarSubmodule (B := B)).mkQ.baseChange S (x + σ.baseChange S x) = 0 ↔ _
  rw [← LinearMap.mem_ker, ← baseChange_ker_eq, Submodule.ker_mkQ, scalarSubmodule_baseChange]
  exact ⟨fun ⟨r, h⟩ => ⟨r, h.symm⟩, fun ⟨r, h⟩ => ⟨r, h.symm⟩⟩

private theorem lieQuotient_baseChange_eq_zero_iff (x : S ⊗[ℚ] B) :
    σ.lieAlgebra.mkQ.baseChange S x = 0 ↔ x ∈ σ.lieAlgebra.baseChange S := by
  rw [← LinearMap.mem_ker, ← baseChange_ker_eq, Submodule.ker_mkQ]

private theorem mem_baseChange_lieAlgebra_iff_localSimilitudeLieAlgebra (x : S ⊗[ℚ] B) :
    x ∈ σ.lieAlgebra.baseChange S ↔ x ∈ (σ.baseChange S).similitudeLieAlgebra :=
  σ.mem_baseChange_lieAlgebra_iff x

end LieEquation

section Evaluation

omit [Module.Finite ℚ B]

variable {W : Type} [AddCommGroup W] [Module ℚ W]

private abbrev tensorEvaluation (v : V) : Af ⊗[ℚ] W →ₗ[ℚ] Fᵥ[v] ⊗[ℚ] W :=
  TensorProduct.map (finiteEvaluation v).toLinearMap LinearMap.id

private theorem repr_tensorEvaluation {ι : Type*} (b : Basis ι ℚ W) (v : V)
    (x : Af ⊗[ℚ] W) (i : ι) :
    (b.baseChange (Fᵥ[v])).repr (tensorEvaluation v x) i =
      finiteEvaluation v ((b.baseChange Af).repr x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul s w => simp [Algebra.smul_def, AlgHom.commutes]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

private theorem tensor_eq_zero_of_eval_eq_zero [Module.Finite ℚ W] {x : Af ⊗[ℚ] W}
    (h : ∀ v : V, tensorEvaluation v x = 0) : x = 0 := by
  let b := Module.finBasis ℚ W
  apply (b.baseChange Af).repr.injective
  apply Finsupp.ext
  intro i
  apply IsDedekindDomain.FiniteAdeleRing.ext ℚ
  intro v
  change finiteEvaluation v ((b.baseChange Af).repr x i) = _
  rw [← repr_tensorEvaluation b, h]
  simp only [map_zero, Finsupp.zero_apply]
  rfl

private theorem tensorEvaluation_baseChange (f : B →ₗ[ℚ] W) (v : V) (x : Bf) :
    tensorEvaluation v (f.baseChange Af x) =
      f.baseChange (Fᵥ[v]) (changeCoefficients (finiteEvaluation v) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s b => simp [LinearMap.baseChange_tmul]
  | add x y hx hy => simp only [_root_.map_add, hx, hy]

end Evaluation

variable (σ : AlgebraInvolution ℚ B)

/-- The closure, in the finite adelic algebra, of the diagonal congruence Lie lattice. -/
def completedCongruenceLieLattice (Λ : Subring B) (N : ℕ) : AddSubgroup Bf :=
  ((σ.congruenceLieLattice Λ N).toAddSubgroup.map
    (TensorProduct.mk ℚ Af B (1 : Af)).toAddMonoidHom).topologicalClosure

theorem mem_completedCongruenceLieLattice_iff (Λ : Subring B)
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {N : ℕ} (hN : N ≠ 0) (x : Bf) :
    x ∈ σ.completedCongruenceLieLattice Λ N ↔
      x ∈ finiteAdelicClosure (scaledLattice Λ N : Set B) ∧ σ.lieAlgebra.mkQ.baseChange Af x = 0 := by
  let : Submodule.IsLattice ℚ (scaledLattice Λ N) := scaledLattice_isLattice Λ hfg hspan hN
  change x ∈ finiteAdelicClosure (σ.congruenceLieLattice Λ N : Set B) ↔ _
  rw [congruenceLieLattice, finiteAdelicClosure_inf_restrictScalars]
  rfl

theorem mem_completedCongruenceLieLattice_iff_local {ι : Type*} [Fintype ι]
    {Λ : Subring B} {b : Basis ι ℚ B}
    (hb : Submodule.span ℤ (Set.range b) = Λ.toAddSubgroup.toIntSubmodule)
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {N : ℕ} (hN : N ≠ 0) (x : Bf) :
    x ∈ σ.completedCongruenceLieLattice Λ N ↔ ∀ v : V,
      changeCoefficients (finiteEvaluation v) x ∈ (N : Fᵥ[v]) • (localCompletedOrder Λ v : Set _) ∧
      changeCoefficients (finiteEvaluation v) x ∈ (σ.baseChange (Fᵥ[v])).similitudeLieAlgebra := by
  rw [σ.mem_completedCongruenceLieLattice_iff Λ hfg hspan hN,
    mem_scaledLatticeClosure_iff_local hb hN, forall_and]
  refine and_congr_right fun _ => ?_
  simp_rw [← σ.mem_baseChange_lieAlgebra_iff_localSimilitudeLieAlgebra,
    ← σ.lieQuotient_baseChange_eq_zero_iff, ← tensorEvaluation_baseChange]
  exact ⟨fun h v => by rw [h, _root_.map_zero], tensor_eq_zero_of_eval_eq_zero⟩

/-- The relative index of completed Lie lattices is the product of the local
relative indices at the places where the orders differ. -/
theorem completedCongruenceLieLattice_relIndex {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Λ₁ Λ₂ : Subring B} {b₁ : Basis ι ℚ B} {b₂ : Basis κ ℚ B}
    (hb₁ : Submodule.span ℤ (Set.range b₁) = Λ₁.toAddSubgroup.toIntSubmodule)
    (hb₂ : Submodule.span ℤ (Set.range b₂) = Λ₂.toAddSubgroup.toIntSubmodule)
    (hfg₁ : Λ₁.toAddSubgroup.FG) (hspan₁ : Submodule.span ℚ (Λ₁ : Set B) = ⊤)
    (hfg₂ : Λ₂.toAddSubgroup.FG) (hspan₂ : Submodule.span ℚ (Λ₂ : Set B) = ⊤)
    (s : Finset V) (hs : ∀ v ∉ s, localCompletedOrder Λ₁ v = localCompletedOrder Λ₂ v)
    {N : ℕ} (hN : N ≠ 0) :
    (σ.completedCongruenceLieLattice Λ₁ N).relIndex (σ.completedCongruenceLieLattice Λ₂ N) =
      ∏ v : s, AddSubgroup.relIndex
        ((σ.baseChange (Fᵥ[v.1])).orderLieAddSubgroup (localCompletedOrder Λ₁ v.1) (N : Fᵥ[v.1]))
        ((σ.baseChange (Fᵥ[v.1])).orderLieAddSubgroup (localCompletedOrder Λ₂ v.1) (N : Fᵥ[v.1])) := by
  let J := σ.completedCongruenceLieLattice Λ₁ N
  let K := σ.completedCongruenceLieLattice Λ₂ N
  let S₁ (v : V) := (N : Fᵥ[v]) • (localCompletedOrder Λ₁ v : Set Bᵥ[v])
  let S₂ (v : V) := (N : Fᵥ[v]) • (localCompletedOrder Λ₂ v : Set Bᵥ[v])
  let Jv (v : V) := (σ.baseChange (Fᵥ[v])).orderLieAddSubgroup (localCompletedOrder Λ₁ v) (N : Fᵥ[v])
  let Kv (v : V) := (σ.baseChange (Fᵥ[v])).orderLieAddSubgroup (localCompletedOrder Λ₂ v) (N : Fᵥ[v])
  let ev (v : V) := changeCoefficients (A := B) (finiteEvaluation v)
  have hJ (x : Bf) : x ∈ J ↔ ∀ v, ev v x ∈ S₁ v ∧ ev v x ∈ (σ.baseChange (Fᵥ[v])).similitudeLieAlgebra :=
    σ.mem_completedCongruenceLieLattice_iff_local hb₁ hfg₁ hspan₁ hN x
  have hK (x : Bf) : x ∈ K ↔ ∀ v, ev v x ∈ S₂ v ∧ ev v x ∈ (σ.baseChange (Fᵥ[v])).similitudeLieAlgebra :=
    σ.mem_completedCongruenceLieLattice_iff_local hb₂ hfg₂ hspan₂ hN x
  let f : K →+ ∀ v : s, Kv v.1 :=
    { toFun := fun x v => ⟨⟨ev v.1 x.1, ((hK x.1).mp x.2 v.1).2⟩, ((hK x.1).mp x.2 v.1).1⟩
      map_zero' := funext fun v => Subtype.ext (Subtype.ext (_root_.map_zero (ev v.1)))
      map_add' := fun x y => funext fun v => Subtype.ext (Subtype.ext (_root_.map_add (ev v.1) x.1 y.1)) }
  have hf : Surjective f := by
    intro x
    let a (v : V) : Bᵥ[v] := if hv : v ∈ s then ((x ⟨v, hv⟩).val : Bᵥ[v]) else 0
    let y := insertFiniteTensor s (0 : Bf) a
    have he (v : V) : ev v y = a v := by
      change changeCoefficients (finiteEvaluation v) (insertFiniteTensor s (0 : Bf) a) = a v
      rw [changeCoefficients_insertFiniteTensor, _root_.map_zero]
      by_cases hv : v ∈ s
      · exact ite_eq_left hv
      · rw [ite_eq_right hv]
        have hzero : a v = 0 := dite_eq_right hv
        exact hzero.symm
    have hy : y ∈ K := (hK y).mpr fun v => by
      rw [he]
      by_cases hv : v ∈ s
      · rw [show a v = ((x ⟨v, hv⟩).val : Bᵥ[v]) from dite_eq_left hv]
        exact ⟨(x ⟨v, hv⟩).property, (x ⟨v, hv⟩).val.property⟩
      · rw [show a v = 0 from dite_eq_right hv]
        exact ⟨⟨0, (localCompletedOrder Λ₂ v).zero_mem, smul_zero _⟩, (0 : (σ.baseChange (Fᵥ[v])).similitudeLieAlgebra).property⟩
    refine ⟨⟨y, hy⟩, funext fun v => Subtype.ext (Subtype.ext ?_)⟩
    exact (he v.1).trans (dite_eq_left v.property)
  have he : J.addSubgroupOf K = (AddSubgroup.pi univ fun v : s => (Jv v.1).addSubgroupOf (Kv v.1)).comap f := by
    ext x
    change x.1 ∈ J ↔ ∀ v : s, v ∈ univ → ev v.1 x.1 ∈ S₁ v.1
    rw [hJ]
    refine ⟨fun h v _ => (h v.1).1, fun h v => ⟨?_, ((hK x.1).mp x.2 v).2⟩⟩
    by_cases hv : v ∈ s
    · exact h ⟨v, hv⟩ (mem_univ _)
    · have hEq : S₁ v = S₂ v :=
        congrArg (fun Λ : Subring Bᵥ[v] => (N : Fᵥ[v]) • (Λ : Set Bᵥ[v])) (hs v hv)
      rw [hEq]
      exact ((hK x.1).mp x.2 v).1
  change (J.addSubgroupOf K).index = ∏ v : s, (Jv v.1).relIndex (Kv v.1)
  rw [he, AddSubgroup.index_comap_of_surjective _ hf, addIndex_pi_fin]
  rfl

section Diagonal

variable {ι : Type*} [Fintype ι] {Λ : Subring B} {b : Basis ι ℚ B}

theorem isOpen_finiteAdelicOrder
    (hb : Submodule.span ℤ (Set.range b) = Λ.toAddSubgroup.toIntSubmodule) :
    IsOpen (finiteAdelicOrder Λ : Set Bf) := by
  let e := (b.baseChange Af).equivFun
  have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hset : (finiteAdelicOrder Λ : Set Bf) =
      ⋂ i, (fun x => e x i) ⁻¹' (integralFiniteAdeles ℚ : Set Af) := by
    ext x
    simp only [SetLike.mem_coe, mem_finiteAdelicOrder hb, Set.mem_iInter, Set.mem_preimage,
      e, Basis.equivFun_apply]
  rw [hset]
  exact isOpen_iInter_of_finite fun i => (isOpen_integralFiniteAdeles ℚ).preimage
    ((continuous_apply i).comp he)

omit [Module.Finite ℚ B] in
private theorem adelic_natCast_smul_set (N : ℕ) (s : Set Bf) : (N : Af) • s = (N : ℚ) • s := by
  ext x
  simp only [Set.mem_smul_set, Nat.cast_smul_eq_nsmul]

theorem isOpen_finiteAdelicClosure_scaledLattice
    (hb : Submodule.span ℤ (Set.range b) = Λ.toAddSubgroup.toIntSubmodule)
    {N : ℕ} (hN : N ≠ 0) : IsOpen (finiteAdelicClosure (scaledLattice Λ N : Set B)) := by
  have hNF : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [finiteAdelicClosure_scaledLattice Λ hN, adelic_natCast_smul_set, ← preimage_smul_inv₀ hNF]
  let : ContinuousSMul Af Bf := IsModuleTopology.toContinuousSMul Af Bf
  have hc : Continuous (fun x : Bf => (N : ℚ)⁻¹ • x) := by
    simpa only [IsScalarTower.algebraMap_smul] using
      (continuous_const_smul (algebraMap ℚ Af (N : ℚ)⁻¹) : Continuous (fun x : Bf =>
        algebraMap ℚ Af (N : ℚ)⁻¹ • x))
  exact (isOpen_finiteAdelicOrder hb).preimage hc

private theorem diagonal_mem_scaledLatticeClosure_iff
    (hb : Submodule.span ℤ (Set.range b) = Λ.toAddSubgroup.toIntSubmodule)
    {N : ℕ} (hN : N ≠ 0) (x : B) :
    (1 : Af) ⊗ₜ[ℚ] x ∈ finiteAdelicClosure (scaledLattice Λ N : Set B) ↔ x ∈ scaledLattice Λ N := by
  have hOrd (y : B) : (1 : Af) ⊗ₜ[ℚ] y ∈ finiteAdelicOrder Λ ↔ y ∈ Λ := by
    change (1 : Af) ⊗ₜ[ℚ] y ∈ finiteAdelicClosure (Λ : Set B) ↔ y ∈ Λ
    rw [← show (Λ.toAddSubgroup.toIntSubmodule : Set B) = (Λ : Set B) from rfl, ← hb,
      finiteAdelicClosure, closure_intSpan_diagonal, diagonal_mem_adelicIntegralSpan_iff, hb]
    rfl
  have hscale : (scaledLattice Λ N : Set B) = (N : ℚ) • (Λ : Set B) := by
    ext y
    change (∃ z, z ∈ Λ ∧ (N : ℤ) • z = y) ↔ y ∈ (N : ℚ) • (Λ : Set B)
    simp only [Set.mem_smul_set, Nat.cast_smul_eq_nsmul]
    rfl
  have hNF : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [finiteAdelicClosure_scaledLattice Λ hN, adelic_natCast_smul_set, ← preimage_smul_inv₀ hNF]
  change (N : ℚ)⁻¹ • (TensorProduct.mk ℚ Af B (1 : Af) x) ∈ finiteAdelicOrder Λ ↔
    x ∈ (scaledLattice Λ N : Set B)
  rw [← (TensorProduct.mk ℚ Af B (1 : Af)).map_smul, hscale, ← preimage_smul_inv₀ hNF]
  exact hOrd ((N : ℚ)⁻¹ • x)

end Diagonal

/-- Completing two nested congruence Lie lattices preserves their relative index. -/
theorem congruenceLieLatticeInLie_relIndex_eq_completed {ι : Type*} [Fintype ι]
    {Λ₁ Λ₂ : Subring B} {b₁ : Basis ι ℚ B}
    (hb₁ : Submodule.span ℤ (Set.range b₁) = Λ₁.toAddSubgroup.toIntSubmodule)
    (hΛ : Λ₁ ≤ Λ₂)
    (hfg₁ : Λ₁.toAddSubgroup.FG) (hspan₁ : Submodule.span ℚ (Λ₁ : Set B) = ⊤)
    (hfg₂ : Λ₂.toAddSubgroup.FG) (hspan₂ : Submodule.span ℚ (Λ₂ : Set B) = ⊤)
    {N : ℕ} (hN : N ≠ 0) :
    (σ.congruenceLieLatticeInLie Λ₁ N).toAddSubgroup.relIndex
        (σ.congruenceLieLatticeInLie Λ₂ N).toAddSubgroup =
      (σ.completedCongruenceLieLattice Λ₁ N).relIndex (σ.completedCongruenceLieLattice Λ₂ N) := by
  let J := (σ.congruenceLieLatticeInLie Λ₁ N).toAddSubgroup
  let K := (σ.congruenceLieLatticeInLie Λ₂ N).toAddSubgroup
  let Jf := σ.completedCongruenceLieLattice Λ₁ N
  let Kf := σ.completedCongruenceLieLattice Λ₂ N
  let d : σ.lieAlgebra →+ Bf :=
    ((TensorProduct.mk ℚ Af B (1 : Af)).comp σ.lieAlgebra.subtype).toAddMonoidHom
  have hJ : Jf.comap d = J := by
    ext x
    change (1 : Af) ⊗ₜ[ℚ] (x : B) ∈ Jf ↔ (x : B) ∈ scaledLattice Λ₁ N
    rw [σ.mem_completedCongruenceLieLattice_iff Λ₁ hfg₁ hspan₁ hN,
      diagonal_mem_scaledLatticeClosure_iff hb₁ hN]
    exact and_iff_left ((σ.lieQuotient_baseChange_eq_zero_iff _).mpr
      (σ.lieAlgebra.tmul_mem_baseChange_of_mem (1 : Af) x.property))
  have hK : (K.map d).topologicalClosure = Kf := by
    have hIm : (K.map d : Set Bf) =
        (fun x : B => (1 : Af) ⊗ₜ[ℚ] x) '' (σ.congruenceLieLattice Λ₂ N : Set B) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.val, ⟨hy, y.property⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hLie⟩, rfl⟩
        exact ⟨⟨y, hLie⟩, hy, rfl⟩
    apply SetLike.coe_injective
    change closure (K.map d : Set Bf) = finiteAdelicClosure (σ.congruenceLieLattice Λ₂ N : Set B)
    rw [hIm]
    rfl
  have hKK : K.map d ≤ Kf := hK ▸ AddSubgroup.le_topologicalClosure (K.map d)
  have hJK : Jf ≤ Kf := AddSubgroup.topologicalClosure_mono <| AddSubgroup.map_mono <| by
    intro x hx
    change x ∈ scaledLattice Λ₂ N ∧ x ∈ σ.lieAlgebra
    exact ⟨Submodule.map_mono (fun _ hx' => hΛ hx') hx.1, hx.2⟩
  have hs : K.map d ⊔ Jf = Kf := by
    refine le_antisymm (sup_le hKK hJK) fun x hx => ?_
    let U := (fun y : Bf => x - y) ⁻¹' finiteAdelicClosure (scaledLattice Λ₁ N : Set B)
    have ho : IsOpen U := (isOpen_finiteAdelicClosure_scaledLattice hb₁ hN).preimage
      (continuous_const.sub continuous_id)
    have hm : x ∈ U := by
      change x - x ∈ finiteAdelicClosure (scaledLattice Λ₁ N : Set B)
      rw [sub_self, finiteAdelicClosure_scaledLattice Λ₁ hN]
      exact ⟨0, (finiteAdelicOrder Λ₁).zero_mem, smul_zero _⟩
    have hx' : x ∈ closure (K.map d : Set Bf) := by
      change x ∈ (K.map d).topologicalClosure
      rwa [hK]
    obtain ⟨y, hyU, hy⟩ := (mem_closure_iff_nhds.mp hx') U (ho.mem_nhds hm)
    have hz : x - y ∈ Jf := by
      rw [σ.mem_completedCongruenceLieLattice_iff Λ₁ hfg₁ hspan₁ hN]
      refine ⟨hyU, ?_⟩
      have hxLie := ((σ.mem_completedCongruenceLieLattice_iff Λ₂ hfg₂ hspan₂ hN x).mp hx).2
      have hyLie := ((σ.mem_completedCongruenceLieLattice_iff Λ₂ hfg₂ hspan₂ hN y).mp (hKK hy)).2
      rw [map_sub, hxLie, hyLie, sub_self]
    exact AddSubgroup.mem_sup.mpr ⟨y, hy, x - y, hz, by abel⟩
  change J.relIndex K = Jf.relIndex Kf
  rw [← hJ, AddSubgroup.relIndex_comap, ← hs, AddSubgroup.relIndex_sup_right]

end Langlands.Shimura.AlgebraInvolution
