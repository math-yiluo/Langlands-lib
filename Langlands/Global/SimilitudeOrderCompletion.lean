import Langlands.Global.FiniteAdelicLatticeClosure
import Langlands.Global.IntegralFiniteAdelePadicProduct
import Langlands.Global.UnitarySimilitudeInnerTwistCovolumeStatement

/-! # Completed orders in a rational algebra -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open Global Module RationalLattice

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]

local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B

private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf

/-- The finite adelic closure of a rational order, viewed as a subring. -/
def finiteAdelicOrder (Λ : Subring B) : Subring Bf :=
  (Λ.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] Bf).toRingHom).topologicalClosure

@[simp] theorem coe_finiteAdelicOrder (Λ : Subring B) :
    (finiteAdelicOrder Λ : Set Bf) = finiteAdelicClosure (Λ : Set B) := rfl

/-- The image of the completed order in the tensor algebra at a finite place. -/
def localCompletedOrder (Λ : Subring B) (v : FinitePlace ℚ) :
    Subring (FiniteCompletion ℚ v ⊗[ℚ] B) :=
  (finiteAdelicOrder Λ).map (changeCoefficients (A := B) (finiteEvaluation v)).toRingHom

omit [Module.Finite ℚ B] in
theorem exists_order_basis_span (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG)
    (hspan : Submodule.span ℚ (Λ : Set B) = ⊤) :
    ∃ b : Basis (Fin (Module.finrank ℤ Λ.toAddSubgroup.toIntSubmodule)) ℚ B,
      Submodule.span ℤ (Set.range b) = Λ.toAddSubgroup.toIntSubmodule := by
  let L := Λ.toAddSubgroup.toIntSubmodule
  let : Submodule.IsLattice ℚ L := ⟨(Submodule.fg_iff_addSubgroup_fg L).mpr hfg, hspan⟩
  let b := Module.finBasis ℤ L
  refine ⟨b.extendOfIsLattice ℚ, ?_⟩
  have hr : Set.range (b.extendOfIsLattice ℚ) = Set.range (L.subtype ∘ b) := by
    congr 1
    funext i
    exact Basis.extendOfIsLattice_apply ℚ b i
  rw [hr, Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]

variable {ι : Type*} [Fintype ι] {Λ : Subring B} {b : Basis ι ℚ B}

theorem mem_finiteAdelicOrder (h : Submodule.span ℤ (Set.range b) =
    Λ.toAddSubgroup.toIntSubmodule) (x : Bf) :
    x ∈ finiteAdelicOrder Λ ↔ ∀ i, (b.baseChange Af).repr x i ∈ integralFiniteAdeles ℚ := by
  change x ∈ (finiteAdelicOrder Λ : Set Bf) ↔ _
  rw [coe_finiteAdelicOrder, ← show (Λ.toAddSubgroup.toIntSubmodule : Set B) = (Λ : Set B) from rfl,
    ← h, finiteAdelicClosure, closure_intSpan_diagonal, adelicIntegralSpan_basis]
  simp only [Set.mem_ofPred_eq, Basis.equivFun_apply]

omit [Module.Finite ℚ B] [Fintype ι] in
theorem repr_changeCoefficients {S T : Type*} [CommRing S] [Algebra ℚ S]
    [CommRing T] [Algebra ℚ T] (f : S →ₐ[ℚ] T) (x : S ⊗[ℚ] B) (i : ι) :
    (b.baseChange T).repr (changeCoefficients f x) i = f ((b.baseChange S).repr x i) :=
  Langlands.ReducedNorm.coordinates_naturality b f x i

theorem mem_localCompletedOrder (h : Submodule.span ℤ (Set.range b) =
    Λ.toAddSubgroup.toIntSubmodule) (v : FinitePlace ℚ) (y : FiniteCompletion ℚ v ⊗[ℚ] B) :
    y ∈ localCompletedOrder Λ v ↔
      ∀ i, (b.baseChange (FiniteCompletion ℚ v)).repr y i ∈ v.adicCompletionIntegers ℚ := by
  classical
  let f := finiteEvaluation v
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    change (b.baseChange _).repr (changeCoefficients f x) i ∈ _
    rw [repr_changeCoefficients]
    exact (mem_integralFiniteAdeles ℚ _).mp ((mem_finiteAdelicOrder h x).mp hx i) v
  · intro hy
    let c (i : ι) : ∀ w : FinitePlace ℚ, w.adicCompletionIntegers ℚ :=
      Function.update (fun _ => 0) v ⟨(b.baseChange _).repr y i, hy i⟩
    let a (i : ι) := integralFiniteAdelesProductEquiv ℚ (c i)
    let x := (b.baseChange Af).equivFun.symm fun i => (a i : Af)
    have hx (i : ι) : (b.baseChange Af).repr x i = a i := by
      rw [← Basis.equivFun_apply]
      exact congrFun ((b.baseChange Af).equivFun.apply_symm_apply _) i
    refine ⟨x, (mem_finiteAdelicOrder h x).mpr fun i => ?_, ?_⟩
    · rw [hx]
      exact (a i).property
    · change changeCoefficients f x = y
      apply (b.baseChange (FiniteCompletion ℚ v)).repr.injective
      apply Finsupp.ext
      intro i
      rw [repr_changeCoefficients, hx]
      change (a i : Af) v = _
      simp [a, c]

theorem mem_finiteAdelicOrder_iff_local (h : Submodule.span ℤ (Set.range b) =
    Λ.toAddSubgroup.toIntSubmodule) (x : Bf) :
    x ∈ finiteAdelicOrder Λ ↔ ∀ v : FinitePlace ℚ,
      changeCoefficients (finiteEvaluation v) x ∈ localCompletedOrder Λ v := by
  simp only [mem_finiteAdelicOrder h, mem_localCompletedOrder h, repr_changeCoefficients,
    mem_integralFiniteAdeles]
  exact forall_comm

end Langlands.Shimura.AlgebraInvolution
