import Langlands.Global.SimilitudeCongruenceLocal
import Mathlib.GroupTheory.Index

/-! # Finite place factors of similitude congruence indices -/

noncomputable section

open Function Module Set
open scoped TensorProduct BigOperators Classical

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open Global

section Index

/-- In a finite dependent product, the index of the product subgroup is the
product of the component indices. -/
@[to_additive addIndex_pi_fin]
theorem index_pi_fin {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, Group (G i)]
    (J : ∀ i, Subgroup (G i)) :
    (Subgroup.pi univ J).index = ∏ i, (J i).index := by
  simp_rw [Subgroup.index, ← Nat.card_pi]
  refine Nat.card_congr
    ((Quotient.congrRight (fun x y => ?_)).trans
      (Setoid.piQuotientEquiv (fun i => QuotientGroup.leftRel (J i))).symm)
  rw [QuotientGroup.leftRel_pi]

end Index

section Insert

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]

local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "V" => FinitePlace ℚ
local notation "Fᵥ[" v "]" => FiniteCompletion ℚ v
local notation "Bᵥ[" v "]" => (Fᵥ[v] ⊗[ℚ] B)

private def insertFiniteAdeles (s : Finset V) (a : Af) (f : ∀ v : V, Fᵥ[v]) : Af := by
  classical
  refine ⟨fun v => if v ∈ s then f v else a v, ?_⟩
  filter_upwards [s.eventually_cofinite_notMem, a.cofinite_mem_adicCompletionIntegers] with v hv ha
  change (if v ∈ s then f v else a v) ∈ v.adicCompletionIntegers ℚ
  rwa [ite_eq_right hv]

/-- Replace finitely many local components of an adelic tensor. -/
def insertFiniteTensor (s : Finset V) (a : Bf) (f : ∀ v : V, Bᵥ[v]) : Bf :=
  let b := Module.finBasis ℚ B
  (b.baseChange Af).equivFun.symm fun i =>
    insertFiniteAdeles s ((b.baseChange Af).repr a i) fun v => (b.baseChange (Fᵥ[v])).repr (f v) i

theorem changeCoefficients_insertFiniteTensor (s : Finset V) (a : Bf) (f : ∀ v : V, Bᵥ[v])
    (v : V) :
    changeCoefficients (finiteEvaluation v) (insertFiniteTensor s a f) =
      if v ∈ s then f v else changeCoefficients (finiteEvaluation v) a := by
  classical
  let b := Module.finBasis ℚ B
  let c (i : Fin (finrank ℚ B)) :=
    insertFiniteAdeles s ((b.baseChange Af).repr a i) fun w => (b.baseChange (Fᵥ[w])).repr (f w) i
  have h (i : Fin (finrank ℚ B)) : (b.baseChange Af).repr (insertFiniteTensor s a f) i = c i := by
    rw [← Basis.equivFun_apply]
    exact congrFun ((b.baseChange Af).equivFun.apply_symm_apply c) i
  apply (b.baseChange (Fᵥ[v])).repr.injective
  apply Finsupp.ext
  intro i
  rw [repr_changeCoefficients, h]
  change (if v ∈ s then (b.baseChange (Fᵥ[v])).repr (f v) i else
      ((b.baseChange Af).repr a i) v) = _
  split_ifs with hv
  · rfl
  · rw [repr_changeCoefficients]
    rfl

theorem finiteTensor_ext {a b : Bf}
    (h : ∀ v : V, changeCoefficients (finiteEvaluation v) a =
      changeCoefficients (finiteEvaluation v) b) : a = b := by
  let c := Module.finBasis ℚ B
  apply (c.baseChange Af).repr.injective
  apply Finsupp.ext
  intro i
  apply IsDedekindDomain.FiniteAdeleRing.ext ℚ
  intro v
  change finiteEvaluation v ((c.baseChange Af).repr a i) =
    finiteEvaluation v ((c.baseChange Af).repr b i)
  simpa only [repr_changeCoefficients] using
    congrArg (fun x : Bᵥ[v] => (c.baseChange (Fᵥ[v])).repr x i) (h v)

variable (σ : AlgebraInvolution ℚ B)

/-- Local similitudes at finitely many places can be inserted with identity
components at the remaining places. -/
theorem exists_finiteAdelicPoints_insert (s : Finset V) (g : ∀ v : V, σ.Points (Fᵥ[v])) :
    ∃ a : σ.FiniteAdelicPoints, ∀ v : V,
      σ.finiteLocalMap v a = if v ∈ s then g v else 1 := by
  classical
  let x (v : V) := if v ∈ s then g v else 1
  let a := insertFiniteTensor s (1 : Bf) fun v => ((g v).1.1 : Bᵥ[v])
  let b := insertFiniteTensor s (1 : Bf) fun v => (↑((g v).1.1)⁻¹ : Bᵥ[v])
  let c := insertFiniteAdeles s (1 : Af) fun v => ((g v).1.2 : Fᵥ[v])
  let d := insertFiniteAdeles s (1 : Af) fun v => (↑((g v).1.2)⁻¹ : Fᵥ[v])
  have ha (v : V) : changeCoefficients (finiteEvaluation v) a = ((x v).1.1 : Bᵥ[v]) := by
    simp only [a, changeCoefficients_insertFiniteTensor, _root_.map_one, x]
    split_ifs <;> rfl
  have hb (v : V) : changeCoefficients (finiteEvaluation v) b = (↑((x v).1.1)⁻¹ : Bᵥ[v]) := by
    simp only [b, changeCoefficients_insertFiniteTensor, _root_.map_one, x]
    split_ifs <;> rfl
  have hc (v : V) : c v = ((x v).1.2 : Fᵥ[v]) := by
    change (if v ∈ s then ((g v).1.2 : Fᵥ[v]) else (1 : Fᵥ[v])) = _
    dsimp only [x]
    split_ifs <;> rfl
  have hd (v : V) : d v = (↑((x v).1.2)⁻¹ : Fᵥ[v]) := by
    change (if v ∈ s then (↑((g v).1.2)⁻¹ : Fᵥ[v]) else (1 : Fᵥ[v])) = _
    dsimp only [x]
    split_ifs <;> rfl
  let u : Bfˣ := ⟨a, b,
    finiteTensor_ext fun v => by rw [_root_.map_mul, ha, hb, Units.mul_inv, _root_.map_one],
    finiteTensor_ext fun v => by rw [_root_.map_mul, ha, hb, Units.inv_mul, _root_.map_one]⟩
  let t : Afˣ := ⟨c, d,
    IsDedekindDomain.FiniteAdeleRing.ext ℚ fun v => by
      change c v * d v = 1
      rw [hc, hd, Units.mul_inv],
    IsDedekindDomain.FiniteAdeleRing.ext ℚ fun v => by
      change d v * c v = 1
      rw [hc, hd, Units.inv_mul]⟩
  have h : (u, t) ∈ (σ.baseChange Af).similitudes := by
    rw [(σ.baseChange Af).mem_similitudes_iff]
    apply finiteTensor_ext
    intro v
    rw [_root_.map_mul, σ.changeCoefficients_involution, changeCoefficients_scalar]
    change changeCoefficients (finiteEvaluation v) a *
        σ.baseChange (Fᵥ[v]) (changeCoefficients (finiteEvaluation v) a) = algebraMap (Fᵥ[v]) (Bᵥ[v]) (c v)
    rw [ha, hc]
    exact ((σ.baseChange (Fᵥ[v])).mem_similitudes_iff (x v).val).mp (x v).property
  refine ⟨⟨(u, t), h⟩, fun v => ?_⟩
  apply Subtype.ext
  exact Prod.ext (Units.ext (ha v)) (Units.ext (hc v))

/-- The principal congruence subgroup of the finite adelic similitude group. -/
def finiteOrderCongruenceSubgroup (Λ : Subring B) (N : ℕ) : Subgroup σ.FiniteAdelicPoints :=
  (σ.baseChange Af).orderCongruenceSubgroup (finiteAdelicOrder Λ) N

theorem mem_finiteOrderCongruenceSubgroup_iff_local {ι : Type*} [Fintype ι]
    {Λ : Subring B} {b : Basis ι ℚ B}
    (hb : Submodule.span ℤ (Set.range b) = Λ.toAddSubgroup.toIntSubmodule)
    {N : ℕ} (hN : N ≠ 0) (g : σ.FiniteAdelicPoints) :
    g ∈ σ.finiteOrderCongruenceSubgroup Λ N ↔ ∀ v : V,
      σ.finiteLocalMap v g ∈ (σ.baseChange (Fᵥ[v])).orderCongruenceSubgroup
        (localCompletedOrder Λ v) N := by
  have h := Set.ext_iff.mp (σ.congruencePoints_eq_orderCongruenceSubgroup Λ hN) g
  exact h.symm.trans (σ.mem_congruencePoints_iff_local hb hN g)

/-- Local indices multiply to the finite adelic relative index when the orders
have the same completion outside the indicated finite set. -/
theorem finiteOrderCongruenceSubgroup_relIndex {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Λ₁ Λ₂ : Subring B} {b₁ : Basis ι ℚ B} {b₂ : Basis κ ℚ B}
    (hb₁ : Submodule.span ℤ (Set.range b₁) = Λ₁.toAddSubgroup.toIntSubmodule)
    (hb₂ : Submodule.span ℤ (Set.range b₂) = Λ₂.toAddSubgroup.toIntSubmodule)
    (s : Finset V) (hs : ∀ v ∉ s, localCompletedOrder Λ₁ v = localCompletedOrder Λ₂ v)
    {N : ℕ} (hN : N ≠ 0) :
    (σ.finiteOrderCongruenceSubgroup Λ₁ N).relIndex (σ.finiteOrderCongruenceSubgroup Λ₂ N) =
      ∏ v : s, Subgroup.relIndex
        ((σ.baseChange (Fᵥ[v.1])).orderCongruenceSubgroup (localCompletedOrder Λ₁ v.1) N)
        ((σ.baseChange (Fᵥ[v.1])).orderCongruenceSubgroup (localCompletedOrder Λ₂ v.1) N) :=
  by
    let J := σ.finiteOrderCongruenceSubgroup Λ₁ N
    let K := σ.finiteOrderCongruenceSubgroup Λ₂ N
    let Jv (v : V) := (σ.baseChange (Fᵥ[v])).orderCongruenceSubgroup (localCompletedOrder Λ₁ v) N
    let Kv (v : V) := (σ.baseChange (Fᵥ[v])).orderCongruenceSubgroup (localCompletedOrder Λ₂ v) N
    have hJ (g : σ.FiniteAdelicPoints) : g ∈ J ↔ ∀ v, σ.finiteLocalMap v g ∈ Jv v :=
      σ.mem_finiteOrderCongruenceSubgroup_iff_local hb₁ hN g
    have hK (g : σ.FiniteAdelicPoints) : g ∈ K ↔ ∀ v, σ.finiteLocalMap v g ∈ Kv v :=
      σ.mem_finiteOrderCongruenceSubgroup_iff_local hb₂ hN g
    let f : K →* ∀ v : s, Kv v.1 :=
      { toFun := fun g v => ⟨σ.finiteLocalMap v.1 g.1, (hK g.1).mp g.2 v.1⟩
        map_one' := funext fun v => Subtype.ext (_root_.map_one (σ.finiteLocalMap v.1))
        map_mul' := fun x y => funext fun v => Subtype.ext
          (_root_.map_mul (σ.finiteLocalMap v.1) x.1 y.1) }
    have hf : Surjective f := by
      intro x
      let a (v : V) : σ.Points (Fᵥ[v]) := if hv : v ∈ s then (x ⟨v, hv⟩).val else 1
      obtain ⟨g, hg⟩ := σ.exists_finiteAdelicPoints_insert s a
      have hmem : g ∈ K := (hK g).mpr fun v => by
        rw [hg]
        by_cases hv : v ∈ s
        · rw [ite_eq_left hv, show a v = (x ⟨v, hv⟩).val from dite_eq_left hv]
          exact (x ⟨v, hv⟩).property
        · rw [ite_eq_right hv]
          exact (Kv v).one_mem
      refine ⟨⟨g, hmem⟩, funext fun v => Subtype.ext ?_⟩
      change σ.finiteLocalMap v.1 g = (x v).val
      rw [hg, ite_eq_left v.property]
      exact dite_eq_left v.property
    have he : J.subgroupOf K = (Subgroup.pi univ fun v : s => (Jv v.1).subgroupOf (Kv v.1)).comap f := by
      ext g
      change g.1 ∈ J ↔ ∀ v : s, v ∈ univ → σ.finiteLocalMap v.1 g.1 ∈ Jv v.1
      rw [hJ]
      refine ⟨fun h v _ => h v.1, fun h v => ?_⟩
      by_cases hv : v ∈ s
      · exact h ⟨v, hv⟩ (mem_univ _)
      · have hEq : Jv v = Kv v := congrArg (fun Λ => (σ.baseChange (Fᵥ[v])).orderCongruenceSubgroup Λ N)
          (hs v hv)
        rw [hEq]
        exact (hK g.1).mp g.2 v
    change (J.subgroupOf K).index = ∏ v : s, (Jv v.1).relIndex (Kv v.1)
    rw [he, Subgroup.index_comap_of_surjective _ hf, index_pi_fin]
    rfl

end Insert

end Langlands.Shimura.AlgebraInvolution
