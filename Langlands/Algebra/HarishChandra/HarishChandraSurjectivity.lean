import Langlands.Algebra.HarishChandra.CartanProjectionLeading
import Langlands.Algebra.HarishChandra.HarishChandraMap
import Langlands.Algebra.HarishChandra.HarishChandraIsomorphismReductionStatement

/-! # Harish-Chandra surjectivity from homogeneous Chevalley restriction -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Algebra.HarishChandra

open Langlands.Algebra.SymmetricGrading Langlands.Algebra.UniversalEnveloping

universe v

private def orderedProd {V A : Type*} [Monoid A] (f : V → A) {d : ℕ} (a : Fin d → V) : A :=
  (List.ofFn fun i => f (a i)).prod

private theorem orderedProd_succ {V A : Type*} [Monoid A] (f : V → A)
    {d : ℕ} (a : Fin (d + 1) → V) :
    orderedProd f a = f (a 0) * orderedProd f (Fin.tail a) := by
  simp only [orderedProd, List.ofFn_succ, List.prod_cons, Fin.tail]

private theorem leibniz_orderedProd {V A : Type*} [Ring A] [Algebra ℂ A]
    (f : V → A) (D : A →ₗ[ℂ] A) (b : V → V) (hone : D 1 = 0)
    (hmul : ∀ u v, D (u * v) = D u * v + u * D v)
    (hgen : ∀ u, D (f u) = f (b u))
    {d : ℕ} (a : Fin d → V) :
    D (orderedProd f a) = ∑ i, orderedProd f (Function.update a i (b (a i))) := by
  induction d with
  | zero => simp [orderedProd, hone]
  | succ d ih =>
    rw [orderedProd_succ, hmul, hgen, ih, Fin.sum_univ_succ, orderedProd_succ]
    simp only [Function.update_self, Fin.tail_update_zero, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [orderedProd_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm, Fin.tail_update_succ]
    rfl

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L]

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "Z" => Subalgebra.center ℂ U
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

private theorem symmetrize_orderedProd {d : ℕ} (a : Fin d → L) :
    symmetricAlgebraSymmetrize ℂ L (orderedProd (SymmetricAlgebra.ι ℂ L) a) =
      symmetricWord ℂ L d a := by
  rw [← tensorSymmetrize_tprod]
  rw [← symmetricAlgebraSymmetrize_algHom]
  simp only [orderedProd, TensorAlgebra.tprod_apply, map_list_prod, List.map_ofFn,
    Function.comp_def]
  rfl

private theorem commutatorMap_orderedWord (x : L) {d : ℕ} (a : Fin d → L) :
    commutatorMap x (orderedWord ℂ L d a) =
      ∑ i, orderedWord ℂ L d (Function.update a i ⁅x, a i⁆) := by
  simp only [orderedWord_apply, word, List.map_ofFn, Function.comp_def]
  exact leibniz_orderedProd ι (commutatorMap x) (fun y => ⁅x, y⁆)
    (by simp [commutatorMap_apply]) (commutatorMap_mul x) (commutatorMap_ι x) a

private theorem commutatorMap_symmetricWord (x : L) {d : ℕ} (a : Fin d → L) :
    commutatorMap x (symmetricWord ℂ L d a) =
      ∑ i, symmetricWord ℂ L d (Function.update a i ⁅x, a i⁆) := by
  simp only [symmetricWord_apply, map_smul, map_sum, commutatorMap_orderedWord,
    ← Finset.smul_sum]
  congr 1
  calc
    _ = ∑ e : Equiv.Perm (Fin d), ∑ i : Fin d,
        orderedWord ℂ L d (Function.update a i ⁅x, a i⁆ ∘ e) := by
      apply Finset.sum_congr rfl
      intro e _
      refine Fintype.sum_equiv e _ _ fun i => ?_
      rw [Function.update_comp_eq_of_injective a e.injective i]
      rfl
    _ = _ := Finset.sum_comm

private theorem symmetrize_inducedAd (x : L) {d : ℕ} {p : SymmetricAlgebra ℂ L}
    (hp : p ∈ homogeneousSpan ℂ L d) :
    symmetricAlgebraSymmetrize ℂ L (SymmetricDerivation.induced (LieAlgebra.ad ℂ L x) p) =
      commutatorMap x (symmetricAlgebraSymmetrize ℂ L p) := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨l, _, rfl⟩ := hp
    let a := l.get
    have ha : (l.map (SymmetricAlgebra.ι ℂ L)).prod =
        orderedProd (SymmetricAlgebra.ι ℂ L) a := by
      simp only [a, orderedProd, List.ofFn_comp', List.ofFn_get]
    let D := SymmetricDerivation.induced (LieAlgebra.ad ℂ L x)
    have hmul (u v : SymmetricAlgebra ℂ L) :
        D (u * v) = D u * v + u * D v := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm v, add_comm]
    have hprod := leibniz_orderedProd (SymmetricAlgebra.ι ℂ L) D.toLinearMap
      (fun y => ⁅x, y⁆) (D.map_one_eq_zero) hmul
      (fun y => SymmetricDerivation.induced_ι (LieAlgebra.ad ℂ L x) y) a
    change D _ = _ at hprod
    rw [ha, hprod, map_sum, symmetrize_orderedProd, commutatorMap_symmetricWord]
    simp only [symmetrize_orderedProd]
  | zero => simp
  | add p q _ _ hp hq => simp only [map_add, hp, hq]
  | smul r p _ hp => simp only [Derivation.map_smul, map_smul, hp]

/-- Symmetrization takes a homogeneous adjoint invariant into the center. -/
theorem symmetricAlgebraSymmetrize_mem_center {d : ℕ} {p : SymmetricAlgebra ℂ L}
    (hp : p ∈ homogeneousSpan ℂ L d)
    (had : ∀ x : L, SymmetricDerivation.induced (LieAlgebra.ad ℂ L x) p = 0) :
    symmetricAlgebraSymmetrize ℂ L p ∈ Z := by
  apply mem_center_of_commute_ι
  intro x
  apply sub_eq_zero.mp
  change commutatorMap x (symmetricAlgebraSymmetrize ℂ L p) = 0
  rw [← symmetrize_inducedAd x hp, had x, map_zero]

variable [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}

private theorem component_mem_reflectionInvariantSubalgebra (d : ℕ)
    (q : reflectionInvariantSubalgebra H) :
    component ℂ H d q.val ∈ reflectionInvariantSubalgebra H := by
  intro s ξ
  have hq : symmetricAlgebraDualPullback s.1.toLinearMap q.val = q.val := by
    apply symmetricAlgebra_eval_ext
    intro η
    rw [symmetricAlgebra_evaluate_pullback]
    exact q.property s η
  have hd := congrArg (component ℂ H d) hq
  change component ℂ H d (SymmetricAlgebra.lift _ q.val) = _ at hd
  rw [component_lift] at hd
  change symmetricAlgebraDualPullback s.1.toLinearMap (component ℂ H d q.val) = _ at hd
  exact (symmetricAlgebra_evaluate_pullback s.1.toLinearMap ξ _).symm.trans
    (congrArg (SymmetricAlgebra.lift ξ) hd)

/-- Homogeneous Chevalley restriction gives surjectivity of the shifted
projection by successively lifting and subtracting the leading component. -/
theorem harishChandraMap_surjective (hChevalley : ChevalleyRestrictionStatement.{0, v})
    {X : H} (hC : IsSplitCartan H) (hX : IsRealRegular H X)
    (B : SortedWeightBasis H X) (C : WeightBasis H) :
    Function.Surjective (harishChandraMap hC hX B C) := by
  let _ : LieAlgebra.HasCentralRadical ℂ L := hC.hasCentralRadical
  let hc := harishChandraMap hC hX B C
  have hbounded (d : ℕ) (q : reflectionInvariantSubalgebra H)
      (hq : ∀ e, d ≤ e → component ℂ H e q.val = 0) : ∃ z : Z, hc z = q := by
    induction d generalizing q with
    | zero =>
      refine ⟨0, ?_⟩
      rw [map_zero]
      apply Subtype.ext
      change 0 = q.val
      rw [← sum_components ℂ H q.val]
      exact (Finset.sum_eq_zero fun e _ => hq e (Nat.zero_le e)).symm
    | succ d ih =>
      obtain ⟨p, hp, hinv, hres⟩ := hChevalley ℂ L H hC.isCartanSubalgebra
        B.cartanProjection (B.cartanProjection_apply_coe hC.isLieAbelian)
        (fun α hα x hx => B.cartanProjection_apply_of_mem_weightSpace hC.isLieAbelian hx
          (fun he => hα (LinearMap.ext fun h => congrFun he h)))
        d (component ℂ H d q.val) (component_mem_homogeneousSpan ℂ H d q.val)
        (component_mem_reflectionInvariantSubalgebra d q)
      let z : Z := ⟨symmetricAlgebraSymmetrize ℂ L p,
        symmetricAlgebraSymmetrize_mem_center hp hinv⟩
      have hfil : z.val ∈ degreeFiltration ℂ L d :=
        symmetricAlgebraSymmetrize_mem_degreeFiltration ℂ L
          (homogeneousSpan_le_symmetricDegreeFiltration ℂ L d hp)
      have htop : component ℂ H d (hc z).val = component ℂ H d q.val :=
        (B.component_shiftedProjection_symmetrize (C.rho X) hp).trans hres
      have hvanish : ∀ e, d < e → component ℂ H e (hc z).val = 0 :=
        (mem_symmetricDegreeFiltration_iff_components ℂ H d _).mp
          (B.shiftedProjection_mem_symmetricDegreeFiltration (C.rho X) hfil)
      obtain ⟨w, hw⟩ := ih (q - hc z) (fun e he => by
        change component ℂ H e (q.val - (hc z).val) = 0
        rw [map_sub]
        rcases he.eq_or_lt with rfl | he
        · rw [htop, sub_self]
        · rw [hq e he, hvanish e he, sub_zero])
      exact ⟨w + z, by rw [map_add, hw, sub_add_cancel]⟩
  intro q
  exact hbounded ((degreePolynomial ℂ H q.val).natDegree + 1) q fun e he =>
    Polynomial.coeff_eq_zero_of_natDegree_lt he

/-- The shifted Harish-Chandra isomorphism follows from Chevalley
restriction with complex scalars. -/
theorem harishChandraIsomorphism_of_chevalley :
    HarishChandraIsomorphismReductionStatement.{v} := by
  intro hChevalley L _ _ _ H hC
  obtain ⟨C⟩ := hC.nonempty_weightBasis
  obtain ⟨X, hX⟩ := C.exists_isRealRegular
  obtain ⟨B⟩ := hC.nonempty_sortedWeightBasis hX
  let f := harishChandraMap hC hX B C
  refine ⟨AlgEquiv.ofBijective f ⟨harishChandraMap_injective hC hX B C,
    harishChandraMap_surjective hChevalley hC hX B C⟩, ?_⟩
  intro D Y hY Λ z
  exact sub_eval_shiftedProjection_mem_of_regular hC hX B C D hY Λ z

end Langlands.Algebra.HarishChandra
