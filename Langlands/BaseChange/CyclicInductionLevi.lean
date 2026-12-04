import Langlands.BaseChange.CyclicInductionCentralizer
import Langlands.BaseChange.RegularSemisimpleLevi
import Langlands.Representation.GodementJacquet.TwoBlockParabolicHaar
import Mathlib.RingTheory.Polynomial.Tower

/-! # Two-block restriction of scalars and ellipticity -/

noncomputable section

namespace Langlands.BaseChange

open Langlands.JacquetLanglands Langlands.GeneralLinear Langlands.RankinSelberg Langlands.RankinSelberg.TwoBlockJacquet
open Langlands.GodementJacquet.TwoBlock _root_.Polynomial
open scoped _root_.Polynomial

universe u v

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
  {d : ℕ} (b : Module.Basis (Fin d) F E)

/-- An elliptic element of the inducing group with regular restriction is elliptic
in the ambient group. -/
theorem isRegularElliptic_restrictionEmbedding {m : ℕ} (hm : 0 < m) (hd : 0 < d)
    (γ : GeneralLinear m E) (hreg : IsRegularSemisimple (restrictionEmbedding b m γ))
    (hell : IsRegularElliptic γ) : IsRegularElliptic (restrictionEmbedding b m γ) := by
  let f := restrictionMatrixAlgHom b m
  let A := f γ.val
  let P := A.charpoly
  let Q := γ.val.charpoly
  let : Fact (Irreducible Q) := ⟨hell.2⟩
  let ψ := charpolyRootEvaluation γ.val
  let e (q : F[X]) : AdjoinRoot Q := AdjoinRoot.mk Q (q.map (algebraMap F E))
  have he (q : F[X]) : ψ (e q) = Polynomial.aeval γ.val q := by
    change charpolyRootEvaluation γ.val (AdjoinRoot.mk Q (q.map (algebraMap F E))) = _
    rw [charpolyRootEvaluation_mk, Polynomial.aeval_map_algebraMap]
  have hψ := (regularMatrixCentralizerAlgebra E m γ.val hell.1).2.2.1
  have hP := (regularMatrixCentralizerAlgebra F (m * d) A hreg).2.2.1
  have hUnit (q s : F[X]) (h : P = q * s) (hq : e q = 0) : IsUnit s := by
    have hqEval : Polynomial.aeval γ.val q = 0 := by rw [← he, hq, map_zero]
    have hqF : Polynomial.aeval A q = 0 := by
      change Polynomial.aeval (f γ.val) q = 0
      rw [Polynomial.aeval_algHom_apply, hqEval, map_zero]
    have hDvd : P ∣ q := AdjoinRoot.mk_eq_zero.mp (hP (by
      rw [charpolyRootEvaluation_mk, map_zero, hqF]))
    obtain ⟨t, ht⟩ := hDvd
    have hts : t * s = 1 := by
      apply mul_left_cancel₀ (Matrix.charpoly_monic A).ne_zero
      rw [← mul_assoc, ← ht, ← h, mul_one]
    exact IsUnit.of_mul_eq_one t ((mul_comm s t).trans hts)
  refine ⟨hreg, ⟨?_, ?_⟩⟩
  · intro hu
    have h0 := congrArg natDegree (A.charpoly_monic.eq_one_of_isUnit hu)
    simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, natDegree_one] at h0
    exact (Nat.mul_pos hm hd).ne' h0
  · intro q s h
    have hp : e q * e s = 0 := by
      apply hψ
      rw [map_mul, he, he, ← map_mul, ← h, map_zero]
      apply (restrictionMatrixAlgHom_injective b)
      rw [← Polynomial.aeval_algHom_apply, map_zero]
      exact Matrix.aeval_self_charpoly A
    rcases mul_eq_zero.mp hp with hq | hs
    · exact Or.inr (hUnit q s h hq)
    · exact Or.inl (hUnit s q (h.trans (mul_comm q s)) hs)

private theorem succBlockShape_index_val {r : ℕ} {m : Fin 2 → ℕ}
    (h : ∑ i, (m i + 1) = r + 1) (i : Fin 2) (j : Fin (m i + 1)) :
    ((succBlockShape m h).index i j).val = (if i = 0 then 0 else m 0 + 1) + j.val := by
  fin_cases i
  · change ((succBlockShape m h).index 0 j).val =
      (if (0 : Fin 2) = 0 then 0 else m 0 + 1) + j.val
    rw [← blockEquiv_inl h j]
    simp [blockEquiv, finSumFinEquiv]
  · change ((succBlockShape m h).index 1 j).val =
      (if (1 : Fin 2) = 0 then 0 else m 0 + 1) + j.val
    rw [← blockEquiv_inr h j]
    simp [blockEquiv, finSumFinEquiv]

private theorem restrictionEmbedding_apply_product {m : ℕ} (g : GeneralLinear m E)
    (i j : Fin m) (k l : Fin d) :
    (restrictionEmbedding b m g).val (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) =
      (Algebra.leftMulMatrix b (g.val i j)) k l := by
  let e : Fin m × Fin d ≃ Fin (m * d) := finProdFinEquiv
  change (Algebra.leftMulMatrix b (g.val (e.symm (e (i, k))).1 (e.symm (e (j, l))).1))
      (e.symm (e (i, k))).2 (e.symm (e (j, l))).2 = _
  rw [e.symm_apply_apply, e.symm_apply_apply]

variable {rG rH : ℕ} {mG mH : Fin 2 → ℕ}
  (hG : ∑ i, (mG i + 1) = rG + 1) (hH : ∑ i, (mH i + 1) = rH + 1)

local notation "BG" => succBlockShape mG hG
local notation "BH" => succBlockShape mH hH

/-- Scalar restriction applied to each Levi block with the prescribed target indices. -/
def restrictionLeviComponents (hn : ∀ i, mG i + 1 = (mH i + 1) * d) (L : (BH).Levi E) :
    (BG).Levi F := fun i =>
  (GeneralLinear.reindex (R := F) (finCongr (hn i))).symm
    (restrictionEmbedding b (mH i + 1) (L i))

set_option maxHeartbeats 1600000 in
/-- The embedding of the inducing Levi agrees with restriction on the two individual
blocks, using the rank reindexings of the spherical Hecke algebras. -/
theorem restrictionEmbedding_leviEmbedding (hn : rG + 1 = (rH + 1) * d)
    (hBlocks : ∀ i, mG i + 1 = (mH i + 1) * d) (L : (BH).Levi E) :
    restrictionEmbedding b (rH + 1) ((BH).leviEmbedding E L) =
      GeneralLinear.reindex (R := F) (finCongr hn)
        ((BG).leviEmbedding F (restrictionLeviComponents b hG hH hBlocks L)) := by
  let e : Fin (rH + 1) × Fin d ≃ Fin ((rH + 1) * d) := finProdFinEquiv
  let ρ := finCongr hn
  let ρi (i : Fin 2) := finCongr (hBlocks i)
  let eI (i : Fin 2) : Fin (mH i + 1) × Fin d ≃ Fin ((mH i + 1) * d) := finProdFinEquiv
  let L' := restrictionLeviComponents b hG hH hBlocks L
  let index (i : Fin 2) (x : Fin (mH i + 1)) (k : Fin d) := (ρi i).symm (eI i (x, k))
  have hIndex (i : Fin 2) (x : Fin (mH i + 1)) (k : Fin d) :
      ρ ((BG).index i (index i x k)) = e ((BH).index i x, k) := by
    apply Fin.ext
    have hin (i : Fin 2) (x : Fin (mH i + 1)) (k : Fin d) :
        (index i x k).val = k.val + d * x.val := by
      change ((finCongr (hBlocks i)).symm (eI i (x, k))).val = _
      exact finCongr_symm_apply_coe (hBlocks i) (eI i (x, k))
    change (finCongr hn ((BG).index i (index i x k))).val =
      k.val + d * ((BH).index i x).val
    rw [finCongr_apply_coe, succBlockShape_index_val hG, succBlockShape_index_val hH, hin]
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte, zero_add]
    · simp only [hi, ↓reduceIte]
      rw [hBlocks 0]
      ring
  apply Units.ext
  apply Matrix.ext
  intro p q
  obtain ⟨⟨s, k⟩, rfl⟩ := e.surjective p
  obtain ⟨⟨t, l⟩, rfl⟩ := e.surjective q
  obtain ⟨⟨i, a⟩, rfl⟩ := (BH).indexEquiv.surjective s
  obtain ⟨⟨j, c⟩, rfl⟩ := (BH).indexEquiv.surjective t
  change (restrictionEmbedding b (rH + 1) ((BH).leviEmbedding E L)).val
    (e ((BH).index i a, k)) (e ((BH).index j c, l)) =
      ((BG).leviEmbedding F L').val (ρ.symm (e ((BH).index i a, k)))
        (ρ.symm (e ((BH).index j c, l)))
  rw [restrictionEmbedding_apply_product b, ← hIndex i, ← hIndex j,
    ρ.symm_apply_apply, ρ.symm_apply_apply]
  by_cases hij : i = j
  · subst j
    rw [(BH).leviEmbedding_apply_same E L, (BG).leviEmbedding_apply_same F L']
    change (Algebra.leftMulMatrix b ((L i).val a c)) k l =
      (restrictionEmbedding b (mH i + 1) (L i)).val
        (ρi i (index i a k)) (ρi i (index i c l))
    rw [show ρi i (index i a k) = eI i (a, k) from (ρi i).apply_symm_apply _,
      show ρi i (index i c l) = eI i (c, l) from (ρi i).apply_symm_apply _,
      restrictionEmbedding_apply_product b]
  · rw [(BH).leviEmbedding_apply_ne E L a c hij,
      (BG).leviEmbedding_apply_ne F L' (index i a k) (index j c l) hij, map_zero]
    rfl

/-- The two-block restriction formula with the actual rank reindexings. -/
def CyclicInductionLeviStatement : Prop :=
  ∀ (F : Type u) [Field F] (E : Type v) [Field E] [Algebra F E]
    (d rG rH : ℕ) (b : Module.Basis (Fin d) F E) (mG mH : Fin 2 → ℕ)
    (hG : ∑ i, (mG i + 1) = rG + 1) (hH : ∑ i, (mH i + 1) = rH + 1)
    (hn : rG + 1 = (rH + 1) * d) (hBlocks : ∀ i, mG i + 1 = (mH i + 1) * d)
    (L : (succBlockShape mH hH).Levi E),
    restrictionEmbedding b (rH + 1) ((succBlockShape mH hH).leviEmbedding E L) =
      GeneralLinear.reindex (R := F) (finCongr hn)
        ((succBlockShape mG hG).leviEmbedding F (restrictionLeviComponents b hG hH hBlocks L))

theorem cyclicInductionLevi : CyclicInductionLeviStatement.{u, v} := by
  intro F _ E _ _ d rG rH b mG mH hG hH hn hBlocks L
  exact restrictionEmbedding_leviEmbedding b hG hH hn hBlocks L

end Langlands.BaseChange
