import Langlands.BaseChange.Unitary.SimilitudeScalarTorusNorm
import Langlands.BaseChange.Unitary.SimilitudeSplitRealPlaces
import Langlands.ClassFieldTheory.Global.FullLogUnitLattice
import Langlands.Global.AdelicFunctoriality.NormReduction
import Mathlib.LinearAlgebra.Basis.SMul

/-!
# Unit logarithms and the norm at split real places

The split real coordinates reindex the logarithmic unit lattice of the upper
field. The relative norm on units adds these logarithms along each fibre.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open NumberField Module
open Langlands.ClassFieldTheory.Global Langlands.Global.AdelicFunctoriality
open scoped NumberField NumberField.LiesOver InfiniteExtension TensorProduct NNReal

section Reindex

variable {E I : Type} [Field E] [NumberField E] [Fintype I] (j : I ≃ InfinitePlace E)

/-- Reindex the full unit logarithm hyperplane by the real chart's coordinates. -/
def similitudeReindexLogHyperplane : fullLogHyperplane E ≃ₗ[ℝ] SimilitudeScalarLogHyperplane I :=
  (LinearEquiv.funCongrLeft ℝ ℝ j).ofSubmodules _ _ (by
    ext y
    rw [Submodule.mem_map_equiv, mem_fullLogHyperplane, mem_similitudeScalarLogHyperplane]
    change (∑ w, y (j.symm w)) = 0 ↔ _
    rw [j.symm.sum_comp y])

/-- The unit logarithm as a function of the selected real coordinates. -/
def similitudeUnitLog (u : (𝓞 E)ˣ) : SimilitudeScalarLogHyperplane I :=
  similitudeReindexLogHyperplane j (fullLogEmbeddingToHyperplane E (Additive.ofMul u))

@[simp] theorem similitudeUnitLog_apply [IsTotallyReal E] (u : (𝓞 E)ˣ) (i : I) :
    (similitudeUnitLog j u).val i = Real.log (j i (u : E)) := by
  change (j i).mult * Real.log (j i (u : E)) = _
  rw [(IsTotallyReal.isReal (j i)).mult_eq_one, Nat.cast_one, one_mul]

/-- For a totally real field unit the product formula makes the mean
logarithm of its absolute values zero. -/
theorem similitudeScalarLog_eq_unitLog [IsTotallyReal E] [Nonempty I]
    (u : (𝓞 E)ˣ) (x : SimilitudeArchScalars I)
    (hx : ∀ i, ((x i : ℝ≥0) : ℝ) = j i (u : E)) :
    (similitudeScalarLog x).toAdd = similitudeUnitLog j u := by
  have hsum : ∑ i, Real.log (j i (u : E)) = 0 := by
    simpa only [similitudeUnitLog_apply] using
      (mem_similitudeScalarLogHyperplane _).mp (similitudeUnitLog j u).property
  apply Subtype.ext
  funext i
  rw [similitudeScalarLog_apply, similitudeUnitLog_apply]
  simp only [hx, hsum, zero_div, sub_zero]

theorem similitudeUnitLog_pow (u : (𝓞 E)ˣ) (n : ℕ) :
    similitudeUnitLog j (u ^ n) = n • similitudeUnitLog j u := by
  exact ((similitudeReindexLogHyperplane j).toAddMonoidHom.comp
    (fullLogEmbeddingToHyperplane E)).map_nsmul n (Additive.ofMul u)

theorem similitudeUnitLog_prod_zpow {ι : Type} [Fintype ι] (u : ι → (𝓞 E)ˣ) (z : ι → ℤ) :
    similitudeUnitLog j (∏ i, u i ^ z i) = ∑ i, z i • similitudeUnitLog j (u i) := by
  let f := (similitudeReindexLogHyperplane j).toAddMonoidHom.comp (fullLogEmbeddingToHyperplane E)
  change f (Additive.ofMul (∏ i, u i ^ z i)) = ∑ i, z i • f (Additive.ofMul (u i))
  simp only [ofMul_prod, ofMul_zpow, map_sum, map_zsmul]

private def unitLogIntegralBasis : Basis (Fin (Fintype.card I - 1)) ℤ (fullLogUnitLattice E) := by
  have : Module.Free ℤ (fullLogUnitLattice E) := ZLattice.module_free ℝ _
  have : Module.Finite ℤ (fullLogUnitLattice E) := ZLattice.module_finite ℝ _
  refine (Module.Free.chooseBasis ℤ (fullLogUnitLattice E)).reindex (Fintype.equivOfCardEq ?_)
  rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ,
    (fullLogHyperplaneEquiv E).finrank_eq, NumberField.Units.finrank_eq_rank,
    NumberField.Units.rank, Fintype.card_fin, Fintype.card_congr j]

/-- The integer basis of the full unit lattice, used as a real basis of the
reindexed hyperplane. -/
def similitudeUnitLogBasis : Basis (Fin (Fintype.card I - 1)) ℝ (SimilitudeScalarLogHyperplane I) :=
  ((unitLogIntegralBasis j).ofZLatticeBasis ℝ _).map (similitudeReindexLogHyperplane j)

theorem exists_unitLog_eq_basis (i : Fin (Fintype.card I - 1)) :
    ∃ u : (𝓞 E)ˣ, similitudeUnitLog j u = similitudeUnitLogBasis j i := by
  let b := unitLogIntegralBasis j i
  obtain ⟨u, hu⟩ := (mem_fullLogUnitLattice E b.val).mp b.property
  refine ⟨u.toMul, ?_⟩
  rw [similitudeUnitLog, similitudeUnitLogBasis, Basis.map_apply, Basis.ofZLatticeBasis_apply]
  exact congrArg (similitudeReindexLogHyperplane j) hu

theorem exists_int_repr_unitLog (u : (𝓞 E)ˣ) (i : Fin (Fintype.card I - 1)) :
    ∃ m : ℤ, (similitudeUnitLogBasis j).repr (similitudeUnitLog j u) i = m := by
  let x : fullLogUnitLattice E :=
    ⟨fullLogEmbeddingToHyperplane E (Additive.ofMul u), (mem_fullLogUnitLattice E _).mpr ⟨_, rfl⟩⟩
  refine ⟨(unitLogIntegralBasis j).repr x i, ?_⟩
  change ((unitLogIntegralBasis j).ofZLatticeBasis ℝ _).repr
    ((similitudeReindexLogHyperplane j).symm (similitudeReindexLogHyperplane j x.val)) i = _
  rw [LinearEquiv.symm_apply_apply]
  exact Basis.ofZLatticeBasis_repr_apply ℝ _ _ x i

/-- Rescale the logarithmic basis by a nonzero common exponent. -/
def similitudeScaledUnitLogBasis (N : ℕ) (hN : N ≠ 0) :
    Basis (Fin (Fintype.card I - 1)) ℝ (SimilitudeScalarLogHyperplane I) :=
  (similitudeUnitLogBasis j).unitsSMul fun _ => Units.mk0 (N : ℝ) (Nat.cast_ne_zero.mpr hN)

theorem similitudeScaledUnitLogBasis_apply (N : ℕ) (hN : N ≠ 0) (i : Fin (Fintype.card I - 1)) :
    similitudeScaledUnitLogBasis j N hN i = (N : ℝ) • similitudeUnitLogBasis j i :=
  Basis.unitsSMul_apply i

end Reindex

section Norm

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L]
  [Algebra k L] {l : ℕ}

/-- On a principal element a split coordinate reads the real embedding at the
actual place determined by the tensor. -/
theorem realEmbedding_splitInfinitePlace (v : InfinitePlace k) (hv : v.IsReal)
    (e : v.Completion ⊗[k] L ≃ₐ[v.Completion] (Fin l → v.Completion))
    (i : Fin l) (x : L) (hw : (splitInfinitePlaceAboveEquiv v e i).1.IsReal) :
    InfinitePlace.Completion.extensionEmbeddingOfIsReal hv (e (1 ⊗ₜ[k] x) i) =
      (splitInfinitePlaceAboveEquiv v e i).1.embedding_of_isReal hw x := by
  let w := splitInfinitePlaceAboveEquiv v e i
  let : ComplexEmbedding.LiesOver
      (InfinitePlace.Completion.extensionEmbedding w.1)
      (InfinitePlace.Completion.extensionEmbedding v) :=
    InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal w.1 hv
  have h := (infiniteTensorMap_splitInfinitePlaceAboveEquiv v e (1 ⊗ₜ[k] x) i).symm
  rw [infiniteTensorMap_one_tmul] at h
  apply Complex.ofReal_injective
  rw [InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply, InfinitePlace.embedding_of_isReal_apply]
  calc
    _ = InfinitePlace.Completion.extensionEmbedding w.1
        (algebraMap v.Completion w.1.Completion (e (1 ⊗ₜ[k] x) i)) :=
      InfinitePlace.Completion.liesOver_extensionEmbedding_apply (v := v) (w := w.1) |>.symm
    _ = InfinitePlace.Completion.extensionEmbedding w.1 (algebraMap L w.1.Completion x) :=
      congrArg (InfinitePlace.Completion.extensionEmbedding w.1) h
    _ = _ := InfinitePlace.Completion.extensionEmbedding_coe w.1 (WithAbs.toAbs w.1.1 x)

variable [IsTotallyReal k] [IsTotallyReal L] [FiniteDimensional k L]
  (e : ∀ v : InfinitePlace k,
    v.Completion ⊗[k] L ≃ₐ[v.Completion] (Fin l → v.Completion))

/-- The actual field norm at a real place is the product over the selected
split real embeddings. -/
theorem realEmbedding_norm_splitInfinitePlaces (v : InfinitePlace k) (x : L) :
    v.embedding_of_isReal (IsTotallyReal.isReal v) (Algebra.norm k x) =
      ∏ i : Fin l, (splitInfinitePlaceEquiv e (v, i)).embedding_of_isReal
        (IsTotallyReal.isReal (splitInfinitePlaceEquiv e (v, i))) x := by
  have h := norm_tensor_pi (fun _ : Fin l => v.Completion) (e v) x
  simp only [Algebra.norm_self, MonoidHom.id_apply] at h
  let ρ := InfinitePlace.Completion.extensionEmbeddingOfIsReal (IsTotallyReal.isReal v)
  calc
    _ = ρ (algebraMap k v.Completion (Algebra.norm k x)) :=
      (InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe _ (WithAbs.toAbs v.1 _)).symm
    _ = ∏ i : Fin l, ρ (e v (1 ⊗ₜ[k] x) i) := by rw [← map_prod, h]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [splitInfinitePlaceEquiv_apply]
      exact realEmbedding_splitInfinitePlace v (IsTotallyReal.isReal v) (e v) i x _

/-- The sum along each real fibre of unit logarithms is the logarithm of the
relative norm on integer units. -/
theorem similitudeScalarNormLog_unitLog (u : (𝓞 L)ˣ) :
    similitudeScalarNormLog l (similitudeUnitLog (splitInfinitePlaceEquiv e) u) =
      similitudeUnitLog (Equiv.refl (InfinitePlace k)) (Units.map (RingOfIntegers.norm k) u) := by
  apply Subtype.ext
  funext v
  simp only [similitudeScalarNormLog_apply, similitudeUnitLog_apply, Equiv.refl_apply]
  have h : v (Algebra.norm k (u : L)) = ∏ i : Fin l, splitInfinitePlaceEquiv e (v, i) (u : L) := by
    rw [← InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal v),
      realEmbedding_norm_splitInfinitePlaces e, _root_.norm_prod]
    simp only [InfinitePlace.norm_embedding_of_isReal]
  change (∑ i : Fin l, Real.log (splitInfinitePlaceEquiv e (v, i) (u : L))) =
    Real.log (v (Algebra.norm k (u : L)))
  rw [h]
  exact (Real.log_prod (s := Finset.univ) (f := fun i : Fin l => splitInfinitePlaceEquiv e (v, i)
    (u : L)) fun i _ => (splitInfinitePlaceEquiv e (v, i)).1.ne_zero_iff.mpr
      (NumberField.Units.coe_ne_zero u)).symm

/-- When the upper lattice exponent is a multiple of the lower one, the
relative norm has an integer matrix in the rescaled bases. -/
theorem exists_similitudeScaledUnitLogNormMatrix (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ m : Fin (Fintype.card (InfinitePlace k × Fin l) - 1) →
        Fin (Fintype.card (InfinitePlace k) - 1) → ℤ,
      ∀ i j, (similitudeScaledUnitLogBasis (Equiv.refl (InfinitePlace k)) a ha).repr
        (similitudeScalarNormLog l
          (similitudeScaledUnitLogBasis (splitInfinitePlaceEquiv e) (a * b) (mul_ne_zero ha hb) i))
        j = m i j := by
  choose u hu using exists_unitLog_eq_basis (splitInfinitePlaceEquiv e)
  choose m hm using fun i => exists_int_repr_unitLog (Equiv.refl (InfinitePlace k))
    (Units.map (RingOfIntegers.norm k) (u i))
  refine ⟨fun i j => (b : ℤ) * m i j, fun i j => ?_⟩
  rw [similitudeScaledUnitLogBasis_apply, ← hu i, map_smul, similitudeScalarNormLog_unitLog,
    similitudeScaledUnitLogBasis, Basis.repr_unitsSMul, map_smul, Finsupp.smul_apply, hm i j]
  change (a : ℝ)⁻¹ * (((a * b : ℕ) : ℝ) * (m i j : ℝ)) = _
  push_cast
  rw [mul_assoc (a : ℝ), ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr ha), one_mul]

end Norm

end Langlands.BaseChange.Unitary
