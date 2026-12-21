import Langlands.Stabilization.Descent.NonstandardCovolume
import Langlands.Endoscopy.Nonstandard.DualCenterCoefficientProof

/-! # Determinants in the nonstandard Levi comparison -/

namespace Langlands.Stabilization.Descent

open Langlands.Endoscopy.Nonstandard MeasureTheory Module ZSpan

private theorem index_of_diagonal {ι E F : Type*} [Fintype ι] [AddCommGroup E] [AddCommGroup F]
    (A : Submodule ℤ E) (B : Submodule ℤ F) (a : Basis ι ℤ A) (b : Basis ι ℤ B)
    (f : E →ₗ[ℤ] F) (hf : Function.Injective f) (m : ι → ℕ)
    (h : ∀ i, f (a i) = (m i : ℤ) • (b i : F)) :
    A.map f ≤ B ∧ (A.map f).toAddSubgroup.relIndex B.toAddSubgroup = ∏ i, m i := by
  classical
  let c := a.map (Submodule.equivMapOfInjective f hf A)
  have hc (i : ι) : (c i : F) = (m i : ℤ) • (b i : F) := by
    rw [show c i = _ from a.map_apply _ i]
    exact h i
  have le : A.map f ≤ B := by
    intro x hx
    let y : A.map f := ⟨x, hx⟩
    change (y : F) ∈ B
    rw [← c.sum_repr y, Submodule.coe_sum]
    refine B.sum_mem fun i _ => ?_
    rw [Submodule.coe_smul_of_tower, hc]
    exact B.smul_mem _ (B.smul_mem _ (b i).property)
  refine ⟨le, ?_⟩
  rw [AddSubgroup.relIndex_eq_natAbs_det _ _ le c b]
  have eq : (fun i => (⟨(c i : F), le (c i).property⟩ : B)) = fun i => (m i : ℤ) • b i :=
    funext fun i => Subtype.ext (hc i)
  change (b.det (fun i => (⟨(c i : F), le (c i).property⟩ : B))).natAbs = _
  rw [eq, AlternatingMap.map_smul_univ, Basis.det_self, smul_eq_mul, mul_one,
    ← Nat.cast_prod, Int.natAbs_natCast]

private theorem covolume_of_diagonal {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [MeasurableSpace F] [BorelSpace E] [BorelSpace F]
    (μ : Measure E) (ν : Measure F) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (A : Submodule ℤ E) (B : Submodule ℤ F) [DiscreteTopology A] [DiscreteTopology B]
    [IsZLattice ℝ A] [IsZLattice ℝ B]
    (a : Basis ι ℤ A) (b : Basis ι ℤ B) (j : E ≃L[ℝ] F) (hj : MeasurePreserving j μ ν)
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) (h : ∀ i, j (a i) = r i • (b i : F)) :
    ZLattice.covolume A μ / ZLattice.covolume B ν = ∏ i, r i := by
  classical
  let t := b.ofZLatticeBasis ℝ B
  let s := t.map j.symm.toLinearEquiv
  have eq : Subtype.val ∘ a = fun i => r i • s i := by
    funext i
    apply j.injective
    simp only [Function.comp_apply, h, s, t, Basis.map_apply, Basis.ofZLatticeBasis_apply,
      map_smul, ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.apply_symm_apply]
  have vol : μ.real (fundamentalDomain s) = ZLattice.covolume B ν := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain B ν (ZLattice.isAddFundamentalDomain b ν),
      ← hj.measureReal_preimage (fundamentalDomain_measurableSet _).nullMeasurableSet,
      ← j.image_symm_eq_preimage, ← j.symm.coe_toLinearEquiv, map_fundamentalDomain]
  rw [div_eq_iff (ZLattice.covolume_ne_zero B ν),
    ZLattice.covolume_eq_det_mul_measureReal A μ a s, vol, eq,
    AlternatingMap.map_smul_univ, Basis.det_self, smul_eq_mul, mul_one,
    abs_of_pos (Finset.prod_pos fun i _ => hr i)]

/-- MW VII.9.5. The index sees the integral powers and the covolumes see the scales. -/
theorem nonstandardCovolume : NonstandardCovolumeStatement := by
  classical
  intro Γ I Ω _ _ _ _ D N E F _ _ _ _ _ _ _ _ _ _ μ ν _ _ A B _ _ _ _ a b j hj h M
  let f := N.n • j.toLinearMap.restrictScalars ℤ
  have inj : Function.Injective f := by
    intro x y hxy
    change N.n • j x = N.n • j y at hxy
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at hxy
    exact j.injective (smul_right_injective F (Nat.cast_ne_zero.mpr N.pos.ne' : (N.n : ℝ) ≠ 0) hxy)
  have diag (i : ↥(D.leviᶜ)) : f (a i) = (N.power i : ℤ) • (b i : F) := by
    have power : (N.power i : ℝ) = (N.n : ℝ) * D.b i := by exact_mod_cast N.eq_mul i
    change N.n • j (a i) = _
    rw [h, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← Int.cast_smul_eq_zsmul ℝ,
      Int.cast_natCast, power]
  obtain ⟨le, index⟩ := index_of_diagonal A B a b f inj (fun i => N.power i) diag
  refine ⟨le, index.trans (DualCenterData.kernel D N).2.2.symm, ?_⟩
  rw [(DualCenterData.coefficient D N).1, Rat.cast_prod]
  exact covolume_of_diagonal μ ν A B a b j hj _ (fun i => Rat.cast_pos.mpr (D.positive i)) h

end Langlands.Stabilization.Descent
