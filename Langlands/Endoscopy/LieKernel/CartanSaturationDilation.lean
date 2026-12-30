import Langlands.Endoscopy.LieKernel.CartanSaturationWeights
import Langlands.Endoscopy.LieKernel.CartanSaturationSum

/-! # Dilation of the transverse slice -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.CartanSaturation
open LieAlgebra Module Set Filter MeasureTheory
open scoped _root_.Topology ENNReal NNReal

universe u v
variable {F : Type u} [Field F] {L : Type v} [LieRing L] [LieAlgebra F L]
  {W : Submodule F L} (b : Basis (Fin (finrank F W)) F W) (m : Fin (finrank F W) → ℕ)

/-- Square dilation times the inverse Cartan-weight action. -/
def dilate (a : F) : End F W := b.constr F fun i => a ^ (2 + m i) • b i

lemma dilate_basis (a : F) (i : Fin (finrank F W)) :
    dilate b m a (b i) = a ^ (2 + m i) • b i := by simp [dilate]

lemma dilate_mul (a c : F) (w : W) : dilate b m (a*c) w = dilate b m a (dilate b m c w) := by
  have h : dilate b m (a*c) = (dilate b m a).comp (dilate b m c) := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, dilate_basis, dilate_basis, map_smul, dilate_basis,
      smul_smul, mul_pow, mul_comm (c ^ _)]
  exact LinearMap.congr_fun h w

lemma dilate_one (w : W) : dilate b m 1 w = w := by
  have h : dilate b m 1 = LinearMap.id := by
    apply b.ext
    intro i
    rw [dilate_basis, one_pow, one_smul, LinearMap.id_apply]
  exact LinearMap.congr_fun h w

def dilationEquiv {a : F} (ha : a ≠ 0) : W ≃ₗ[F] W where
  toLinearMap := dilate b m a
  invFun := dilate b m a⁻¹
  left_inv := fun w => by
    change dilate b m a⁻¹ (dilate b m a w) = w
    rw [← dilate_mul, inv_mul_cancel₀ ha, dilate_one]
  right_inv := fun w => by
    change dilate b m a (dilate b m a⁻¹ w) = w
    rw [← dilate_mul, mul_inv_cancel₀ ha, dilate_one]

lemma det_dilate [FiniteDimensional F L] {e : L} (hc : IsCompl (ad F L e).range W)
    (hs : ∑ i, m i = finrank F (ad F L e).range) (a : F) :
    LinearMap.det (dilate b m a) = a ^ (2 * finrank F L - finrank F (ad F L e).range) := by
  have hd : LinearMap.toMatrix b b (dilate b m a) = Matrix.diagonal (fun i => a ^ (2 + m i)) := by
    ext i j
    rw [LinearMap.toMatrix_apply, dilate_basis, map_smul, Basis.repr_self, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst j; simp
    · simp [hij]
  rw [← LinearMap.det_toMatrix b, hd, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum,
    Finset.sum_add_distrib, hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hdim := Submodule.finrank_add_eq_of_isCompl hc
  congr 1
  omega

variable [CharZero F]

lemma lift_dilate {h e : L} (hspan : (⨆ i : ℤ, (ad F L h).eigenspace (i : F)) = ⊤)
    (he : ⁅h, e⁆ = (2 : F) • e) (hw : ∀ i, ⁅h, (b i : L)⁆ = (-(m i : F)) • (b i : L))
    {a : F} (ha : a ≠ 0) :
    ∃ g : L ≃ₗ⁅F⁆ L, (∀ c ∈ LieAlgebra.center F L, g c = c) ∧
      ∀ w : W, e + (dilate b m a w : L) = a ^ 2 • g (e + w.val) := by
  obtain ⟨g, hg, hg'⟩ := weight_automorphism hspan (inv_ne_zero ha)
  have hge : a ^ 2 • g e = e := by
    have he' : g e = (a⁻¹) ^ (2 : ℕ) • e := by
      simpa using hg' ((2 : ℕ) : ℤ) e (by simpa using he)
    rw [he', smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ ha), one_smul]
  have hgw : W.subtype.comp (dilate b m a) = a ^ 2 • (g.toLinearEquiv.toLinearMap.comp W.subtype) := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, dilate_basis, map_smul]
    change a ^ (2 + m i) • (b i : L) = a ^ 2 • g (b i : L)
    have hgi : g (b i : L) = a ^ m i • (b i : L) := by
      rw [hg' (-(m i : ℤ)) _ (by simpa using hw i), zpow_neg, zpow_natCast, inv_pow, inv_inv]
    rw [hgi, smul_smul, pow_add]
  refine ⟨g, hg, fun w => ?_⟩
  rw [map_add, smul_add, hge]
  exact congrArg (e + ·) (LinearMap.congr_fun hgw w)

variable [FiniteDimensional F L] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [TopologicalSpace L] [IsModuleTopology F L] [IsKilling F L]

/-- The zero triple at zero and a rational triple away from zero give the
same type of transverse data. Nearby distinct nilpotents on the slice have
strictly larger rank. -/
lemma exists_grade (hslice : LieTrace.NormalSliceStatement.{u,v})
    (hint : LieTrace.IntegralSl2WeightsStatement.{u,v}) {e : L} (he : IsNilpotent (ad F L e)) :
    ∃ (h : L) (W : Submodule F L), (⨆ i : ℤ, (ad F L h).eigenspace (i : F)) = ⊤ ∧
      ⁅h,e⁆ = (2 : F) • e ∧ IsCompl (ad F L e).range W ∧
      (∃ (b : Basis (Fin (finrank F W)) F W) (m : Fin (finrank F W) → ℕ),
        ∀ i, ⁅h, (b i : L)⁆ = (-(m i : F)) • (b i : L)) ∧
      ∀ᶠ w in 𝓝 (0 : W), w ≠ 0 → IsNilpotent (ad F L (e + w.val)) →
        finrank F (ad F L e).range < finrank F (ad F L (e + w.val)).range := by
  have := BruhatTits.localField_t2Space F
  have := HarmonicAnalysis.t2Space_of_finiteDimensional F L
  have := IsModuleTopology.isTopologicalAddGroup F L
  by_cases he0 : e = 0
  · subst e
    refine ⟨0, ⊤, ?_, by simp, by simp [isCompl_bot_top], ⟨finBasis F _, fun _ => 0, by simp⟩, ?_⟩
    · apply top_unique
      refine le_trans ?_ (le_iSup (fun i : ℤ => (ad F L 0).eigenspace (i : F)) 0)
      intro x _
      exact Module.End.mem_eigenspace_iff.mpr (by simp)
    · filter_upwards with w hw hn
      rw [zero_add] at hn ⊢
      have hw0 : w.val ≠ 0 := fun hh => hw (Subtype.ext hh)
      obtain ⟨h, f, ht⟩ := Langlands.Algebra.jacobsonMorozov (k := F) w.val hw0 hn
      have hr : (ad F L w.val).range ≠ ⊥ := by
        intro hzero
        have hm : h ∈ (ad F L w.val).range := ⟨f, ht.lie_e_f⟩
        rw [hzero, Submodule.mem_bot] at hm
        exact ht.h_ne_zero hm
      have hp := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hr)
      rw [map_zero, LinearMap.range_zero, finrank_bot]
      exact hp
  · obtain ⟨h, f, ht⟩ := Langlands.Algebra.jacobsonMorozov (k := F) e he0 he
    obtain ⟨W, hc, hb, hj⟩ := hslice (k := F) ht
    refine ⟨h, W, triple_weight_span hint ht, ht.lie_h_e_smul F, hc, hb, ?_⟩
    have hn : ∀ᶠ w in 𝓝 (0 : W), e + w.val ≠ 0 :=
      (continuous_const.add continuous_subtype_val).continuousAt.eventually_ne (by simpa using he0)
    filter_upwards [hn, (continuous_subtype_val.tendsto (0 : W)).eventually hj] with w hw hj'
    intro hw' hn'
    exact hj' w.property (fun h => hw' (Subtype.ext h))
      (Langlands.Algebra.jacobsonMorozov (k := F) _ hw hn')

end Langlands.Endoscopy.LieKernel.CartanSaturation
