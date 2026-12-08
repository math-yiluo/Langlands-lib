import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentReverseEmbeddingInputs
import Langlands.Representation.Archimedean.RealTemperedIrreducibleProof
import Langlands.Representation.Archimedean.ComplexTemperedStandardIrreducibleProof
import Langlands.Representation.Archimedean.ComplexLargeStandardIrreducibleReduction

/-! # Invariant pairings of discrete series blocks

A discrete block has a singleton tempered standard presentation. Its nonzero parameter map
is bijective by irreducibility on both sides. Transport the compact invariant form of that
standard module, whose infinitesimal scalar term vanishes at real exponent zero.
-/

noncomputable section

open scoped TensorProduct Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.LocalFactor.Archimedean Langlands.GeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
private theorem rightDerivative_one {F : Type} [RCLike F] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) F) (g : Langlands.GeneralLinear n F) :
    rightDerivative (matrixModel F n) X (fun _ => 1) g = 0 := by
  simp [rightDerivative, mfderiv_const]

private theorem bijective_of_irreducible {K L V W : Type*}
    [Group K] [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ K V} {ρ' : Representation ℂ K W}
    {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} {π' : L →ₗ⁅ℂ⁆ Module.End ℂ W}
    (hV : IsIrreducibleGKModule ρ π) (hW : IsIrreducibleGKModule ρ' π')
    (A : V →ₗ[ℂ] W) (hne : A ≠ 0)
    (hK : ∀ k v, A (ρ k v) = ρ' k (A v))
    (hL : ∀ X v, A (π X v) = π' X (A v)) :
    Function.Bijective A := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    rcases hV.2 (LinearMap.ker A)
      (fun k v hv => LinearMap.mem_ker.mpr (by rw [hK, LinearMap.mem_ker.mp hv, map_zero]))
      (fun X v hv => LinearMap.mem_ker.mpr (by rw [hL, LinearMap.mem_ker.mp hv, map_zero]))
      with h | h
    · exact h
    · exact (hne (LinearMap.ker_eq_top.mp h)).elim
  · apply LinearMap.range_eq_top.mp
    rcases hW.2 (LinearMap.range A)
      (fun k _ ⟨v, hv⟩ => ⟨ρ k v, by rw [hK, hv]⟩)
      (fun X _ ⟨v, hv⟩ => ⟨π X v, by rw [hL, hv]⟩)
      with h | h
    · exact (hne (LinearMap.range_eq_bot.mp h)).elim
    · exact h

private theorem selfPairing_of_standardForm {F : Type} [RCLike F] {n : ℕ} (b : Block F n)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) F) V)
    (π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) F) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (e : V ≃ₗ[ℂ] b.KFinite)
    (hK : ∀ k v, e (ρ k v) = b.gkRep k (e v))
    (hL : ∀ X v, e (π (1 ⊗ₜ X) v) = b.gkLie (1 ⊗ₜ X) (e v))
    (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
    (hB : ∀ v, B v v = 0 → v = 0)
    (hBK : ∀ k v w, B (ρ k v) (ρ k w) = B v w)
    (hBL : ∀ X v w, B (π (1 ⊗ₜ X) v) w + B v (π (1 ⊗ₜ X) w) = 0) :
    HasBlockHermitianPairing b b := by
  let H := (B.flip.comp e.symm.toLinearMap).compl₂ e.symm.toLinearMap
  have hH (v w : b.KFinite) : H v w = B (e.symm w) (e.symm v) := rfl
  have hK' (k : Matrix.unitaryGroup (Fin n) F) (v : b.KFinite) :
      e.symm (b.gkRep k v) = ρ k (e.symm v) := by
    apply e.injective
    rw [e.apply_symm_apply, hK, e.apply_symm_apply]
  have hL' (X : Matrix (Fin n) (Fin n) F) (v : b.KFinite) :
      e.symm (b.gkLie (1 ⊗ₜ X) v) = π (1 ⊗ₜ X) (e.symm v) := by
    apply e.injective
    rw [e.apply_symm_apply, hL, e.apply_symm_apply]
  refine ⟨H, fun v hv => ?_, fun w hw => ?_, fun k v w => ?_, fun X v w => ?_⟩
  · exact e.symm.map_eq_zero_iff.mp (hB _ (hv v))
  · exact e.symm.map_eq_zero_iff.mp (hB _ (hw w))
  · simpa only [hH, hK'] using hBK k (e.symm w) (e.symm v)
  · simp only [hH, hL']
    rw [add_comm]
    exact hBL X (e.symm w) (e.symm v)

open RealTemperedForm RealTemperedCommutantReduction in
/-- The compact-finite real standard module at real exponent zero has a separating
compact invariant form satisfying the infinitesimal invariance identity. -/
private theorem realFormAtZero {n : ℕ} {ds : List RealBlock} (hn : realRank ds = n)
    (h0 : ∀ x ∈ ds, realBlockExponent x = 0) :
    ∃ B : KF n ds →ₗ[ℂ] KF n ds →ₗ⋆[ℂ] ℂ,
      (∀ v, B v v = 0 → v = 0) ∧
      (∀ u v w, B (realStandardRep n ds u v) (realStandardRep n ds u w) = B v w) ∧
      (∀ (X : Matrix (Fin n) (Fin n) ℝ) v w,
        B (realStandardLie n ds (1 ⊗ₜ X) v) w +
          B v (realStandardLie n ds (1 ⊗ₜ X) w) = 0) := by
  have hchain : ChainData n 0 (ds.flatMap repl) ds := by
    simpa [show realRank ([] : List RealBlock) = 0 from rfl] using
      (chain ds [] (by simpa using hn))
  obtain ⟨T, S, L, W, hTS, hSK, hTL, hL, -, hW⟩ := hchain
  refine ⟨form S, fun v hv => eq_zero_of_integral_mul_conj hTS hL hW v
    (by rwa [form_apply] at hv), form_rep S hSK, fun X v w => ?_⟩
  rw [form_lie 0 h0 hn hTS hTL hL hW]
  rw [show -(2 * ((0 : ℝ) : ℂ)) = 0 by norm_num]
  have hd : RealLinkedJacquetStages.detPow n 0 = fun _ => 1 := by
    funext g
    exact Complex.cpow_zero _
  rw [hd, rightDerivative_one, neg_zero, zero_mul]

/-- The `K`-finite module of a discrete series block over `ℝ` pairs with itself. -/
theorem realDiscreteSeries_hasSelfPairing {n : ℕ} {b : Block ℝ n}
    (hb : b.IsIrreducibleAdmissible) {t : ℝ} (ht : IsDiscreteSeriesBlock realParameterSystem b t) :
    HasBlockHermitianPairing b b := by
  obtain ⟨x, ⟨hn, -, -, A, hA0, hA⟩, hx, -⟩ := ht
  have hz : ∀ y ∈ [x], realBlockExponent y = 0 := by
    intro y hy
    rw [List.mem_singleton.mp hy]
    exact hx.1
  have hsrc := realTemperedStandardIrreducible n [x] hn
    (fun y hy z hz' => (hz y hy).trans (hz z hz').symm)
  have hbij := bijective_of_irreducible hsrc hb.1 A hA0
    hA.map_realStandardRep hA.map_realStandardLie
  obtain ⟨B, hB, hBK, hBL⟩ := realFormAtZero hn hz
  exact selfPairing_of_standardForm b _ _ (LinearEquiv.ofBijective A hbij)
    hA.map_realStandardRep (fun X => hA.map_realStandardLie (1 ⊗ₜ X)) B hB hBK hBL

open ComplexTemperedComplement ComplexPermutation ComplexGramFormula in
/-- The `K`-finite module of a discrete series block over `ℂ` pairs with itself. -/
theorem complexDiscreteSeries_hasSelfPairing {n : ℕ} {b : Block ℂ n}
    (hb : b.IsIrreducibleAdmissible) {t : ℝ} (ht : IsDiscreteSeriesBlock complexParameterSystem b t) :
    HasBlockHermitianPairing b b := by
  obtain ⟨x, ⟨hn, -, A, hA0, hA⟩, hx, -⟩ := (show
    ∃ x : ComplexCharacterData, IsComplexLanglandsParameter b [x] ∧
      x.exponent.re = 0 ∧ (x.weight : ℝ) / 2 = t from ht)
  have hz : ∀ y ∈ [x], y.exponent.re = 0 := by
    intro y hy
    rw [List.mem_singleton.mp hy]
    exact hx
  have htied : ∀ y ∈ [x], ∀ z ∈ [x], y.exponent.re = z.exponent.re :=
    fun y hy z hz' => (hz y hy).trans (hz z hz').symm
  have hsrc := complexTemperedStandardIrreducible n [x] hn htied
  have hbij := bijective_of_irreducible hsrc hb.1 A hA0
    hA.map_complexStandardRep hA.map_complexStandardLie
  refine selfPairing_of_standardForm b _ _ (LinearEquiv.ofBijective A hbij)
    hA.map_complexStandardRep (fun X => hA.map_complexStandardLie (1 ⊗ₜ X))
    (unitaryForm n [x]) (unitaryForm_self_eq_zero [x]) (unitaryForm_invariant [x])
    (fun X v w => ?_)
  rw [unitaryForm_lie_add hn htied]
  have hzero : (complexPositionExponent [x] 0).re = 0 := hx
  have hd : detWeight (n := n) (-(2 * (complexPositionExponent [x] 0).re)) = fun _ => 1 := by
    rw [hzero]
    funext g
    simp [detWeight]
  rw [hd, rightDerivative_one, neg_zero, zero_mul]

end Langlands.NormalizedIntertwining.Archimedean
