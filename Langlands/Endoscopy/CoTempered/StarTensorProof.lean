import Langlands.Endoscopy.CoTempered.StarTensor
import Langlands.Endoscopy.Classification.LocalFactorsProof
import Langlands.Endoscopy.ECR.GoodParity
import Langlands.Endoscopy.Parameter.ConjugateDualityPairing
import Langlands.Endoscopy.Parameter.InvariantGramParityProof

/-! # The Deligne and parity tests for co-tempered tensors -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MainDiagram
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil Langlands.FiniteRepresentation
open GlobalGL Matrix
open scoped Classical
universe u g r i o t v k

namespace StarTensor

section
open DeligneDetection
variable {G : Type t} [Group G] [TopologicalSpace G] {n : ℕ}

private def restricted (A : ARep nonarchimedean G n) : SL₂ →* ComplexGL n :=
  A.val.comp ((MonoidHom.inl (G × SL₂) SL₂).comp (MonoidHom.inr G SL₂))

private theorem transfer {G' : Type u} [Group G'] [TopologicalSpace G'] {m : ℕ}
    (A : ARep nonarchimedean G n) (A' : ARep nonarchimedean G' m)
    (tr : ∀ d, trace (A.val ((1,d),1)).val = trace (A'.val ((1,d),1)).val)
    (h : ∀ d, A.val ((1,d),1) = 1) : ∀ d, A'.val ((1,d),1) = 1 := by
  apply (defect_zero (restricted A')).mp
  have ht (d) : trace (restricted A d).val = trace (restricted A' d).val := tr d
  have he : (defect (restricted A) : ℂ) = defect (restricted A') := by
    simp only [defect_trace, ht]
  rw [(defect_zero (restricted A)).mpr h] at he
  exact (Nat.cast_injective (R := ℂ) he.symm)

private theorem first_trivial {m b : ℕ+} {δ : LRep nonarchimedean G m}
    {ψ : AHom nonarchimedean G (m.val * b.val)} (h : TensorFormula m b δ ψ)
    (hψ : ∀ d, ψ ((1,d),1) = 1) (d : SL₂) : δ.val (1,d) = 1 := by
  apply Units.ext
  apply Matrix.toLinAlgEquiv'.injective
  apply LinearMap.ext
  intro v
  change (δ.val (1,d)).val *ᵥ v = (1 : ComplexGL m).val *ᵥ v
  rw [Units.val_one, one_mulVec]
  apply column_injective (0 : Fin b)
  rw [← h.act_first, hψ, Units.val_one, one_mulVec]
end

private theorem length_one (X : StarFactors.{u}) (h : ∀ d, X.δ.val (1,d) = 1) : X.a.val = 1 := by
  have e := X.deligne 1 arthurTorus 0 0 0 0
  rw [h, map_one, Units.val_one, Units.val_one, one_apply_eq, one_apply_eq, one_mul,
    arthurEntry_torus, ite_eq_left rfl, Fin.val_zero, tsub_zero, pow_zero, div_one] at e
  have hp : (2 : ℕ) ^ (X.a.val - 1) = 2 ^ 0 := by exact_mod_cast e.symm
  have := (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective hp
  have := X.a.pos
  omega

section
variable {q : ℕ} [Fact q.Prime] {F : PadicField.{u} q} {E : Extension F}
    {C : ConjugationData (weilSubgroup F E)} {ε : ℂ} {m n m' n' : ℕ+}

private theorem restrict_parity {N : ℕ} {φ : LRep nonarchimedean (weilSubgroup F E) N}
    (h : HasParity (C.prodTrivial SL₂) φ.val ε) :
    HasParity C (φ.val.comp (MonoidHom.inl _ SL₂)) ε := by
  obtain ⟨hs, B, ⟨hB, hi⟩, hp⟩ := h
  exact ⟨hs, B, ⟨hB, fun w => hi (w,1)⟩, hp⟩

private theorem base_parity (X : WeilArthurBlock F E m n)
    (ht : ∀ d, X.φ.val (1,d) = 1)
    (h : HasParity ((C.prodTrivial SL₂).prodTrivial SL₂) X.A.val ε) :
    HasParity C (wdWeil (artinNorm F E) X.φ) (ε * (-1) ^ (n.val - 1)) := by
  have he : wdWeil (artinNorm F E) X.φ = X.φ.val.comp (MonoidHom.inl _ SL₂) := by
    apply MonoidHom.ext
    intro w
    change X.φ.val (w,_) = X.φ.val (w,1)
    generalize (artinNorm F E).diagonal w = d
    calc
      _ = X.φ.val ((w,1) * (1,d)) := by simp
      _ = _ := by rw [map_mul, ht, mul_one]
  rw [he]
  exact restrict_parity (φ := X.φ) (X.tensor.parity_first
    (k := nonarchimedean) (G := weilSubgroup F E) (D := C.prodTrivial SL₂) h)

/-- Two co-tempered blocks of a common sign over the same Weil class have
Arthur lengths of the same parity, also for the untwisted action. -/
theorem even_iff_of_common_sign (X : WeilArthurBlock F E m n) (Y : WeilArthurBlock F E m' n')
    (htX : ∀ d, X.φ.val (1,d) = 1) (htY : ∀ d, Y.φ.val (1,d) = 1)
    (hX : HasParity ((C.prodTrivial SL₂).prodTrivial SL₂) X.A.val ε)
    (hY : HasParity ((C.prodTrivial SL₂).prodTrivial SL₂) Y.A.val ε)
    (h : X.base = Y.base) : Even n.val ↔ Even n'.val := by
  obtain ⟨e⟩ := X.equiv_of_base_eq Y h
  have hε : ε ≠ 0 := by rcases hX.1 with rfl | rfl <;> norm_num
  have he := mul_left_cancel₀ hε (HasParity.unique X.simple (base_parity X htX hX)
    (HasParity.pull e (base_parity Y htY hY)))
  have he' := congrArg (fun z : ℂ => z * (-1)) he
  rw [← pow_succ, ← pow_succ, Nat.sub_add_cancel (show 1 ≤ n.val from n.property),
    Nat.sub_add_cancel (show 1 ≤ n'.val from n'.property)] at he'
  have hn : (-1 : ℂ) ≠ 1 := by norm_num
  rw [← neg_one_pow_eq_one_iff_even hn, he', neg_one_pow_eq_one_iff_even hn]
end

private theorem gl_sign (X : StarFactors.{u}) : ∃ η, HasParity X.action X.gl.val η := by
  have hd : IsConjugateSelfDual X.action X.gl.val := by
    have hd := X.dual
    unfold StarFactors.action
    cases h : X.lift <;> rw [h] at hd <;> exact hd
  obtain ⟨A, hA⟩ := hd
  obtain ⟨η, hη, _⟩ := invariantGramParity _ X.action _ _ X.simple A (fun g => by
    rw [Matrix.mul_assoc, hA, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
      Units.inv_mul, Matrix.transpose_one, Matrix.one_mul])
  exact ⟨η, hη⟩

private theorem first_equiv (X : StarFactors.{u}) (ha : X.a.val = 1) :
    Nonempty (FiniteRepresentation.Equiv (matrixObject X.ρ)
      (matrixObject (X.δ.val.comp (MonoidHom.inl _ SL₂)))) := by
  let f := arthurColumn (m := X.h) (0 : Fin X.a)
  have hi : Function.Injective f := column_injective _
  have hs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [ha])).mp hi
  refine ⟨Representation.Equiv.mk (LinearEquiv.ofBijective f ⟨hi, hs⟩)
    (fun w => LinearMap.ext fun v => ?_)⟩
  change Fin X.h → ℂ at v
  change arthurColumn (0 : Fin X.a) ((X.ρ w).val *ᵥ v) =
    (X.δ.val (w,1)).val *ᵥ arthurColumn (0 : Fin X.a) v
  funext k
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
  have hj : j = 0 := Fin.ext (by have := j.isLt; simp; omega)
  subst j
  conv_rhs => rw [mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  rw [column_apply, ite_eq_left rfl]
  change (∑ k, (X.ρ w).val i k * v k) = _
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single_of_mem (0 : Fin X.a) (Finset.mem_univ _)]
  · rw [X.deligne, column_apply (m := X.h) (0 : Fin X.a) v k 0]
    simp [arthurEntry]
  · intro l _ hl
    rw [column_apply (m := X.h) (0 : Fin X.a) v k l, ite_eq_right hl, mul_zero]

private theorem rho_parity (X : StarFactors.{u}) (ha : X.a.val = 1) {η : ℂ}
    (hη : HasParity X.action X.gl.val η) :
    HasParity (weilAction X.lift) X.ρ (η * (-1) ^ (X.b.val - 1)) := by
  obtain ⟨e⟩ := first_equiv X ha
  exact HasParity.pull e (restrict_parity (φ := X.δ) (X.arthur.parity_first
    (k := nonarchimedean) (G := weilSubgroup X.F X.E)
    (D := (weilAction X.lift).prodTrivial SL₂) hη))

private theorem same_class (X : StarFactors.{u}) {m n : ℕ+}
    (Y : WeilArthurBlock X.F X.E m n) (h : matrixConstituents X.ρ = {Y.base}) :
    Nonempty (FiniteRepresentation.Equiv (matrixObject X.ρ) Y.weil.val) := by
  unfold matrixConstituents at h
  split at h
  · rename_i hc
    have e := (weilConstituents_irreducible ⟨matrixObject X.ρ, hc⟩ X.simpleρ).symm.trans h
    exact Quotient.exact (congrArg (Langlands.VirtualRepresentation.Weil.underlyingClass _)
      (Multiset.singleton_inj.mp e))
  · simp at h

private theorem sign_test (X : StarFactors.{u}) (ha : X.a.val = 1) {m n : ℕ+}
    (Y : WeilArthurBlock X.F X.E m n) (ht : ∀ d, Y.φ.val (1,d) = 1)
    {ε : ℂ} (hp : HasParity X.action Y.A.val ε)
    (h : matrixConstituents X.ρ = {Y.base}) :
    HasParity X.action X.gl.val ε ↔ (Even n.val ↔ Even X.b.val) := by
  obtain ⟨e⟩ := same_class X Y h
  have eq (η : ℂ) (hη : HasParity X.action X.gl.val η) :
      η * (-1) ^ X.b.val = ε * (-1) ^ n.val := by
    have he := HasParity.unique X.simpleρ (rho_parity X ha hη)
      (HasParity.pull e (base_parity (C := weilAction X.lift) Y ht hp))
    rw [← Nat.sub_add_cancel (show 1 ≤ X.b.val from X.b.property),
      ← Nat.sub_add_cancel (show 1 ≤ n.val from n.property), pow_succ, pow_succ,
      ← mul_assoc, ← mul_assoc, he]
  constructor
  · intro hε
    have hn : ε ≠ 0 := by rcases hp.1 with rfl | rfl <;> norm_num
    have h₁ : (-1 : ℂ) ≠ 1 := by norm_num
    rw [← neg_one_pow_eq_one_iff_even h₁, ← mul_left_cancel₀ hn (eq ε hε),
      neg_one_pow_eq_one_iff_even h₁]
  · intro he
    obtain ⟨η,hη⟩ := gl_sign X
    have hpow : (-1 : ℂ) ^ X.b.val = (-1 : ℂ) ^ n.val := by
      rcases Nat.even_or_odd n.val with hn | hn
      · rw [hn.neg_one_pow, (he.mp hn).neg_one_pow]
      · have hb : Odd X.b.val := Nat.not_even_iff_odd.mp
          (mt he.mpr (Nat.not_even_iff_odd.mpr hn))
        rw [hn.neg_one_pow, hb.neg_one_pow]
    have hs := eq η hη
    rw [hpow] at hs
    rwa [← mul_right_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) hs]

end StarTensor

open StarTensor in
theorem starTensor : StarTensorStatement.{u,g,r,i,o,t,v,k} := by
  intro V _ _ K B x p D T M hx hr hco hco₀ hgood
  have hx' := (B.coTempered_iff_blocks x hx).mp hco
  have hr' := (B.coTempered_iff_blocks p.residual hr).mp hco₀
  have hm : p.gl T.j ∈ (B.P x).blocks := by
    rw [p.blocks]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
      (.inr (Multiset.mem_map.mpr ⟨T.j, by simp, rfl⟩))))
  have ha := length_one D.factors (first_trivial D.factors.arthur
    (transfer _ _ (fun d => by simpa only [map_one] using T.gl 1 d 1) (hx' _ hm)))
  obtain ⟨ψ, he, htr⟩ := T.inducingParam
  have hc₀ : TemperedA (swapRep D.factors.ψ₀) := transfer ψ D.factors.ψ₀
    (fun d => by simpa only [map_one] using htr 1 d 1)
    ((p.residual.G.coTempered_iff_deligne _ ψ he).mp hco₀)
  have ht (j) : ∀ d, (M.block j).φ.val (1,d) = 1 := by
    have hj : (B.P p.residual).block j ∈ (B.P p.residual).blocks :=
      Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
        (.inr (Multiset.mem_map.mpr ⟨j, by simp, rfl⟩))))
    exact first_trivial (M.block j).tensor (transfer _ _
      (fun d => by simpa only [map_one] using M.identifies j 1 d 1) (hr' _ hj))
  refine ⟨⟨hgood, ha, hc₀, M.block, M.identifies, ht, ?_, ?_⟩, rfl, ?_⟩
  · intro j
    obtain ⟨_, b, hb, _⟩ := base_parity (C := weilAction D.factors.lift)
      (M.block j) (ht j) (M.goodSign j)
    apply (conjugateDualityPairing _ _ _ _).mpr
    refine ⟨b, ?_⟩
    unfold weilAction at hb
    cases h : D.factors.lift <;> rw [h] at hb <;> exact hb
  · intro j h
    exact M.glSign.trans (sign_test D.factors ha (M.block j) (ht j) (M.goodSign j) h)
  · intro j l h
    have hs := even_iff_of_common_sign (C := weilAction D.factors.lift)
      (M.block j) (M.block l) (ht j) (ht l) (M.goodSign j) (M.goodSign l) h
    change Even (B.C.arthurDim ((B.P p.residual).block j)) ↔
      Even (B.C.arthurDim ((B.P p.residual).block l)) at hs
    simp only [Nat.even_iff] at hs
    omega

end Langlands.Endoscopy.CoTempered
