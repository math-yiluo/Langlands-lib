import Langlands.Endoscopy.Tempered.SplitDirectionsStatement
import Langlands.Endoscopy.Tempered.SplitPinnedProof
import Langlands.Endoscopy.Tempered.ExponentialSupportProof
import Langlands.Galois.Local.AbsoluteDefinitions
import Langlands.HarmonicAnalysis.AdditiveCharacterExists

/-! # Principal torus weights and the inverse Whittaker phase -/

noncomputable section
open scoped Topology _root_.Matrix
namespace Langlands.Endoscopy.SplitBC
open Filter NormedSpace GeneralLinear HarmonicAnalysis Tempered

namespace Directions

variable {b : Family} {n : ℕ} {F : Type} [Field F]

private def parameters (b : Family) (n : ℕ) (F : Type) [Field F] : Fˣ →* (Fin n → Fˣ) where
  toFun t i := t ^ i.val / t ^ (row b i).rev.val
  map_one' := by ext i; simp
  map_mul' s t := by
    funext i
    simp only [Pi.mul_apply, mul_pow, div_mul_div_comm]

private theorem parameter_weight (t : Fˣ) (i : Index b n) :
    weight b i (parameters b n F t) = t ^ i.val / t ^ i.rev.val := by
  rw [weight]
  split
  · rfl
  next h =>
    split
    · change (t ^ i.rev.val / t ^ i.rev.rev.val)⁻¹ = _
      rw [Fin.rev_rev, inv_div]
    next h' =>
      have hi := i.isLt
      have he : i.rev.val = i.val := by
        rw [Fin.val_rev] at h' ⊢
        cases b <;> simp only [size] at hi h' ⊢ <;> omega
      rw [he, div_self']
      rfl

private theorem principal [CharZero F] : ∃ a : Fˣ →* points b n F, PrincipalAction a := by
  let d := (diagonal (n := n) (F := F) b).comp (parameters b n F)
  let a := d.codRestrict (points b n F) (fun t => (torusStatement F b n).2.1 _)
  refine ⟨a, fun t => ⟨⟨parameters b n F t, rfl⟩, ?_⟩⟩
  intro M i j
  have hd (s : Fˣ) : (a s).val.val = Matrix.diagonal (fun k =>
      (weight b k (parameters b n F s)).val) := rfl
  have hw : weight b i (parameters b n F t) * weight b j (parameters b n F t⁻¹) =
      t ^ (2 * i.val) / t ^ (2 * j.val) := by
    rw [parameter_weight, map_inv, map_inv, parameter_weight, inv_div, div_mul_div_comm,
      div_eq_div_iff_mul_eq_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    rw [Fin.val_rev, Fin.val_rev]
    omega
  rw [← Subgroup.coe_inv, ← map_inv, hd, hd, Matrix.mul_diagonal, Matrix.diagonal_mul,
    mul_right_comm, ← Units.val_mul, hw]

private theorem coefficients (g : points b n F) (hg : g ∈ torus b n F) :
    ∃ c : Fin n → F, (∀ i, c i ≠ 0) ∧
      g.val.val * (∑ i : Fin n, negativeSimple b F i) * (g.val⁻¹).val =
        ∑ i : Fin n, c i • negativeSimple b F i := by
  obtain ⟨s, hs⟩ := hg
  change diagonal b s = g.val at hs
  refine ⟨fun i => (simpleRoot b i s⁻¹).val, fun i => Units.ne_zero _, ?_⟩
  rw [← hs, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (diagonal_semiconj_rootVector b i s⁻¹).eq
  have hd (t : Fin n → Fˣ) : (diagonal b t).valᵀ = (diagonal b t).val :=
    Matrix.diagonal_transpose _
  have ht := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hd, Matrix.transpose_smul, map_inv] at ht
  rw [negativeSimple, Matrix.mul_smul, Matrix.smul_mul, mul_assoc, ht, ← mul_assoc,
    Units.mul_inv, one_mul, smul_comm]

private theorem lower_trace (X M : lieSpace b n F) (c : Fin n → F)
    (hX : X.val = ∑ i : Fin n, c i • negativeSimple b F i)
    (hm : ∀ i j, i < j → M.val i j = 0) : lieTrace b n F X M = 0 := by
  change Matrix.trace (X.val * M.val) = 0
  rw [hX, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hr : row b i < nextCol b i := Nat.lt_succ_self _
  have hs : (nextCol b i).rev < (row b i).rev := Fin.rev_lt_rev.mpr hr
  rw [negativeSimple, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.trace_smul, rootVector, Matrix.transpose_sub]
  by_cases h : b = .sp ∧ i.val + 1 = n <;>
    simp [h, Matrix.trace_single_mul, Matrix.sub_mul, Matrix.trace_sub, hm _ _ hr, hm _ _ hs]

variable {a : Fˣ →* points b n F}

private theorem upper_iff (ha : PrincipalAction a) (t : Fˣ) (g : points b n F) :
    a t * g * (a t)⁻¹ ∈ unipotent b n F ↔ g ∈ unipotent b n F := by
  let d := fun (i j : Index b n) => t ^ (2 * i.val) / t ^ (2 * j.val)
  have h (i j : Index b n) :
      (a t * g * (a t)⁻¹).val.val i j = (d i j : F) * g.val.val i j := (ha t).2 _ _ _
  change ((a t * g * (a t)⁻¹).val.val.IsUpperTriangular ∧
    ∀ i, (a t * g * (a t)⁻¹).val.val i i = 1) ↔
    (g.val.val.IsUpperTriangular ∧ ∀ i, g.val.val i i = 1)
  apply and_congr
  · apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    exact forall_congr' fun _ => by rw [h, mul_eq_zero, or_iff_right (d i j).ne_zero]
  · exact forall_congr' fun i => by rw [h]; simp [d]

private theorem lower_iff (ha : PrincipalAction a) (t : Fˣ) (g : points b n F) :
    a t * g * (a t)⁻¹ ∈ oppositeBorel b n F ↔ g ∈ oppositeBorel b n F := by
  change (∀ i j, i < j → ((a t).val.val * g.val.val * ((a t).val⁻¹).val) i j = 0) ↔
    ∀ i j, i < j → g.val.val i j = 0
  exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => by
    rw [(ha t).2, mul_eq_zero, or_iff_right (Units.ne_zero _)]

private theorem adjacent (ha : PrincipalAction a) (t : Fˣ) (g : points b n F) (i : Fin n) :
    (a t * g * (a t)⁻¹).val.val (row b i) (nextCol b i) =
      (((t ^ 2)⁻¹ : Fˣ) : F) * g.val.val (row b i) (nextCol b i) := by
  have h : t ^ (2 * (row b i).val) / t ^ (2 * (nextCol b i).val) = (t ^ 2)⁻¹ := by
    change t ^ (2 * i.val) / t ^ (2 * (i.val + 1)) = _
    rw [mul_add, mul_one, pow_add, div_eq_iff_eq_mul]
    simp [mul_left_comm]
  exact ((ha t).2 g.val.val (row b i) (nextCol b i)).trans (by rw [h])

variable [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

omit [CharZero F] in
private theorem locally (ψ : UnitaryAdditiveCharacter F) :
    IsLocallyConstant (whittaker b n ψ.complex) := by
  apply IsLocallyConstant.desc _ Units.val _ Units.val_injective
  have heq : Units.val ∘ (whittaker b n ψ.complex) = ψ.complex ∘
      (fun u : unipotent b n F => ∑ i : Fin n, u.val.val.val (row b i) (nextCol b i)) :=
    funext (whittaker_val b ψ.complex)
  rw [heq]
  apply (isLocallyConstant_of_continuous_addChar _ ψ.continuous_complex).comp_continuous
  have h : Continuous (fun u : unipotent b n F => u.val.val.val) :=
    Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)
  exact continuous_finsetSum _ (fun i _ => h.matrix_elem (row b i) (nextCol b i))

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem upper_phase (ψ : UnitaryAdditiveCharacter F)
    (X M : lieSpace b n F) (hm : ∀ i j, j ≤ i → M.val i j = 0)
    (htr : Matrix.trace (M.val * X.val) = ∑ i : Fin n, M.val (row b i) (nextCol b i))
    (ha : PrincipalAction a) (t : Fˣ) (g : points b n F) (hg : g.val.val = IsNilpotent.exp M.val)
    (u : unipotent b n F) (hu : a t * g * (a t)⁻¹ = u.val) :
    (whittaker b n ψ.complex u)⁻¹ = inversePhase ψ (lieTrace b n F) X t M := by
  have hval : whittaker b n ψ.complex u =
      Circle.toUnits (ψ (lieTrace b n F ((t ^ 2)⁻¹ • X) M)) := by
    apply Units.ext
    rw [whittaker_val]
    change ψ.complex (∑ i : Fin n, u.val.val.val (row b i) (nextCol b i)) =
      ψ.complex (lieTrace b n F ((t ^ 2)⁻¹ • X) M)
    congr 1
    rw [Units.smul_def, map_smul, LinearMap.smul_apply, smul_eq_mul]
    change _ = _ * Matrix.trace (X.val * M.val)
    rw [Matrix.trace_mul_comm, htr, Finset.mul_sum, ← hu]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hr : row b i < nextCol b i := Nat.lt_succ_self _
    rw [adjacent ha t g i, hg, Pinned.exp_entry hm _ _ le_rfl, Matrix.one_apply_ne hr.ne, zero_add]
  rw [hval, ← map_inv]
  change _ = Circle.toUnits (ψ.toAddChar (lieTrace b n F (-((t ^ 2)⁻¹ • X)) M))
  rw [map_neg, LinearMap.neg_apply, AddChar.map_neg_eq_inv]

end Directions

open Directions in
/-- The principal torus action `t ↦ diag(t^i / t^{i*})`, the pinned opposite
element and the phase identities for both triangular factors on one
neighborhood of zero, uniformly in `t`. -/
theorem splitDirections : SplitDirectionsStatement := by
  intro F _ _ _ _ _ b n ψ e h₀ he U P χ
  refine ⟨UpperUnipotent.isClosed.preimage continuous_subtype_val, ?_, locally ψ, ?_⟩
  · change IsClosed {g : points b n F | g.val.val.IsLowerTriangular}
    exact isClosed_setOfPred_blockTriangular.preimage
      (Units.continuous_val.comp continuous_subtype_val)
  let _ := LocalGalois.localNormedField F
  let _ := LocalGalois.localNormedField_ultrametric F
  let _ := LocalGalois.localNormedField_complete F
  obtain ⟨g, hg, hY⟩ := splitPinned F b n
  dsimp only at hY
  let X : lieSpace b n F := ⟨_, hY.1⟩
  obtain ⟨c, hc, hX⟩ := coefficients g hg
  obtain ⟨a, ha⟩ := principal (F := F) (b := b) (n := n)
  refine ⟨X, c, a, hc, hX, ⟨g, hg, rfl⟩, ha, ?_⟩
  obtain ⟨hnil, _, hs⟩ := exponentialSupport F (size b n)
  have hv : Tendsto (fun M : lieSpace b n F => M.val) (𝓝 0) (𝓝 (0 : Mat b n F)) :=
    continuous_subtype_val.continuousAt
  filter_upwards [e.open_source.mem_nhds h₀, hv.eventually hs] with M hM hsM
  intro t z α
  obtain ⟨hu, hp⟩ := hsM.2 (e M).val (he M hM)
  have hup : z ∈ U ↔ ∀ i j, j ≤ i → M.val i j = 0 := (upper_iff ha t _).trans hu
  have hlow : z ∈ P ↔ ∀ i j, i < j → M.val i j = 0 := (lower_iff ha t _).trans hp
  refine ⟨hup, hlow, ?_, ?_⟩
  · intro u h
    have hm := hup.mp (h.symm ▸ u.property)
    obtain ⟨hn, ht, _⟩ := hY.2.2 M.val M.property hm
    exact upper_phase ψ X M hm ht ha t (e M)
      ((he M hM).trans (hnil _ ⟨_, hn⟩)) u h
  · intro h
    have hz := lower_trace X M c hX (hlow.mp h)
    change Circle.toUnits (ψ.toAddChar (lieTrace b n F (-((t ^ 2)⁻¹ • X)) M)) = 1
    rw [map_neg, LinearMap.neg_apply, Units.smul_def, map_smul, LinearMap.smul_apply, hz]
    simp

end Langlands.Endoscopy.SplitBC
