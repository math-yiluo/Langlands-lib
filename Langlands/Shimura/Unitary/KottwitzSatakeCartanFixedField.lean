import Langlands.Group.GL.CartanProof
import Langlands.Group.GL.IntegralSubgroup
import Langlands.Group.GL.Maps
import Langlands.Shimura.Unitary.KottwitzIwasawaLabelFields
import Langlands.Shimura.Unitary.KottwitzSatakeSemilinearDescent

/-! # Integral diagonalization over the fixed field of a geometric label -/

noncomputable section

open NumberField Matrix
open scoped Classical

set_option autoImplicit false

universe u v uS

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified GeometricChart AntidiagonalCartan

section Split

open Langlands.Conductor Langlands.GeneralLinear.Iwasawa
  Langlands.GeneralLinear Langlands.GeneralLinear.Cartan

variable {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ]

/-- Diagonalization by integral operations needs no chosen uniformizer. -/
private theorem exists_integral_diagonalization (val : Valuation L Γ) :
    ∀ (m : ℕ) (g : GL (Fin m) L),
      ∃ l ∈ integralRange val m, ∃ r ∈ integralRange val m, (l * g * r).val.IsDiag
  | 0, g => ⟨1, one_mem _, 1, one_mem _, fun i => i.elim0⟩
  | m + 1, g => by
    obtain ⟨p, hp, q, hq, hne, hbound⟩ := exists_pivot (v := val) g
    let g₁ := p * g * q
    obtain ⟨r, hr, hrow, hlast⟩ := exists_clear_last_row val g₁ hne (fun j => hbound _ j)
    have hbound' : ∀ i j, val ((g₁ * r) i j) ≤ val (g₁ (Fin.last m) (Fin.last m)) :=
      fun i j => entry_mul_right_le (A := g₁.val) (Q := r.val)
        ((mem_integralSubgroup val.integer m r).mp hr).1 hbound i j
    obtain ⟨l, hl, hcol, hrow'⟩ := exists_clear_last_col (v := val) (g₁ * r)
      (hlast.symm ▸ hne) (fun i => hlast.symm ▸ hbound' i (Fin.last m))
    let D := l * (g₁ * r)
    have hDrow (j : Fin (m + 1)) (hj : j ≠ Fin.last m) : D (Fin.last m) j = 0 :=
      (hrow' j).trans (hrow j hj)
    let A := D.val.submatrix Fin.castSucc Fin.castSucc
    have hA : A.det ≠ 0 := by
      intro hz
      apply GeneralLinearGroup.det_ne_zero D
      rw [det_eq_last_mul_det_castSucc D.val hDrow]
      change D (Fin.last m) (Fin.last m) * A.det = 0
      rw [hz, mul_zero]
    let U := GeneralLinearGroup.mkOfDetNeZero A hA
    let b : GL (Fin 1) L := diagonalUnits fun _ =>
      Units.mk0 (g₁ (Fin.last m) (Fin.last m)) hne
    have hb : b 0 0 = g₁ (Fin.last m) (Fin.last m) := by
      simp [b, diagonalUnits]
    have hD : D = blockSum (U, b) := by
      apply Units.ext
      ext i j
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last =>
          change D (Fin.last m) (Fin.last m) =
            blockSum (U, b) ((0 : Fin 1).natAdd m) ((0 : Fin 1).natAdd m)
          rw [blockSum_apply_right, hb]
          exact (hrow' _).trans hlast
        | cast j =>
          change D (Fin.last m) j.castSucc = blockSum (U, b) ((0 : Fin 1).natAdd m) (j.castAdd 1)
          rw [blockSum_apply_right_left]
          exact hDrow _ (Fin.castSucc_lt_last j).ne
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          change D i.castSucc (Fin.last m) = blockSum (U, b) (i.castAdd 1) ((0 : Fin 1).natAdd m)
          rw [blockSum_apply_left_right]
          exact hcol _ (Fin.castSucc_lt_last i).ne
        | cast j =>
          change D i.castSucc j.castSucc = blockSum (U, b) (i.castAdd 1) (j.castAdd 1)
          rw [blockSum_apply_left]
          rfl
    obtain ⟨l', hl', r', hr', hdiag⟩ := exists_integral_diagonalization val m U
    refine ⟨rankInclusion 1 l' * l * p, ?_, q * r * rankInclusion 1 r', ?_, ?_⟩
    · exact mul_mem (mul_mem (rankInclusion_mem val hl') hl) hp
    · exact mul_mem (mul_mem hq hr) (rankInclusion_mem val hr')
    have h : (rankInclusion 1 l' * l * p) * g * (q * r * rankInclusion 1 r') =
        blockSum (l' * U * r', b) := calc
      _ = rankInclusion 1 l' * D * rankInclusion 1 r' := by dsimp [D, g₁]; simp only [mul_assoc]
      _ = blockSum (l' * U * r', b) := by
        rw [hD]
        change blockSum (l', 1) * blockSum (U, b) * blockSum (r', 1) = _
        rw [← map_mul, ← map_mul]
        simp
    rw [h]
    intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact (hij rfl).elim
      | cast j => exact blockSum_apply_right_left _ _ (0 : Fin 1) j
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact blockSum_apply_left_right _ _ i (0 : Fin 1)
      | cast j => exact (blockSum_apply_left _ _ i j).trans (hdiag (ne_of_apply_ne _ hij))

end Split

section InverseTranspose

variable {n : ℕ} {L L' : Type*} [CommRing L] [CommRing L']

/-- Inverse transpose followed by reversal of both index sets. -/
def antidiagonalInverseTranspose : GL (Fin n) L ≃* GL (Fin n) L :=
  (Langlands.GeneralLinear.inverseTranspose n L).trans
    (Langlands.GeneralLinear.reindex (R := L) Fin.revPerm)

@[simp] theorem antidiagonalInverseTranspose_apply (U : GL (Fin n) L) (a b : Fin n) :
    (antidiagonalInverseTranspose U).val a b = (U⁻¹).val b.rev a.rev :=
  rfl

@[simp] theorem antidiagonalInverseTranspose_involutive (U : GL (Fin n) L) :
    antidiagonalInverseTranspose (antidiagonalInverseTranspose U) = U := by
  apply Units.ext
  ext a b
  rw [antidiagonalInverseTranspose_apply, ← map_inv, antidiagonalInverseTranspose_apply,
    inv_inv, Fin.rev_rev, Fin.rev_rev]

theorem antidiagonalInverseTranspose_map (f : L →+* L') (U : GL (Fin n) L) :
    antidiagonalInverseTranspose (GeneralLinearGroup.map f U) =
      GeneralLinearGroup.map f (antidiagonalInverseTranspose U) := by
  apply Units.ext
  ext a b
  rw [antidiagonalInverseTranspose_apply, ← map_inv]
  rfl

theorem antidiagonalInverseTranspose_mem_integralSubgroup (O : Subring L)
    {U : GL (Fin n) L} (hU : U ∈ Langlands.GeneralLinearGroup.integralSubgroup (Fin n) O) :
    antidiagonalInverseTranspose U ∈ Langlands.GeneralLinearGroup.integralSubgroup (Fin n) O := by
  refine ⟨fun a b => (hU.2 b.rev a.rev), fun a b => ?_⟩
  change ((antidiagonalInverseTranspose U)⁻¹).val a b ∈ O
  rw [← map_inv, antidiagonalInverseTranspose_apply, inv_inv]
  exact hU.1 b.rev a.rev

end InverseTranspose

section Label

variable {p n : ℕ} [Fact p.Prime] {K : Type v} [Field K] [NumberField K] [IsTotallyComplex K]
variable {S : Type uS} [Field S] [Algebra ℚ_[p] S]

local notation "F" => PadicAlgCl p

variable {θ : ℂ →+* PadicAlgCl p} {e : S →ₐ[ℚ_[p]] PadicAlgCl p}

local notation "perm" => galoisCMEmbeddingPerm (K := K) (θ := θ)

/-- Coefficient automorphisms fixing the embedded field and a geometric label. -/
def labelStabilizer (θ : ℂ →+* F) (e : S →ₐ[ℚ_[p]] F) (i : K →+* ℂ) :
    Subgroup (F ≃ₐ[ℚ_[p]] F) where
  carrier := { γ | γ ∈ e.fieldRange.fixingSubgroup ∧ galoisCMEmbeddingPerm (θ := θ) γ i = i }
  one_mem' := ⟨one_mem _, by rw [map_one]; rfl⟩
  mul_mem' {γ δ} hγ hδ := by
    refine ⟨mul_mem hγ.1 hδ.1, ?_⟩
    rw [map_mul]
    change galoisCMEmbeddingPerm (θ := θ) γ (galoisCMEmbeddingPerm (θ := θ) δ i) = i
    rw [hδ.2, hγ.2]
  inv_mem' {γ} hγ := by
    refine ⟨inv_mem hγ.1, ?_⟩
    rw [map_inv]
    exact (galoisCMEmbeddingPerm (θ := θ) γ).symm_apply_eq.mpr hγ.2.symm

theorem mem_labelStabilizer (i : K →+* ℂ) (γ : F ≃ₐ[ℚ_[p]] F) :
    γ ∈ labelStabilizer θ e i ↔ γ ∈ e.fieldRange.fixingSubgroup ∧ perm γ i = i :=
  Iff.rfl

/-- A matrix at one label has well-defined Galois transport and respects the
antidiagonal isometry condition if the conjugate label lies in the same orbit. -/
def IsCompatibleAtLabel (θ : ℂ →+* F) (e : S →ₐ[ℚ_[p]] F) (i : K →+* ℂ)
    (U : GL (Fin n) F) : Prop :=
  (∀ γ ∈ labelStabilizer θ e i, GeneralLinearGroup.map γ.toRingHom U = U) ∧
  ∀ γ ∈ e.fieldRange.fixingSubgroup, galoisCMEmbeddingPerm (θ := θ) γ i =
    ComplexEmbedding.conjugate i →
    GeneralLinearGroup.map γ.toRingHom U = antidiagonalInverseTranspose U

theorem map_gl_eq_of_same_label {i : K →+* ℂ} {U : GL (Fin n) F}
    (hU : ∀ γ ∈ labelStabilizer θ e i, GeneralLinearGroup.map γ.toRingHom U = U)
    {γ δ : F ≃ₐ[ℚ_[p]] F} (hγ : γ ∈ e.fieldRange.fixingSubgroup)
    (hδ : δ ∈ e.fieldRange.fixingSubgroup) (h : perm γ i = perm δ i) :
    GeneralLinearGroup.map γ.toRingHom U = GeneralLinearGroup.map δ.toRingHom U := by
  have hstab : δ⁻¹ * γ ∈ labelStabilizer θ e i := by
    refine ⟨mul_mem (inv_mem hδ) hγ, ?_⟩
    rw [map_mul, map_inv]
    change (perm δ).symm (perm γ i) = i
    rw [h, Equiv.symm_apply_apply]
  apply Units.ext
  ext a b
  apply δ.symm.injective
  change δ.symm (γ (U a b)) = δ.symm (δ (U a b))
  rw [δ.symm_apply_apply]
  exact congrArg (fun V : GL (Fin n) F => V a b) (hU (δ⁻¹ * γ) hstab)

variable {E : Type u} [Field E] [IsTotallyReal E] [Algebra E K]
variable [Algebra.IsQuadraticExtension E K]

include E in
private theorem map_mem_labelFixedField (i : K →+* ℂ) (γ : F ≃ₐ[ℚ_[p]] F)
    (hγ : γ ∈ e.fieldRange.fixingSubgroup) (hi : perm γ i = ComplexEmbedding.conjugate i)
    (x : IntermediateField.fixedField (labelStabilizer θ e i)) :
    γ (x : F) ∈ IntermediateField.fixedField (labelStabilizer θ e i) := by
  rw [IntermediateField.mem_fixedField_iff]
  intro δ hδ
  have hδ' := (mem_labelStabilizer i δ).mp hδ
  have hδi : perm δ (perm γ i) = perm γ i := by
    rw [hi, galoisCMEmbeddingPerm_conjugate (E := E), hδ'.2]
  have hstab : γ⁻¹ * δ * γ ∈ labelStabilizer θ e i := by
    refine ⟨mul_mem (mul_mem (inv_mem hγ) hδ'.1) hγ, ?_⟩
    rw [map_mul, map_mul, map_inv]
    change (perm γ).symm (perm δ (perm γ i)) = i
    rw [hδi, Equiv.symm_apply_apply]
  have hx := (IntermediateField.mem_fixedField_iff (H := labelStabilizer θ e i) _).mp
    x.property _ hstab
  change (δ * γ) (x : F) = γ (x : F)
  rw [show δ * γ = γ * (γ⁻¹ * δ * γ) by group, AlgEquiv.mul_apply, hx]

include E in
/-- Transport from a label to its conjugate induces an involution on its fixed field. -/
private theorem labelFixedField_conj_sq (i : K →+* ℂ) (γ : F ≃ₐ[ℚ_[p]] F)
    (hγ : γ ∈ e.fieldRange.fixingSubgroup) (hi : perm γ i = ComplexEmbedding.conjugate i)
    (x : IntermediateField.fixedField (labelStabilizer θ e i)) :
    γ (γ (x : F)) = x := by
  have hstab : γ * γ ∈ labelStabilizer θ e i := by
    refine ⟨mul_mem hγ hγ, ?_⟩
    rw [map_mul]
    change perm γ (perm γ i) = i
    conv_lhs => arg 2; rw [hi]
    rw [galoisCMEmbeddingPerm_conjugate (E := E), hi]
    exact ComplexEmbedding.involutive_conjugate K i
  exact (IntermediateField.mem_fixedField_iff (H := labelStabilizer θ e i) _).mp
    x.property _ hstab

open Langlands.GeneralLinear.Iwasawa Langlands.GeneralLinear.Cartan

local notation "integralGL" => Langlands.GeneralLinearGroup.integralSubgroup (Fin n)

set_option maxHeartbeats 600000 in
include E in
/-- A similitude tuple admits diagonalization at each label by integral matrices
that can be transported equivariantly to the Galois and conjugate labels. -/
theorem exists_compatible_label_diagonalizers
    (M : (K →+* ℂ) → GL (Fin n) F) (hM : IsGaloisEquivariant θ e (fun i => (M i).val))
    (i : K →+* ℂ) (μ : Sˣ)
    (hμ : (M i).val * adjoint Fin.revPerm (RingHom.id F) (M (ComplexEmbedding.conjugate i)).val =
      (e (μ : S) : F) • (1 : Matrix (Fin n) (Fin n) F)) :
    ∃ U ∈ integralGL (geometricIntegers p), ∃ V ∈ integralGL (geometricIntegers p),
      IsCompatibleAtLabel θ e i U ∧ IsCompatibleAtLabel θ e i V ∧
        (U * M i * V).val.IsDiag := by
  let L := IntermediateField.fixedField (labelStabilizer θ e i)
  let j : L →+* F := L.subtype
  let val := (PadicAlgCl.valued p).v.comap j
  let lift (U : GL (Fin n) L) := GeneralLinearGroup.map j U
  have hLift (U : GL (Fin n) L) (γ : F ≃ₐ[ℚ_[p]] F) (hγ : γ ∈ labelStabilizer θ e i) :
      GeneralLinearGroup.map γ.toRingHom (lift U) = lift U := by
    apply Units.ext
    ext a b
    exact (IntermediateField.mem_fixedField_iff (H := labelStabilizer θ e i) _).mp
      (U a b).property γ hγ
  have hLiftInt (U : GL (Fin n) L) (hU : U ∈ integralGL val.integer) :
      lift U ∈ integralGL (geometricIntegers p) := by
    refine ⟨fun a b => (hU.1 a b), fun a b => ?_⟩
    change ((GeneralLinearGroup.map j U)⁻¹).val a b ∈ geometricIntegers p
    rw [← map_inv]
    exact hU.2 a b
  have hMfix (a b : Fin n) : M i a b ∈ L := by
    apply (IntermediateField.mem_fixedField_iff (H := labelStabilizer θ e i) _).mpr
    intro γ hγ
    have h := (mem_labelStabilizer i γ).mp hγ
    exact (congrArg (fun Z : Matrix (Fin n) (Fin n) F => Z a b)
      ((congrArg (fun k => (M k).val) h.2).symm.trans (hM γ h.1 i))).symm
  let X : Matrix (Fin n) (Fin n) L := Matrix.of fun a b => ⟨M i a b, hMfix a b⟩
  have hX : X.map j = (M i).val := rfl
  have hdet : X.det ≠ 0 := by
    intro hz
    apply GeneralLinearGroup.det_ne_zero (M i)
    rw [← hX]
    change (j.mapMatrix X).det = 0
    rw [← j.map_det, hz, map_zero]
  let g := GeneralLinearGroup.mkOfDetNeZero X hdet
  have hg : lift g = M i := Units.ext hX
  suffices h : ∃ U ∈ integralGL val.integer, ∃ V ∈ integralGL val.integer,
      IsCompatibleAtLabel θ e i (lift U) ∧ IsCompatibleAtLabel θ e i (lift V) ∧
        (U * g * V).val.IsDiag by
    obtain ⟨U, hU, V, hV, hUc, hVc, hd⟩ := h
    refine ⟨lift U, hLiftInt U hU, lift V, hLiftInt V hV, hUc, hVc, ?_⟩
    rw [← hg, show lift U * lift g * lift V = lift (U * g * V) by simp [lift, map_mul]]
    exact hd.map (map_zero j)
  by_cases horb : ∃ γ ∈ e.fieldRange.fixingSubgroup, perm γ i = ComplexEmbedding.conjugate i
  · obtain ⟨γ, hγ, hi⟩ := horb
    let c : L →+* L := (γ.toRingHom.comp j).codRestrict L (map_mem_labelFixedField (E := E) i γ hγ hi)
    have hc (z : L) : c (c z) = z :=
      Subtype.ext (labelFixedField_conj_sq (E := E) i γ hγ hi z)
    have hcval (z : L) (hz : val z ≤ 1) : val (c z) ≤ 1 := by
      change (PadicAlgCl.valued p).v (γ (z : F)) ≤ 1
      rw [KottwitzDual.padicAlgCl_valuation_algEquiv]
      exact hz
    let m : L := ⟨e (μ : S), (IntermediateField.mem_fixedField_iff
      (H := labelStabilizer θ e i) _).mpr fun δ hδ => hδ.1 ⟨e (μ : S), ⟨(μ : S), rfl⟩⟩⟩
    have hm : m ≠ 0 := by
      intro hz
      apply μ.ne_zero
      apply e.toRingHom.injective
      rw [map_zero]
      change j m = 0
      rw [hz, map_zero]
    have hadj : (adjoint Fin.revPerm c X).map j =
        adjoint Fin.revPerm (RingHom.id F) (M (ComplexEmbedding.conjugate i)).val := by
      have hγM : (M (perm γ i)).val = (M i).val.map γ.toRingHom := hM γ hγ i
      rw [← hi, hγM]
      ext a b
      rfl
    have hsim : X * adjoint Fin.revPerm c X = m • 1 := by
      apply Matrix.map_injective j.injective
      change (X * adjoint Fin.revPerm c X).map j = (m • (1 : Matrix (Fin n) (Fin n) L)).map j
      rw [Matrix.map_mul, hX, hadj, hμ]
      ext a b
      by_cases h : a = b
      · simp [h]
        rfl
      · simp [h]
    have hrev (a b : Fin n) (ha : Fin.revPerm a = a) (hb : Fin.revPerm b = b) : a = b := by
      have ha' := congrArg Fin.val ha
      have hb' := congrArg Fin.val hb
      change (a.rev).val = a.val at ha'
      change (b.rev).val = b.val at hb'
      simp only [Fin.val_rev] at ha' hb'
      exact Fin.ext (by omega)
    obtain ⟨A, B, hA, hB, hd⟩ :=
      antidiagonalCartan (v := val) (r := Fin.revPerm) (c := c) Fin.rev_rev hrev hc hcval X m hm hsim
    have hunit (Z : Matrix (Fin n) (Fin n) L) (hZ : IntegralIsometry val Fin.revPerm c Z) :
        ∃ U : GL (Fin n) L, U.val = Z ∧ U ∈ integralGL val.integer ∧
          IsCompatibleAtLabel θ e i (lift U) := by
      let U := ofInverse Z (adjoint Fin.revPerm c Z) hZ.2 (mul_eq_one_comm.mp hZ.2)
      refine ⟨U, rfl, ⟨hZ.1, fun a b => hcval _ (hZ.1 b.rev a.rev)⟩, hLift U, ?_⟩
      intro δ hδ hδi
      rw [map_gl_eq_of_same_label (hLift U) hδ hγ (hδi.trans hi.symm)]
      apply Units.ext
      ext a b
      rw [antidiagonalInverseTranspose_apply]
      change γ (j (Z a b)) = j (c (Z a.rev.rev b.rev.rev))
      rw [Fin.rev_rev, Fin.rev_rev]
      rfl
    obtain ⟨U, hU, hUi, hUc⟩ := hunit A hA
    obtain ⟨V, hV, hVi, hVc⟩ := hunit B hB
    refine ⟨U, hUi, V, hVi, hUc, hVc, ?_⟩
    change (U.val * X * V.val).IsDiag
    rw [hU, hV]
    exact hd
  · obtain ⟨U, hU, V, hV, hd⟩ := exists_integral_diagonalization val n g
    have hint {Z : GL (Fin n) L} (hZ : Z ∈ integralRange val n) : Z ∈ integralGL val.integer :=
      ⟨entry_mem_of_mem hZ, entry_mem_of_mem (inv_mem hZ)⟩
    have hcomp (Z : GL (Fin n) L) : IsCompatibleAtLabel θ e i (lift Z) :=
      ⟨hLift Z, fun δ hδ hδi => (horb ⟨δ, hδ, hδi⟩).elim⟩
    exact ⟨U, hint hU, V, hint hV, hcomp U, hcomp V, hd⟩

end Label

end Langlands.Shimura.KottwitzLocal
