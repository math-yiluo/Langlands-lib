import Langlands.BaseChange.Unitary.SimilitudeFixedComponentAdjoint
import Langlands.BaseChange.Unitary.SimilitudeAdjointEntries
import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.Radical
import Langlands.BaseChange.Unitary.SimilitudeSatake
import Langlands.BaseChange.Unitary.SimilitudeScalarValuation
import Langlands.BaseChange.Unitary.SimilitudeMultiplierHilbert90
import Langlands.Shimura.Unitary.AntidiagonalCartan
import Langlands.Group.GL.CartanProof

/-! # The Cartan decomposition of unramified unitary similitude groups

See `SimilitudeCartan.md`.
-/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura

namespace Langlands.BaseChange.Unitary

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- A self-adjoint matrix equal to one at an index equals one at the conjugate index. -/
theorem eq_one_at_bar {P : C.unitary.R} (hP : C.adjoint P = P) {w : C.unitary.W}
    (hw : P w = 1) : P (C.unitary.bar w) = 1 := by
  ext i j
  have h := congrArg (fun A : C.unitary.R => A w j.rev i.rev) hP
  rw [C.adjoint_entry, hw, Fin.rev_rev, Fin.rev_rev] at h
  apply (C.unitary.c w).injective
  rw [h]
  by_cases hij : i = j
  · subst hij
    simp
  · have hr : j.rev ≠ i.rev := fun he => hij (Fin.rev_injective he).symm
    simp [hij, hr]

/-- A point that is diagonal at an index is diagonal at the conjugate index. -/
theorem isDiag_bar (g : C.G) {w : C.unitary.W} (hd : ((C.matrixUnit g).val w).IsDiag) :
    ((C.matrixUnit g).val (C.unitary.bar w)).IsDiag := by
  intro p q hpq
  set X := (C.matrixUnit g).val w
  have hX (i : Fin n) : X i i ≠ 0 := by
    intro h0
    have he := congrArg (fun A : C.unitary.R => A w i i) (C.matrixUnit g).inv_val
    change ((C.matrixUnit g).inv w * X) i i = (1 : Matrix (Fin n) (Fin n) (C.unitary.B w)) i i
      at he
    rw [Matrix.mul_apply, Fintype.sum_eq_single i, h0, mul_zero, Matrix.one_apply_eq] at he
    · exact zero_ne_one he
    · intro k hk
      exact mul_eq_zero_of_right _ (hd hk)
  have hs := congrArg (fun A : C.unitary.R => A w q.rev p.rev) (C.matrixUnit_mul_adjoint g)
  have hqp : q.rev ≠ p.rev := fun he => hpq (Fin.rev_injective he).symm
  change (X * C.adjoint (C.matrixUnit g).val w) q.rev p.rev = _ at hs
  rw [Matrix.mul_apply, Fintype.sum_eq_single q.rev, C.scalarMatrix_apply, ite_eq_right hqp,
    C.adjoint_entry, Fin.rev_rev, Fin.rev_rev] at hs
  · have h1 := (mul_eq_zero.mp hs).resolve_left (hX _)
    exact (map_eq_zero_iff _ (C.unitary.c w).injective).mp h1
  · intro k hk
    rw [hd (Ne.symm hk), zero_mul]

theorem adjoint_mul_self_of_mul_adjoint {A : C.unitary.R} (hA : A * C.adjoint A = 1) :
    C.adjoint A * A = 1 := by
  funext w
  exact mul_eq_one_comm.mp (congrFun hA w)

/-- A matrix whose product with its adjoint is one, as a point with multiplier one. -/
def ofIsometry (A : C.unitary.R) (hA : A * C.adjoint A = 1) : C.G :=
  ⟨(⟨A, C.adjoint A, hA, C.adjoint_mul_self_of_mul_adjoint hA⟩, 1), by
    rw [C.adjoint.mem_similitudes_iff]
    change A * C.adjoint A = C.scalarMatrix 1
    rw [hA, map_one]⟩

@[simp] theorem matrixUnit_ofIsometry (A : C.unitary.R) (hA : A * C.adjoint A = 1) :
    (C.matrixUnit (C.ofIsometry A hA)).val = A := rfl

/-- The adjoint at an index depends only on the matrix at the conjugate index. -/
theorem adjoint_congr {A A' : C.unitary.R} {w : C.unitary.W}
    (h : A (C.unitary.bar w) = A' (C.unitary.bar w)) : C.adjoint A w = C.adjoint A' w := by
  ext i j
  rw [C.adjoint_entry, C.adjoint_entry, h]

theorem adjoint_eq_one_of {A : C.unitary.R} {w : C.unitary.W} (h : A (C.unitary.bar w) = 1) :
    C.adjoint A w = 1 := by
  have h1 : A (C.unitary.bar w) = (1 : C.unitary.R) (C.unitary.bar w) := h
  rw [C.adjoint_congr h1, C.adjoint.apply_one]
  rfl

/-- The similitude equation of a point at one index. -/
theorem matrixUnit_mul_adjoint_at (g : C.G) (w : C.unitary.W) :
    (C.matrixUnit g).val w * C.adjoint (C.matrixUnit g).val w =
      C.scalar (C.multiplier g : S) w • (1 : Matrix (Fin n) (Fin n) (C.unitary.B w)) := by
  have h := congrFun (C.matrixUnit_mul_adjoint g) w
  rw [Pi.mul_apply] at h
  rw [h]
  ext i j
  rw [C.scalarMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem scalar_multiplier_ne_zero (g : C.G) (w : C.unitary.W) :
    C.scalar (C.multiplier g : S) w ≠ 0 :=
  (((C.multiplier g).isUnit.map C.scalar).map (Pi.evalRingHom C.unitary.B w)).ne_zero

theorem fixedConj_fixedConj {w : C.unitary.W} (hw : C.unitary.bar w = w) (a : C.unitary.B w) :
    C.unitary.fixedConj w hw (C.unitary.fixedConj w hw a) = a := by
  classical
  let x : C.M := Function.update 0 w a
  have hx : x w = a := by simp [x]
  have h := congrFun (C.coefficientConjugation_involutive x) w
  rw [C.unitary.coefficientConjugation_apply_of_fixed _ w hw,
    C.unitary.coefficientConjugation_apply_of_fixed _ w hw, hx] at h
  exact h

theorem valuation_fixedConj_le_one {w : C.unitary.W} (hw : C.unitary.bar w = w)
    (x : C.unitary.B w) (hx : ValuativeRel.valuation (C.unitary.B w) x ≤ 1) :
    ValuativeRel.valuation (C.unitary.B w) (C.unitary.fixedConj w hw x) ≤ 1 :=
  (Langlands.LocalField.valuation_le_one_map_iff (C.unitary.fixedConj w hw)
    (C.unitary.continuous_fixedConj w hw) (C.unitary.continuous_fixedConj_symm w hw) x).mpr hx

private theorem revPerm_fixed_unique (i j : Fin n) (hi : Fin.revPerm i = i)
    (hj : Fin.revPerm j = j) : i = j := by
  have hi' := congrArg Fin.val hi
  have hj' := congrArg Fin.val hj
  simp only [Fin.revPerm_apply, Fin.val_rev] at hi' hj'
  exact Fin.ext (by omega)

theorem one_mem_integers (w : C.unitary.W) (i j : Fin n) :
    (1 : Matrix (Fin n) (Fin n) (C.unitary.B w)) i j ∈ (C.unitary.localData w).Integers := by
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq]
    exact one_mem _
  · rw [Matrix.one_apply_ne hij]
    exact zero_mem _

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

theorem ofIsometry_mem_K (A : C.unitary.R) (hA : A * C.adjoint A = 1)
    (hint : A ∈ C.unitary.order) : C.ofIsometry A hA ∈ C.K.subgroup :=
  ⟨hint, C.unitary.involution_mem_order hint⟩

/-- An integral isometry at a fixed index, extended by one elsewhere, lies in the level. -/
theorem exists_K_of_fixed {w : C.unitary.W} (hw : C.unitary.bar w = w)
    (W : Matrix (Fin n) (Fin n) (C.unitary.B w))
    (hW : AntidiagonalCartan.IntegralIsometry (ValuativeRel.valuation (C.unitary.B w))
      Fin.revPerm (C.unitary.fixedConj w hw).toRingHom W) :
    ∃ k ∈ C.K.subgroup, (C.matrixUnit k).val w = W ∧
      ∀ z, z ≠ w → (C.matrixUnit k).val z = 1 := by
  classical
  let A : C.unitary.R := Function.update 1 w W
  have hAw : A w = W := by
    change Function.update (1 : C.unitary.R) w W w = W
    rw [Function.update_self]
  have hAz (z : C.unitary.W) (hz : z ≠ w) : A z = 1 := by
    change Function.update (1 : C.unitary.R) w W z = 1
    rw [Function.update_of_ne hz]
    rfl
  have hA : A * C.adjoint A = 1 := by
    funext z
    rw [Pi.mul_apply, Pi.one_apply]
    by_cases hz : z = w
    · subst hz
      rw [C.adjoint_fixed A hw, hAw]
      exact hW.2
    · have hbz : C.unitary.bar z ≠ w := fun h =>
        hz (by rw [← C.unitary.bar_involutive z, h, hw])
      rw [hAz z hz, C.adjoint_eq_one_of (hAz _ hbz), one_mul]
  have hint : A ∈ C.unitary.order := by
    intro z i j
    by_cases hz : z = w
    · subst hz
      rw [hAw]
      exact (Valuation.mem_integer_iff _ _).mpr (hW.1 i j)
    · rw [hAz z hz]
      exact C.one_mem_integers z i j
  exact ⟨C.ofIsometry A hA, C.ofIsometry_mem_K A hA hint, hAw, hAz⟩

/-- Diagonalize at a fixed index by integral isometries supported there. -/
theorem reduce_fixed (g : C.G) {w : C.unitary.W} (hw : C.unitary.bar w = w) :
    ∃ a ∈ C.K.subgroup, ∃ b ∈ C.K.subgroup, ((C.matrixUnit (a * g * b)).val w).IsDiag ∧
      ∀ z, z ≠ w → (C.matrixUnit a).val z = 1 ∧ (C.matrixUnit b).val z = 1 := by
  let d := (C.unitary.fixedConj w hw).toRingHom
  have hsim : (C.matrixUnit g).val w *
      AntidiagonalCartan.adjoint Fin.revPerm d ((C.matrixUnit g).val w) =
        C.scalar (C.multiplier g : S) w • 1 := by
    rw [← C.adjoint_fixed _ hw]
    exact C.matrixUnit_mul_adjoint_at g w
  obtain ⟨U, V, hU, hV, hdiag⟩ :=
    AntidiagonalCartan.antidiagonalCartan (v := ValuativeRel.valuation (C.unitary.B w))
      (r := Fin.revPerm) (c := d) (fun i => Fin.rev_rev i) revPerm_fixed_unique
      (C.fixedConj_fixedConj hw) (C.valuation_fixedConj_le_one hw) _ _
      (C.scalar_multiplier_ne_zero g w) hsim
  obtain ⟨a, ha, haw, harest⟩ := C.exists_K_of_fixed hw U hU
  obtain ⟨b, hb, hbw, hbrest⟩ := C.exists_K_of_fixed hw V hV
  refine ⟨a, ha, b, hb, ?_, fun z hz => ⟨harest z hz, hbrest z hz⟩⟩
  simp only [map_mul, Units.val_mul, Pi.mul_apply, haw, hbw]
  exact hdiag

/-- An integral matrix at a split index, extended by its inverse adjoint at the conjugate
index and by one elsewhere, lies in the level. -/
theorem exists_K_of_split {w : C.unitary.W} (hw : C.unitary.bar w ≠ w)
    (k : Matrix.GeneralLinearGroup (Fin n) (C.unitary.B w))
    (hk : ∀ i j, k.val i j ∈ (C.unitary.localData w).Integers)
    (hki : ∀ i j, k⁻¹.val i j ∈ (C.unitary.localData w).Integers) :
    ∃ x ∈ C.K.subgroup, (C.matrixUnit x).val w = k.val ∧
      ∀ z, z ≠ w → z ≠ C.unitary.bar w → (C.matrixUnit x).val z = 1 := by
  classical
  let M : Matrix (Fin n) (Fin n) (C.unitary.B (C.unitary.bar w)) :=
    Matrix.of fun p q => (C.unitary.c w).symm (k⁻¹.val q.rev p.rev)
  let A : C.unitary.R :=
    Function.update (Function.update (1 : C.unitary.R) w k.val) (C.unitary.bar w) M
  have hAw : A w = k.val := by
    change Function.update (Function.update (1 : C.unitary.R) w k.val) (C.unitary.bar w) M w =
      k.val
    rw [Function.update_of_ne (Ne.symm hw), Function.update_self]
  have hAbar : A (C.unitary.bar w) = M := by
    change Function.update (Function.update (1 : C.unitary.R) w k.val) (C.unitary.bar w) M
      (C.unitary.bar w) = M
    rw [Function.update_self]
  have hAz (z : C.unitary.W) (hz : z ≠ w) (hz' : z ≠ C.unitary.bar w) : A z = 1 := by
    change Function.update (Function.update (1 : C.unitary.R) w k.val) (C.unitary.bar w) M z =
      1
    rw [Function.update_of_ne hz', Function.update_of_ne hz]
    rfl
  have hadj : C.adjoint A w = k⁻¹.val := by
    ext i j
    rw [C.adjoint_entry, hAbar]
    simp only [M, Matrix.of_apply, RingEquiv.apply_symm_apply, Fin.rev_rev]
  have hPw : (A * C.adjoint A) w = 1 := by
    rw [Pi.mul_apply, hAw, hadj, Units.mul_inv]
  have hself : C.adjoint (A * C.adjoint A) = A * C.adjoint A := by
    rw [C.adjoint.apply_mul, C.adjoint.apply_apply]
  have hPbar := C.eq_one_at_bar hself hPw
  have hA : A * C.adjoint A = 1 := by
    funext z
    by_cases hz : z = w
    · subst hz
      exact hPw
    by_cases hz' : z = C.unitary.bar w
    · subst hz'
      exact hPbar
    have h1 : C.unitary.bar z ≠ w := fun h =>
      hz' (by rw [← h, C.unitary.bar_involutive z])
    have h2 : C.unitary.bar z ≠ C.unitary.bar w := fun h =>
      hz (C.unitary.bar_involutive.injective h)
    rw [Pi.mul_apply, hAz z hz hz', C.adjoint_eq_one_of (hAz _ h1 h2), one_mul]
    rfl
  have hint : A ∈ C.unitary.order := by
    intro z i j
    by_cases hz : z = w
    · subst hz
      rw [hAw]
      exact hk i j
    by_cases hz' : z = C.unitary.bar w
    · subst hz'
      rw [hAbar]
      simp only [M, Matrix.of_apply]
      refine (Valuation.mem_integer_iff _ _).mpr ?_
      refine (Langlands.LocalField.valuation_le_one_map_iff (C.unitary.c w).symm
        (C.unitary.continuous_c_symm w) (C.unitary.continuous_c w) _).mpr ?_
      exact (Valuation.mem_integer_iff _ _).mp (hki _ _)
    · rw [hAz z hz hz']
      exact C.one_mem_integers z i j
  exact ⟨C.ofIsometry A hA, C.ofIsometry_mem_K A hA hint, hAw, hAz⟩

/-- Apply the general linear Cartan decomposition at a split index. -/
theorem reduce_split (g : C.G) {w : C.unitary.W} (hw : C.unitary.bar w ≠ w) :
    ∃ a ∈ C.K.subgroup, ∃ b ∈ C.K.subgroup, ((C.matrixUnit (a * g * b)).val w).IsDiag ∧
      ∀ z, z ≠ w → z ≠ C.unitary.bar w →
        (C.matrixUnit a).val z = 1 ∧ (C.matrixUnit b).val z = 1 := by
  let U := C.matrixUnit g
  let X : Matrix.GeneralLinearGroup (Fin n) (C.unitary.B w) :=
    ⟨U.val w, U.inv w, congrFun U.val_inv w, congrFun U.inv_val w⟩
  obtain ⟨ϖ, hϖ⟩ := GeneralLinear.Iwasawa.exists_isUniformizingElement (C.unitary.B w)
  obtain ⟨lam, -, k₁, hk₁, k₂, hk₂, hX⟩ := GeneralLinear.Cartan.exists_cartan hϖ n X
  have lift (k : Matrix.GeneralLinearGroup (Fin n) (C.unitary.B w))
      (hk : k ∈ GeneralLinear.Iwasawa.integralRange (ValuativeRel.valuation (C.unitary.B w)) n) :=
    C.exists_K_of_split hw k (GeneralLinear.Cartan.entry_mem_of_mem hk)
      (GeneralLinear.Cartan.entry_mem_of_mem (inv_mem hk))
  obtain ⟨a, ha, haw, harest⟩ := lift k₁⁻¹ (inv_mem hk₁)
  obtain ⟨b, hb, hbw, hbrest⟩ := lift k₂⁻¹ (inv_mem hk₂)
  refine ⟨a, ha, b, hb, ?_, fun z hz hzc => ⟨harest z hz hzc, hbrest z hz hzc⟩⟩
  have he : k₁⁻¹ * X * k₂⁻¹ = GeneralLinear.Iwasawa.torus ϖ lam := by
    rw [hX]
    group
  have hm := congrArg
    (fun M : Matrix.GeneralLinearGroup (Fin n) (C.unitary.B w) => M.val) he
  simp only [Units.val_mul, GeneralLinear.Iwasawa.torus_val] at hm
  simp only [map_mul, Units.val_mul, Pi.mul_apply, haw, hbw]
  change ((k₁⁻¹).val * X.val * (k₂⁻¹).val).IsDiag
  rw [hm]
  exact Matrix.isDiag_diagonal _

/-- Diagonalize at every index, with both factors in the hyperspecial level. -/
theorem exists_diagonal (g : C.G) :
    ∃ a ∈ C.K.subgroup, ∃ b ∈ C.K.subgroup,
      ∀ w, ((C.matrixUnit (a * g * b)).val w).IsDiag := by
  classical
  have : Fintype C.unitary.W := Fintype.ofFinite _
  suffices reduce : ∀ s : Finset C.unitary.W, (∀ w, C.unitary.bar w ∈ s ↔ w ∈ s) →
      ∀ g : C.G, (∀ w ∉ s, ((C.matrixUnit g).val w).IsDiag) →
        ∃ a ∈ C.K.subgroup, ∃ b ∈ C.K.subgroup,
          ∀ w, ((C.matrixUnit (a * g * b)).val w).IsDiag by
    exact reduce Finset.univ (fun _ => by simp) g (fun w h => (h (Finset.mem_univ w)).elim)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs g hg
    rcases s.eq_empty_or_nonempty with rfl | ⟨q, hqs⟩
    · refine ⟨1, one_mem _, 1, one_mem _, fun w => ?_⟩
      simpa only [one_mul, mul_one] using hg w (Finset.notMem_empty w)
    have hstep : ∃ a ∈ C.K.subgroup, ∃ b ∈ C.K.subgroup,
        ((C.matrixUnit (a * g * b)).val q).IsDiag ∧
        ∀ z, z ≠ q → z ≠ C.unitary.bar q →
          (C.matrixUnit a).val z = 1 ∧ (C.matrixUnit b).val z = 1 := by
      by_cases hq : C.unitary.bar q = q
      · obtain ⟨a, ha, b, hb, hdiag, hrest⟩ := C.reduce_fixed g hq
        exact ⟨a, ha, b, hb, hdiag, fun z hz _ => hrest z hz⟩
      · exact C.reduce_split g hq
    obtain ⟨a, ha, b, hb, hdiag, hrest⟩ := hstep
    let s' := (s.erase q).erase (C.unitary.bar q)
    have hs' : s' ⊂ s :=
      Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset _ _) (Finset.erase_ssubset hqs)
    have hrev : Function.Involutive C.unitary.bar := C.unitary.bar_involutive
    have hstab (z : C.unitary.W) : C.unitary.bar z ∈ s' ↔ z ∈ s' := by
      have he : C.unitary.bar z = q ↔ z = C.unitary.bar q :=
        ⟨fun h => by rw [← h, hrev z], fun h => by rw [h, hrev q]⟩
      simp only [s', Finset.mem_erase, ne_eq, hrev.injective.eq_iff, he, hs]
      tauto
    have hdiag' (z : C.unitary.W) (hz : z ∉ s') :
        ((C.matrixUnit (a * g * b)).val z).IsDiag := by
      by_cases hzq : z = q
      · rwa [hzq]
      by_cases hzc : z = C.unitary.bar q
      · rw [hzc]
        exact C.isDiag_bar (a * g * b) hdiag
      have hzs : z ∉ s := fun h => hz (by simp [s', hzq, hzc, h])
      obtain ⟨haz, hbz⟩ := hrest z hzq hzc
      simp only [map_mul, Units.val_mul, Pi.mul_apply, haz, hbz, one_mul, mul_one]
      exact hg z hzs
    obtain ⟨a', ha', b', hb', hdone⟩ := ih s' hs' hstab (a * g * b) hdiag'
    exact ⟨a' * a, mul_mem ha' ha, b * b', mul_mem hb hb', by
      simpa only [mul_assoc] using hdone⟩

/-- **Cartan decomposition**: every similitude lies in a double coset of a diagonal one. -/
theorem cartan (g : C.G) :
    ∃ k₁ ∈ C.K.subgroup, ∃ t ∈ C.T, ∃ k₂ ∈ C.K.subgroup, g = k₁ * t * k₂ := by
  obtain ⟨a, ha, b, hb, hdiag⟩ := C.exists_diagonal g
  refine ⟨a⁻¹, inv_mem ha, a * g * b, ?_, b⁻¹, inv_mem hb, by group⟩
  rw [C.mem_T_iff]
  intro i j hij
  funext w
  exact hdiag w hij

end SimilitudeModel

end Langlands.BaseChange.Unitary
