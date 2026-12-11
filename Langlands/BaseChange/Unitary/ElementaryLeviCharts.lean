import Langlands.BaseChange.Unitary.SimilitudeComponentSource
import Langlands.BaseChange.Unitary.SimilitudeElementaryDescent
import Langlands.BaseChange.Unitary.OrbitMassTransport
import Langlands.BaseChange.Unitary.KottwitzFixedPoint
import Langlands.BaseChange.RegularCommutantBaseChange
import Langlands.TraceFormula.DivisionAlgebraRationalConjugacy

/-! # Coefficient charts of the Levi levels of elementary parameters -/

noncomputable section

open Langlands.Shimura (CompactOpenLevel)

namespace Langlands.BaseChange.Unitary

section Matrix

variable {k : Type*} [Field k] {n : ℕ}

/-- Two conjugations agreeing on a regular semisimple matrix agree on its commutant. -/
theorem conj_eq_of_commute_regular {a a' b : Matrix (Fin n) (Fin n) k}
    (ha : a.charpoly.Separable) (hb : Commute b a) {Q₁ Q₂ : (Matrix (Fin n) (Fin n) k)ˣ}
    (h₁ : (Q₁ : Matrix (Fin n) (Fin n) k) * a * ((Q₁⁻¹ : (Matrix (Fin n) (Fin n) k)ˣ) : Matrix (Fin n) (Fin n) k) = a')
    (h₂ : (Q₂ : Matrix (Fin n) (Fin n) k) * a * ((Q₂⁻¹ : (Matrix (Fin n) (Fin n) k)ˣ) : Matrix (Fin n) (Fin n) k) = a') :
    (Q₁ : Matrix (Fin n) (Fin n) k) * b * ((Q₁⁻¹ : (Matrix (Fin n) (Fin n) k)ˣ) : Matrix (Fin n) (Fin n) k) =
      (Q₂ : Matrix (Fin n) (Fin n) k) * b * ((Q₂⁻¹ : (Matrix (Fin n) (Fin n) k)ˣ) : Matrix (Fin n) (Fin n) k) := by
  obtain ⟨c, rfl⟩ := exists_eq_sum_pow_of_commute a ha b hb
  have key (Q : (Matrix (Fin n) (Fin n) k)ˣ)
      (hQ : (Q : Matrix (Fin n) (Fin n) k) * a * ((Q⁻¹ : (Matrix (Fin n) (Fin n) k)ˣ) : Matrix (Fin n) (Fin n) k) = a') :
      (Q : Matrix (Fin n) (Fin n) k) * (∑ i, c i • a ^ (i : ℕ)) *
          ((Q⁻¹ : (Matrix (Fin n) (Fin n) k)ˣ) : Matrix (Fin n) (Fin n) k) =
        ∑ i, c i • a' ^ (i : ℕ) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, ← hQ, Units.conj_pow]
  rw [key Q₁ h₁, key Q₂ h₂]

/-- A block diagonal matrix commutes with a diagonal matrix constant on the blocks. -/
theorem commute_diagonal_of_mem_leviSubgroup {B : GeneralLinear.BlockShape n}
    {g : GeneralLinear n k} (hg : g ∈ B.leviSubgroup k) {d : Fin n → k}
    (hd : ∀ i j, B.coordinateBlock i = B.coordinateBlock j → d i = d j) :
    Commute (g : Matrix (Fin n) (Fin n) k) (Matrix.diagonal d) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : B.coordinateBlock i = B.coordinateBlock j
  · rw [hd i j hij, mul_comm]
  · rw [B.apply_eq_zero_of_mem_leviSubgroup hg hij, zero_mul, mul_zero]

end Matrix

namespace UnramifiedUnitaryDatum

variable {n : ℕ} (E : UnramifiedUnitaryDatum n)

/-- Componentwise equal characteristic polynomials of a regular semisimple element give
ambient conjugacy. -/
theorem exists_conj_of_charpoly_eq {a b : E.H} (ha : E.IsRegularSemisimple a)
    (hab : ∀ w, (a.val w).charpoly = (b.val w).charpoly) :
    ∃ h : E.H, MulAut.conj h a = b := by
  have hw (w : E.W) : ∃ z : Matrix.GeneralLinearGroup (Fin n) (E.B w),
      z⁻¹ * MulEquiv.piUnits a w * z = MulEquiv.piUnits b w :=
    TraceFormula.exists_generalLinear_conj_of_charpoly_eq (ha w) (hab w)
  choose z hz using hw
  refine ⟨MulEquiv.piUnits.symm fun w => (z w)⁻¹, ?_⟩
  apply MulEquiv.piUnits.injective
  funext w
  rw [MulAut.conj_apply, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
  simpa only [Pi.mul_apply, Pi.inv_apply, inv_inv] using hz w

/-- Conjugation in the ambient unit group preserves the componentwise characteristic
polynomials. -/
theorem charpoly_conj (h a : E.H) (w : E.W) :
    ((MulAut.conj h a).val w).charpoly = (a.val w).charpoly := by
  rw [← Matrix.charpoly_units_conj (MulEquiv.piUnits h w) (a.val w), ← Matrix.coe_units_inv]
  rfl

end UnramifiedUnitaryDatum

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum F n)

theorem matrixUnit_baseChange_val (g : D.base.G) (w : D.upper.unitary.W) :
    (D.upper.matrixUnit (D.baseChange g)).val w =
      ((D.base.matrixUnit g).val (D.componentSource w)).map (D.componentExtend w) := by
  ext i j
  exact D.coefficientExtend_apply _ w

/-- Equal characteristic polynomials after base change give equal characteristic
polynomials over the base factors. -/
theorem charpoly_eq_of_baseChange {g g' : D.base.G}
    (h : ∀ w, ((D.upper.matrixUnit (D.baseChange g)).val w).charpoly =
      ((D.upper.matrixUnit (D.baseChange g')).val w).charpoly) (v : D.base.unitary.W) :
    ((D.base.matrixUnit g).val v).charpoly = ((D.base.matrixUnit g').val v).charpoly := by
  obtain ⟨w, rfl⟩ := D.componentSource_surjective v
  have hw := h w
  rw [matrixUnit_baseChange_val, matrixUnit_baseChange_val, Matrix.charpoly_map,
    Matrix.charpoly_map] at hw
  exact Polynomial.map_injective _ (D.componentExtend w).injective hw

theorem multiplier_baseChange (g : D.base.G) :
    D.upper.multiplier (D.baseChange g) =
      Units.map (algebraMap F D.extension.L).toMonoidHom (D.base.multiplier g) :=
  rfl

end UnramifiedSimilitudeDatum

namespace ElementaryLeviLevel

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] {D : UnramifiedSimilitudeDatum F n}
  {p : SimilitudeElementaryParameter D}
  {KF : CompactOpenLevel D.base.G} {KL : CompactOpenLevel D.upper.G}
  {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
  (L : ElementaryLeviLevel (A := A) p KF KL)

attribute [local instance] ElementaryLeviLevel.field ElementaryLeviLevel.commRing

/-- The coefficient chart of the upper ambient group in the factor `w`. -/
def ambientChart (w : D.upper.unitary.W) :
    D.upper.H →* GeneralLinear n (L.coefficientField w) :=
  (Units.map (RingHom.mapMatrix (L.coefficientMap w)).toMonoidHom).comp
    ((Pi.evalMonoidHom (fun w => (Matrix (Fin n) (Fin n) (D.upper.unitary.B w))ˣ) w).comp
      MulEquiv.piUnits.toMonoidHom)

theorem ambientChart_apply (w : D.upper.unitary.W) (h : D.upper.H) :
    L.ambientChart w h =
      Units.map (RingHom.mapMatrix (L.coefficientMap w)).toMonoidHom (MulEquiv.piUnits h w) :=
  rfl

theorem val_ambientChart (w : D.upper.unitary.W) (h : D.upper.H) :
    (L.ambientChart w h).val =
      (h.val w).map (L.coefficientMap w) :=
  rfl

theorem ambientChart_injective {h h' : D.upper.H}
    (hh : ∀ w, L.ambientChart w h = L.ambientChart w h') : h = h' := by
  apply Units.ext
  funext w
  have h1 := congrArg Units.val (hh w)
  rw [val_ambientChart, val_ambientChart] at h1
  exact Matrix.map_injective (L.coefficientMap w).injective h1

/-- The block matrix chart of the large group, as a map to the general linear group. -/
def levelChart (w : D.upper.unitary.W) : A →* GeneralLinear n (L.coefficientField w) :=
  ((p.upper.shape.blocks w).leviSubgroup (L.coefficientField w)).subtype.comp (L.matrixChart w)

theorem levelChart_apply (w : D.upper.unitary.W) (a : A) :
    L.levelChart w a = (L.matrixChart w a).val :=
  rfl

theorem levelChart_mem (w : D.upper.unitary.W) (a : A) :
    L.levelChart w a ∈ (p.upper.shape.blocks w).leviSubgroup (L.coefficientField w) :=
  (L.matrixChart w a).property

theorem matrixChart_fixedL (m : p.leviL) (w : D.upper.unitary.W) :
    L.levelChart w (L.fixedL m : A) = L.ambientChart w (D.upper.matrixUnit m.val) :=
  L.matrix_fixed m w

theorem coe_fixedF_eq (m : p.leviF) :
    ∃ x : p.leviL, x.val = D.baseChange m.val ∧ ((L.fixedF m : L.level.G) : A) = L.fixedL x := by
  obtain ⟨x, hx, hfx⟩ := L.extend m
  exact ⟨x, hx, by rw [hfx]; rfl⟩

theorem matrixChart_fixedF (m : p.leviF) (w : D.upper.unitary.W) :
    L.levelChart w (L.fixedF m : A) =
      L.ambientChart w (D.upper.matrixUnit (D.baseChange m.val)) := by
  obtain ⟨x, hx, hfx⟩ := L.coe_fixedF_eq m
  rw [hfx, matrixChart_fixedL, hx]

theorem multiplierChart_fixedF (m : p.leviF) :
    L.multiplierChart (L.fixedF m : A) =
      Units.map L.multiplierMap.toMonoidHom (D.upper.multiplier (D.baseChange m.val)) := by
  obtain ⟨x, hx, hfx⟩ := L.coe_fixedF_eq m
  rw [hfx, L.multiplier_fixed, hx]

include L in
theorem action_mem_leviL_iff (z : D.upper.G) : D.action z ∈ p.leviL ↔ z ∈ p.leviL := by
  constructor
  · intro hz
    have h := mulAut_inv_mem D.cyclic.pos D.action_period L.action_mem_leviL _ hz
    rwa [← MulAut.mul_apply, inv_mul_cancel, MulAut.one_apply] at h
  · exact L.action_mem_leviL z

/-- The cyclic generator restricted to the upper Levi. -/
def leviAction : MulAut p.leviL := restrictAut D.action p.leviL L.action_mem_leviL_iff

theorem fixedL_leviAction (m : p.leviL) :
    L.fixedL (L.leviAction m) = L.level.theta L.twist (L.fixedL m) := by
  obtain ⟨x, hx, hfx⟩ := L.action m
  have hxm : x = L.leviAction m := Subtype.ext hx
  rw [← hxm, hfx]

/-- The ordered norm of a Levi element corresponds to Kottwitz's norm. -/
theorem exists_fixedL_norm (m : p.leviL) :
    ∃ y : p.leviL, y.val = D.norm m.val ∧ L.fixedL y = L.level.norm L.twist (L.fixedL m) := by
  refine ⟨orderedNorm L.leviAction D.degree m, ?_, ?_⟩
  · exact orderedNorm_hom p.leviL.subtype L.leviAction D.action (fun _ => rfl) D.degree m
  · have h : L.level.norm L.twist (L.fixedL m) =
        orderedNorm (L.level.theta L.twist) L.level.l (L.fixedL m) := rfl
    rw [h, L.degree_eq]
    exact orderedNorm_hom L.fixedL.toMulEquiv.toMonoidHom L.leviAction (L.level.theta L.twist)
      L.fixedL_leviAction D.degree m

include L in
theorem norm_mul_upper (m : p.leviL) :
    D.norm (m.val * p.upper.t.val) = D.norm m.val * D.baseChange p.base.t.val := by
  rw [← p.norm_eq]
  exact orderedNorm_mul_central D.action L.action_mem_leviL
    (mulAut_inv_mem D.cyclic.pos D.action_period L.action_mem_leviL) p.commute_upper D.degree
    m.property

/-- The coefficient chart of the base change of the base cocharacter is diagonal. -/
theorem val_ambientChart_baseChange_t (w : D.upper.unitary.W) :
    (L.ambientChart w (D.upper.matrixUnit (D.baseChange p.base.t.val))).val =
      Matrix.diagonal fun i => L.coefficientMap w
        ((D.upper.componentUnit (Units.map (algebraMap F D.extension.L) p.uniformizer) w ^
          p.extendedWeight w i : (D.upper.unitary.B w)ˣ) : D.upper.unitary.B w) := by
  ext i j
  have h := congrArg
    (fun g : GeneralLinear n D.upper.M => (g : Matrix (Fin n) (Fin n) D.upper.M) i j w)
    p.linearMatrix_baseChange
  simp only [SimilitudeModel.linearMatrix_apply, SimilitudeModel.uniformizerDiagonal_apply] at h
  rw [val_ambientChart, Matrix.map_apply, h, Matrix.diagonal_apply]
  split_ifs <;> simp

/-- The Levi charts commute with the base change of the base cocharacter. -/
theorem commute_matrixChart_baseChange (a : A) (w : D.upper.unitary.W) :
    Commute (L.levelChart w a).val
      (L.ambientChart w (D.upper.matrixUnit (D.baseChange p.base.t.val))).val := by
  rw [L.val_ambientChart_baseChange_t]
  refine commute_diagonal_of_mem_leviSubgroup (L.levelChart_mem w a) fun i j hij => ?_
  simp only [(p.extendedWeight_eq_iff w i j).mpr hij]

theorem commute_matrixChart_baseChange_units (a : A) (w : D.upper.unitary.W) :
    Commute (L.levelChart w a)
      (L.ambientChart w (D.upper.matrixUnit (D.baseChange p.base.t.val))) :=
  Units.ext (L.commute_matrixChart_baseChange a w).eq

/-- Kottwitz's norm formula read in the coefficient charts. -/
theorem chart_norm_eq {m₀ : p.leviF} {m₁ : p.leviL} {c : A}
    (hc : L.level.correspondsThrough L.twist (L.fixedF m₀) (L.fixedL m₁) c) (w : D.upper.unitary.W) :
    L.ambientChart w (D.upper.matrixUnit (D.norm m₁.val)) =
      L.levelChart w c *
        L.ambientChart w (D.upper.matrixUnit (D.baseChange m₀.val)) *
        (L.levelChart w c)⁻¹ := by
  obtain ⟨y, hy, hfy⟩ := L.exists_fixedL_norm m₁
  have hn := ((kottwitzFixedPointCorrespondence L.level L.twist).1 _ _ c hc).1
  rw [← hy, ← matrixChart_fixedL, hfy, hn, map_mul, map_mul, map_inv, ← L.matrixChart_fixedF]

/-- The norm formula for the elements of the elementary sets. -/
theorem chart_norm_mul_eq {m₀ : p.leviF} {m₁ : p.leviL} {c : A}
    (hc : L.level.correspondsThrough L.twist (L.fixedF m₀) (L.fixedL m₁) c) (w : D.upper.unitary.W) :
    L.ambientChart w (D.upper.matrixUnit (D.norm (m₁.val * p.upper.t.val))) =
      L.levelChart w c *
        L.ambientChart w
          (D.upper.matrixUnit (D.baseChange (m₀.val * p.base.t.val))) *
        (L.levelChart w c)⁻¹ := by
  have hC := (L.commute_matrixChart_baseChange_units c w).inv_left
  rw [L.norm_mul_upper]
  simp only [map_mul]
  rw [L.chart_norm_eq hc w]
  simp only [mul_assoc, hC.eq]

set_option maxHeartbeats 1000000 in
theorem multiplierMap_norm_eq {m₀ : p.leviF} {m₁ : p.leviL} {c : A}
    (hc : L.level.correspondsThrough L.twist (L.fixedF m₀) (L.fixedL m₁) c) :
    Units.map L.multiplierMap.toMonoidHom (D.upper.multiplier (D.norm m₁.val)) =
      Units.map L.multiplierMap.toMonoidHom
        (D.upper.multiplier (D.baseChange m₀.val)) := by
  obtain ⟨y, hy, hfy⟩ := L.exists_fixedL_norm m₁
  have hn := ((kottwitzFixedPointCorrespondence L.level L.twist).1 _ _ c hc).1
  have h1 : L.multiplierChart (L.fixedL y : A) =
      Units.map L.multiplierMap.toMonoidHom (D.upper.multiplier (D.norm m₁.val)) :=
    (L.multiplier_fixed y).trans
      (congrArg (fun z => Units.map L.multiplierMap.toMonoidHom (D.upper.multiplier z)) hy)
  have h3 : L.multiplierChart (L.fixedL y : A) = L.multiplierChart (L.fixedF m₀ : A) := by
    rw [hfy, hn, map_mul, map_mul, map_inv]
    exact mul_inv_cancel_comm _ _
  exact h1.symm.trans (h3.trans (L.multiplierChart_fixedF m₀))

/-- The multipliers of the elements of the two elementary sets match under the scalar norm. -/
theorem multiplier_norm_mul_eq {m₀ : p.leviF} {m₁ : p.leviL} {c : A}
    (hc : L.level.correspondsThrough L.twist (L.fixedF m₀) (L.fixedL m₁) c) :
    D.scalarNorm (D.upper.multiplier (m₁.val * p.upper.t.val)) =
      D.base.multiplier (m₀.val * p.base.t.val) := by
  have : Nontrivial D.extension.L :=
    Module.finrank_pos_iff.mp (D.cyclic.2.1.symm ▸ D.cyclic.pos)
  apply Units.map_injective (f := (L.multiplierMap.comp (algebraMap F D.extension.L)).toMonoidHom)
    (L.multiplierMap_injective.comp (algebraMap F D.extension.L).injective)
  have e (x : Fˣ) : Units.map (L.multiplierMap.comp (algebraMap F D.extension.L)).toMonoidHom x =
      Units.map L.multiplierMap.toMonoidHom (Units.map (algebraMap F D.extension.L).toMonoidHom x) :=
    rfl
  rw [e, e, ← D.norm_multiplier, L.norm_mul_upper, ← D.multiplier_baseChange]
  simp only [map_mul]
  rw [L.multiplierMap_norm_eq hc]

/-- The corresponding elements of the two elementary sets have equal characteristic
polynomials after base change. -/
theorem charpoly_norm_mul_eq {m₀ : p.leviF} {m₁ : p.leviL} {c : A}
    (hc : L.level.correspondsThrough L.twist (L.fixedF m₀) (L.fixedL m₁) c) (w : D.upper.unitary.W) :
    ((D.upper.matrixUnit (D.norm (m₁.val * p.upper.t.val))).val w).charpoly =
      ((D.upper.matrixUnit
        (D.baseChange (m₀.val * p.base.t.val))).val w).charpoly := by
  have h := congrArg (fun g : GeneralLinear n (L.coefficientField w) =>
    (g : Matrix (Fin n) (Fin n) (L.coefficientField w)).charpoly) (L.chart_norm_mul_eq hc w)
  simp only [Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj, val_ambientChart,
    Matrix.charpoly_map] at h
  exact Polynomial.map_injective _ (L.coefficientMap w).injective h

/-- A regular element is stably conjugate to an element `m t` of the ordinary elementary set
exactly when it is a norm of a corresponding element `m' u` of the twisted elementary set. -/
theorem isNormOf_iff_isStablyConjugate {m₀ : p.leviF} {m₁ : p.leviL} {c : A}
    (hc : L.level.correspondsThrough L.twist (L.fixedF m₀) (L.fixedL m₁) c) {γ : D.base.G}
    (hγ : D.base.IsRegularSemisimple γ) :
    D.IsNormOf γ (m₁.val * p.upper.t.val) ↔
      D.base.IsStablyConjugate γ (m₀.val * p.base.t.val) := by
  rw [UnramifiedSimilitudeDatum.IsNormOf, SimilitudeModel.IsStablyConjugate,
    L.multiplier_norm_mul_eq hc]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h, hh⟩
    refine D.base.unitary.exists_conj_of_charpoly_eq hγ fun v => ?_
    refine D.charpoly_eq_of_baseChange (fun w => ?_) v
    rw [← L.charpoly_norm_mul_eq hc w, ← hh, UnramifiedUnitaryDatum.charpoly_conj]
  · rintro ⟨h, hh⟩
    refine D.upper.unitary.exists_conj_of_charpoly_eq (D.regular_baseChange hγ) fun w => ?_
    rw [L.charpoly_norm_mul_eq hc w, D.baseChange_matrixUnit, D.baseChange_matrixUnit, ← hh,
      MulAut.conj_apply, map_mul, map_mul, map_inv, ← MulAut.conj_apply,
      UnramifiedUnitaryDatum.charpoly_conj]

end ElementaryLeviLevel

end Langlands.BaseChange.Unitary
