import Langlands.Endoscopy.Classification.BinaryOrbitGeometry
import Mathlib.Topology.Algebra.IsOpenUnits

/-! # Compact tests defined by the trace and determinant -/

noncomputable section
namespace Langlands.Endoscopy.Classification.BinaryGL
open GeneralLinear HarmonicAnalysis BaseChange.TwistedVanDijk
open scoped Classical
universe u

variable {E : Type u} [Field E] [ValuativeRel E]
local notation "ν" => ValuativeRel.valuation E
local notation "Mat" => Matrix (Fin 2) (Fin 2) E

/-- The integral matrix locus for a subset of the multiplicative group. -/
def matrixTestSet (P : Set Eˣ) : Set (Matrix (Fin 2) (Fin 2) E) :=
  ((ν).integer : Set E).matrix ∩
    ({A | ν A.trace = 1} ∩ (fun A => A.det / A.trace ^ 2) ⁻¹' (Units.val '' P))

section Topology
variable [TopologicalSpace E] [IsNonarchimedeanLocalField E]

theorem clopen_sphere : IsClopen {x : E | ν x = 1} := by
  simpa only [Valuation.restrict_eq_one_iff] using (ν).isClopen_sphere (r := 1) one_ne_zero

theorem test_topology (P : Set Eˣ) (ho : IsOpen P) (hc : IsCompact P) :
    IsOpen (matrixTestSet P) ∧ IsCompact (matrixTestSet P) := by
  have := LocalFieldTopology.t2Space E
  have ht : IsClopen {A : Mat | ν A.trace = 1} := clopen_sphere.preimage continuous_id.matrix_trace
  have hs : IsClopen (Units.val '' P) :=
    ⟨(hc.image Units.continuous_val).isClosed, IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap _ ho⟩
  have hf : ContinuousOn (fun A : Mat => A.det / A.trace ^ 2) {A | ν A.trace = 1} := by
    refine continuous_id.matrix_det.continuousOn.div (continuous_id.matrix_trace.pow 2).continuousOn ?_
    intro A hA
    apply pow_ne_zero
    intro he
    exact zero_ne_one ((map_zero (ν)).symm.trans (he ▸ (show ν A.trace = 1 from hA)))
  have hi := hf.preimage_isClopen_of_isClopen ht hs
  exact ⟨(LocalFieldData.ofInstances E).isOpen_integers.matrix.inter hi.isOpen,
    (LocalFieldData.ofInstances E).isCompact_integers.matrix.inter_right hi.isClosed⟩

theorem test_compact (P : Set Eˣ) (ho : IsOpen P) (hc : IsCompact P) :
    IsCompact ((Units.val : GeneralLinear 2 E → Mat) ⁻¹' matrixTestSet P) := by
  have hi : ContinuousOn (fun A : Mat => (A, MulOpposite.op A⁻¹)) (matrixTestSet P) := by
    refine continuousOn_id.prodMk (MulOpposite.continuous_op.comp_continuousOn ?_)
    intro A hA
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_matrix_inv
    simp only [Ring.inverse_eq_inv']
    apply continuousAt_inv₀
    obtain ⟨x, _, hx⟩ := hA.2.2
    intro h
    exact x.ne_zero (hx.trans (by simp [h]))
  rw [Units.isInducing_embedProduct.isCompact_iff]
  convert ((test_topology P ho hc).2.image_of_continuousOn hi) using 1
  ext y
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g.val, hg, by simp [Units.embedProduct, Matrix.coe_units_inv]⟩
  · rintro ⟨A, hA, rfl⟩
    have hn : A.det ≠ 0 := by
      obtain ⟨x, _, hx⟩ := hA.2.2
      intro h
      exact x.ne_zero (hx.trans (by simp [h]))
    let g := Matrix.GeneralLinearGroup.mkOfDetNeZero A hn
    refine ⟨g, hA, ?_⟩
    change (g.val, MulOpposite.op (g⁻¹).val) = (g.val, MulOpposite.op g.val⁻¹)
    rw [Matrix.coe_units_inv]

end Topology

theorem test_scalar {P : Set Eˣ} (a : Eˣ) (ha : ν a.val = 1) (g : GeneralLinear 2 E) :
    (scalar a * g).val ∈ matrixTestSet P ↔ g.val ∈ matrixTestSet P := by
  rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    ← Matrix.smul_eq_diagonal_mul]
  have h : a.val • g.val ∈ ((ν).integer : Set E).matrix ↔
      g.val ∈ ((ν).integer : Set E).matrix := by
    change (∀ i j, ν ((a.val • g.val) i j) ≤ 1) ↔ ∀ i j, ν (g.val i j) ≤ 1
    simp [map_mul, ha]
  simp only [matrixTestSet, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, h,
    Matrix.trace_smul, smul_eq_mul, Matrix.det_smul, map_mul, ha, one_mul,
    Fintype.card_fin, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 a.ne_zero)]

theorem test_conjugate {P : Set Eˣ} {k : GeneralLinear 2 E} (hk : k ∈ integralGL E 2)
    (g : GeneralLinear 2 E) : (k⁻¹ * g * k).val ∈ matrixTestSet P ↔ g.val ∈ matrixTestSet P := by
  have hm (l y : GeneralLinear 2 E) (hl : l ∈ integralGL E 2)
      (hy : y.val ∈ matrixTestSet P) : (l⁻¹ * y * l).val ∈ matrixTestSet P := by
    have hh := (GeneralLinearGroup.mem_integralSubgroup _ _ _).1 hl
    refine ⟨?_, ?_⟩
    · exact (ν).integer.matrix.mul_mem ((ν).integer.matrix.mul_mem hh.2 hy.1) hh.1
    · have ht : (l⁻¹ * y * l).val.trace = y.val.trace := Matrix.trace_units_conj' l _
      have hd : (l⁻¹ * y * l).val.det = y.val.det := by
        change (determinant (l⁻¹ * y * l)).val = (determinant y).val
        rw [map_mul, map_mul, map_inv, mul_comm (determinant l)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, ht, hd]
      exact hy.2
  exact ⟨fun h => by simpa [mul_assoc] using hm _ _ (inv_mem hk) h, hm _ _ hk⟩

theorem det_compact {k : GeneralLinear 2 E} (hk : k ∈ integralGL E 2) : ν (determinant k).val = 1 := by
  apply TorusConjugateIntegral.valuation_det_eq_one (m := 1) (k := k) (v := ν)
  rwa [Conductor.mem_integralSubgroup, ← GeneralLinearGroup.mem_integralSubgroup]

theorem test_twisted {P : Set Eˣ} {k : GeneralLinear 2 E} (hk : k ∈ integralGL E 2)
    (g : GeneralLinear 2 E) : (k⁻¹ * g * theta k).val ∈ matrixTestSet P ↔ g.val ∈ matrixTestSet P := by
  rw [twisted_eq, test_scalar _ _, test_conjugate hk]
  rw [Units.val_inv_eq_inv_val, map_inv₀, det_compact hk, inv_one]

/-- A scalar multiple of a compact open indicator, in the function space used by the trace. -/
theorem exists_indicator {X : Type*} [TopologicalSpace X] [T2Space X] (U : Set X)
    (ho : IsOpen U) (hc : IsCompact U) (z : ℂ) :
    ∃ f : SchwartzBruhat X, ∀ x, f x = if x ∈ U then z else 0 := by
  have hu : IsClopen U := ⟨hc.isClosed, ho⟩
  let g := LocallyConstant.charFn ℂ hu
  refine ⟨⟨fun x => z * g x, g.isLocallyConstant.comp (z * ·), ?_⟩, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact hc
    intro x hx
    by_contra hn
    exact hx (by change z * g x = 0; rw [show g x = 0 from (LocallyConstant.charFn_eq_zero _ _ _).2 hn, mul_zero])
  · intro x
    change z * g x = _
    split
    next h => rw [show g x = 1 from (LocallyConstant.charFn_eq_one _ _ _).2 h, mul_one]
    next h => rw [show g x = 0 from (LocallyConstant.charFn_eq_zero _ _ _).2 h, mul_zero]

/-- On the small shell, changing the coordinate by a factor within the shell radius of
one does not alter membership. -/
structure SmallShell (P : Set Eˣ) (t : Eˣ) : Prop where
  small : ν t.val < 1
  eq_val : ∀ x ∈ P, ν x.val = ν t.val
  stable : ∀ u : Eˣ, ν (u.val - 1) ≤ ν t.val → ∀ y, (y * u ∈ P ↔ y ∈ P)

variable {P : Set Eˣ} {t : Eˣ}

theorem SmallShell.lt (h : SmallShell P t) : ∀ x ∈ P, ν x.val < 1 :=
  fun x hx => (h.eq_val x hx).trans_lt h.small

theorem SmallShell.ratio (h : SmallShell P t) (a b : Eˣ) (hb : ν b.val = 1)
    (ha : ν a.val = ν t.val) :
    a.val * b.val / (a.val + b.val) ^ 2 ∈ Units.val '' P ↔ a / b ∈ P := by
  have ht := (ν).map_add_eq_of_lt_right ((ha.trans_lt h.small).trans_eq hb.symm)
  have hn : a.val + b.val ≠ 0 := by
    intro he
    rw [he, map_zero, hb] at ht
    exact zero_ne_one ht
  let d := Units.mk0 (a.val + b.val) hn
  have hu : ν ((d / b).val - 1) ≤ ν t.val := by
    rw [Units.val_div_eq_div_val, show d.val / b.val - 1 = a.val / b.val by
      change (a.val + b.val) / b.val - 1 = _
      rw [add_div, div_self b.ne_zero, add_sub_cancel_right], map_div₀, ha, hb, div_one]
  let x := a * b / (d * d)
  have he : x.val = a.val * b.val / (a.val + b.val) ^ 2 := by
    rw [sq, ← Units.val_mul]
    exact Units.val_div_eq_div_val _ _
  rw [← he, Set.mem_image]
  have hx : x * (d / b) * (d / b) = a / b := by
    unfold x
    rw [mul_assoc, div_mul_div_comm d b d b, div_mul_div_cancel, ← div_mul_div_comm, div_self', mul_one]

  rw [← hx, h.stable _ hu, h.stable _ hu]
  exact ⟨fun ⟨y,hy,heq⟩ => (Units.ext heq : y = x) ▸ hy, fun hx => ⟨x,hx,rfl⟩⟩

theorem SmallShell.diagonal (h : SmallShell P t) (a b : Eˣ) :
    (ν a.val ≤ 1 ∧ ν b.val ≤ 1 ∧ ν (a.val + b.val) = 1 ∧
      a.val * b.val / (a.val + b.val) ^ 2 ∈ Units.val '' P) ↔
      (ν b.val = 1 ∧ a / b ∈ P) ∨ (ν a.val = 1 ∧ b / a ∈ P) := by
  constructor
  · rintro ⟨ha,hb,ht,hp⟩
    have hab : ν a.val * ν b.val = ν t.val := by
      obtain ⟨x,hx,he⟩ := hp
      have hv := h.eq_val x hx
      rwa [he, map_div₀, map_mul, map_pow, ht, one_pow, div_one] at hv
    by_cases hb' : ν b.val = 1
    · rw [hb', mul_one] at hab
      exact Or.inl ⟨hb', (h.ratio a b hb' hab).1 hp⟩
    have ha' : ν a.val = 1 := by
      by_contra hn
      exact (not_lt_of_ge (ht.ge.trans ((ν).map_add a.val b.val)))
        (max_lt (lt_of_le_of_ne ha hn) (lt_of_le_of_ne hb hb'))
    rw [ha', one_mul] at hab
    rw [mul_comm, add_comm] at hp
    exact Or.inr ⟨ha', (h.ratio b a ha' hab).1 hp⟩
  · have key (c d : Eˣ) (hd : ν d.val = 1) (hc : c / d ∈ P) := by
      have hv := h.eq_val _ hc
      rw [Units.val_div_eq_div_val, map_div₀, hd, div_one] at hv
      have hl := hv.trans_lt h.small
      exact And.intro hl.le (And.intro (((ν).map_add_eq_of_lt_right (hl.trans_eq hd.symm)).trans hd)
        ((h.ratio c d hd hv).2 hc))
    rintro (⟨hb,hp⟩ | ⟨ha,hp⟩)
    · exact ⟨(key a b hb hp).1, hb.le, (key a b hb hp).2⟩
    · rw [mul_comm, add_comm]
      exact ⟨ha.le, (key b a ha hp).1, (key b a ha hp).2⟩

theorem SmallShell.upper_mem (h : SmallShell P t) (a b : Eˣ) (w : E) :
    (upper a b w).val ∈ matrixTestSet P ↔ ν w ≤ 1 ∧
      ((ν b.val = 1 ∧ a / b ∈ P) ∨ (ν a.val = 1 ∧ b / a ∈ P)) := by
  rw [← h.diagonal]
  have he : (upper a b w).val ∈ ((ν).integer : Set E).matrix ↔
      ν a.val ≤ 1 ∧ ν w ≤ 1 ∧ ν b.val ≤ 1 := by
    change (∀ i j, ν ((upper a b w).val i j) ≤ 1) ↔ _
    simp [Fin.forall_fin_two, and_assoc]
  simp only [matrixTestSet, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, he]
  simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]
  tauto

/-- Ordinary conjugation and twisted conjugation give the same invariance on the test. -/
theorem SmallShell.exists_test [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (h : SmallShell P t) (ho : IsOpen P) (hc : IsCompact P) (z : ℂ) :
    ∃ f : SchwartzBruhat (GeneralLinear 2 E), TriangularValues P z f ∧ CompactInvariant f ∧
      ∀ k ∈ integralGL E 2, ∀ g, f (k⁻¹ * g * k) = f g := by
  have := LocalFieldTopology.generalLinear_t2Space E 2
  obtain ⟨f,hf⟩ := exists_indicator _ ((test_topology P ho hc).1.preimage Units.continuous_val)
    (test_compact P ho hc) z
  refine ⟨f, ?_, ?_, ?_⟩
  · intro a b w
    simp only [hf, Set.mem_preimage, h.upper_mem]
  · intro k hk g
    simp only [hf, Set.mem_preimage, test_twisted hk]
  · intro k hk g
    simp only [hf, Set.mem_preimage, test_conjugate hk]

end Langlands.Endoscopy.Classification.BinaryGL
