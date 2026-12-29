import Langlands.Endoscopy.Classification.LocalPrincipalChamber

/-! # Commutator normalization and orbit comparison in a contracting chamber -/

namespace Langlands.Endoscopy.Classification.PrincipalCuts.Descent
open SimultaneousTransfer MeasureTheory TraceFormula BaseChange
open scoped NNReal ENNReal
universe g b

variable {G : LocalGroup.{g}} {M : LocalGroup.{b}} {θ : MulAut G.X} {τ : MulAut M.X}

private theorem preimage_commutator (P : Descent G θ M τ) (m : M.X)
    (V : OpenSubgroup P.chart.U) (hV : ∀ u ∈ V, P.chart.adU m u ∈ V)
    (hattract : ∀ u, ∃ n : ℕ, (P.chart.adU m)^[n] u ∈ V) :
    (P.chart.adU m ∘ P.chart.commutator m) ⁻¹' (V : Set P.chart.U) = V := by
  ext u
  change P.chart.adU m (P.chart.commutator m u) ∈ V ↔ u ∈ V
  rw [ParabolicChart.commutator, map_mul, ContinuousMulEquiv.apply_symm_apply]
  refine ⟨fun hu => ?_, fun hu => V.mul_mem (V.inv_mem hu) (hV _ hu)⟩
  obtain ⟨n, hn⟩ := hattract u
  suffices ∀ v : P.chart.U, v⁻¹ * P.chart.adU m v ∈ V →
      (P.chart.adU m)^[n] v ∈ V → v ∈ V from this u hu hn
  clear hn
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih =>
    intro v hv h
    have hnext : P.chart.adU m v ∈ V :=
      ih (P.chart.adU m v) (by simpa only [map_mul, map_inv] using hV _ hv) h
    have hmem := V.mul_mem hnext (V.inv_mem hv)
    rw [mul_inv_rev, inv_inv, mul_inv_cancel_left] at hmem
    exact hmem

/-- Contraction determines the commutator Jacobian from the half modulus. -/
theorem Contracts.root_sq_mul {P : Descent G θ M τ} {m : M.X} (hm : P.Contracts m)
    {a : ℝ≥0} (ha : P.chart.Jacobian m a) : P.chart.root m ^ 2 * a = 1 := by
  obtain ⟨V, hcompact, hV, hattract⟩ := hm
  have hvol : (P.chart.du (V : Set P.chart.U)).toNNReal ≠ 0 :=
    (ENNReal.toNNReal_pos (V.isOpen.measure_pos P.chart.du ⟨1, V.one_mem⟩).ne'
      (hcompact.measure_lt_top (μ := P.chart.du)).ne).ne'
  have hcomm := (ha.2 1).1
  rw [show (TwistedSpace.ofAut τ).conj 1 m = m from twistedConj_one τ.toMonoidHom m] at hcomm
  have hc : Continuous (P.chart.commutator m) := by
    unfold ParabolicChart.commutator
    fun_prop
  have hA : Measurable (P.chart.adU m) := (P.chart.adU m).continuous.measurable
  have hmass : ((a : ℝ≥0∞)⁻¹ • (((P.chart.root m : ℝ≥0∞) ^ 2)⁻¹ • P.chart.du)) V =
      P.chart.du V := by
    rw [← P.chart.modulus m, ← Measure.map_smul _ hA.aemeasurable, ← hcomm,
      Measure.map_map hA hc.measurable, Measure.map_apply (hA.comp hc.measurable)
        V.isOpen.measurableSet, preimage_commutator P m V hV hattract]
  have heq := congrArg ENNReal.toNNReal hmass
  simp only [Measure.smul_apply, smul_eq_mul, ENNReal.toNNReal_mul, ENNReal.toNNReal_inv,
    ENNReal.toNNReal_pow, ENNReal.toNNReal_coe, ← mul_assoc] at heq
  apply inv_injective
  rw [mul_inv_rev, inv_one]
  exact mul_right_cancel₀ hvol (heq.trans (one_mul _).symm)

private theorem conj_shift {A : Type*} [Group A] (σ : MulAut A) (z : Subgroup.center A)
    (u p : A) : (TwistedSpace.ofAut σ).conj u (z.val * p) =
      z.val * (TwistedSpace.ofAut σ).conj u p := by
  change u⁻¹ * (z.val * p) * σ u = z.val * (u⁻¹ * p * σ u)
  rw [← mul_assoc u⁻¹, Subgroup.mem_center_iff.mp z.property u⁻¹]
  simp only [mul_assoc]

private theorem map_conj (P : Descent G θ M τ) (u p : M.X) :
    (TwistedSpace.ofAut θ).conj (P.chart.i u) (P.chart.i p) =
      P.chart.i ((TwistedSpace.ofAut τ).conj u p) := by
  rw [← P.inclusion p, ← P.inclusion ((TwistedSpace.ofAut τ).conj u p)]
  simp only [TwistedSpace.conj, P.chart.right, P.chart.left, map_inv]

private theorem chamber_classes {P : Descent G θ M τ} {C : Set M.X} (hc : P.Chamber C)
    (z : Subgroup.center M.X) {x t : G.X} {y m : M.X}
    (ht : (TwistedSpace.ofAut θ).conj t x = P.chart.i (z.val * y))
    (hy : z.val * y ∈ C) (hm : z.val * m ∈ C) :
    (TwistedSpace.ofAut θ).IsConjugate ⊤ x (P.chart.i (z.val * m)) ↔
      (TwistedSpace.ofAut τ).IsConjugate ⊤ y m := by
  constructor
  · rintro ⟨s, -, hs⟩
    have hi : (TwistedSpace.ofAut θ).IsConjugate ⊤ (P.chart.i (z.val * y))
        (P.chart.i (z.val * m)) := by
      refine ⟨t⁻¹ * s, Subgroup.mem_top _, ?_⟩
      rw [← ht, ← TwistedSpace.conj_mul, mul_inv_cancel_left, hs]
    obtain ⟨u, hu, he⟩ := hc.2 _ hy _ hm hi
    rw [conj_shift] at he
    exact ⟨u, hu, mul_left_cancel he⟩
  · rintro ⟨u, -, hu⟩
    refine ⟨t * P.chart.i u, Subgroup.mem_top _, ?_⟩
    rw [TwistedSpace.conj_mul, ht, map_conj, conj_shift, hu]

-- Eliminate the equality of subgroups before comparing their dependent measures.
private theorem equal_subgroup_transport [SecondCountableTopology M.X]
    {A B : Subgroup M.X} (μ : OrbitMeasure M.haar A) (ν : OrbitMeasure M.haar B)
    (h : A = B) (hμ : HEq ν μ) :
    ∃ e : A ≃ₜ* B, (∀ c, (e c).val = c.val) ∧ MeasurePreserving e μ.dh ν.dh := by
  subst B
  have heq := eq_of_heq hμ
  subst ν
  exact ⟨ContinuousMulEquiv.refl A, fun _ => rfl, MeasurePreserving.id _⟩

-- Invert the calibrated map to return to the original ambient representative.
private theorem calibrated_conjugator [SecondCountableTopology G.X] {p q : G.X}
    (μ : OrbitMeasure G.haar (twistedCentralizer θ.toMonoidHom p))
    (ν : OrbitMeasure G.haar (twistedCentralizer θ.toMonoidHom q))
    (h : SameOrbit (L := G) (M := G) (θ := θ) (τ := θ) (δ := p) (γ := q)
      (ContinuousMulEquiv.refl G.X) (fun _ => rfl) μ ν) :
    ∃ t : G.X, (TwistedSpace.ofAut θ).conj t p = q ∧
      ∃ d : (TwistedSpace.ofAut θ).centralizer q ≃ₜ* (TwistedSpace.ofAut θ).centralizer p,
        (∀ c, (d c).val * t = t * c.val) ∧ MeasurePreserving d ν.dh μ.dh := by
  obtain ⟨t, rfl, hc⟩ := h
  let e := ContinuousMulEquiv.refl G.X
  let d := (twistedCentralizerEquiv e θ.toMonoidHom θ.toMonoidHom (fun _ => rfl) p).trans
    (TraceFormula.twistedCentralizerConj θ.toMonoidHom t (e p))
  have := ν.closed.locallyCompactSpace
  have : SecondCountableTopology (twistedCentralizer θ.toMonoidHom
      (twistedConj θ.toMonoidHom t (e p))) :=
    inferInstanceAs (SecondCountableTopology (twistedCentralizer θ.toMonoidHom
      (twistedConj θ.toMonoidHom t (e p)) : Set G.X))
  have hd : MeasurePreserving d μ.dh ν.dh := ⟨d.continuous.measurable, hc.map_eq⟩
  refine ⟨t, rfl, d.symm, ?_, MeasurePreserving.symm d.toHomeomorph.toMeasurableEquiv hd⟩
  intro c
  change t * c.val * t⁻¹ * t = t * c.val
  rw [mul_assoc, inv_mul_cancel, mul_one]

private theorem discriminant_ratio {r a : ℝ≥0} {D E : ℝ} (hn : r ^ 2 * a = 1)
    (he : (D : ℂ) = (E : ℂ) * r * a) : D * (r : ℝ) = E := by
  have hd : D = E * (r : ℝ) * (a : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, Complex.ofReal_mul]
    exact he
  have hr : (r : ℝ) ^ 2 * (a : ℝ) = 1 := by exact_mod_cast hn
  calc
    _ = E * ((r : ℝ) ^ 2 * (a : ℝ)) := by
      rw [hd]
      ring
    _ = E := by rw [hr, mul_one]

/-- Normalization and measured rational class comparison in a common chamber. -/
theorem chamber : ChamberStatement.{g,b} := by
  intro G M θ τ P
  refine ⟨fun _ hm _ ha => Contracts.root_sq_mul hm ha, ?_⟩
  intro C V z h x x' y y' hc hcoset hx hy he hyC
  let _ := x.second
  let _ := y.second
  obtain ⟨t, ht, d, hd, hdμ⟩ := calibrated_conjugator (G := G) (θ := θ)
    (p := x.point) (q := x'.point) x.measure x'.measure hx.2
  obtain ⟨hpoint, ⟨e, heval, heμ⟩, a, ha, hdisc⟩ := he
  have hrep : (TwistedSpace.ofAut θ).conj t x.point = P.chart.i (z.val * y.point) := by
    rw [ht, hpoint, P.inclusion, hy.1]
  constructor
  · intro m hm
    exact chamber_classes hc z hrep (hy.1 ▸ hyC) (hcoset m hm).1
  · rintro ⟨u, hu⟩
    have hr : P.chart.root y'.point = P.chart.root (z.val * h) := by
      rw [← (ha.2 u).2, hy.1, conj_shift]
      exact (hcoset _ hu).2
    refine ⟨?_, t, hrep, ?_⟩
    · rw [hx.1, ← hr, ← hy.2.1]
      exact discriminant_ratio ((hc.1 _ hyC).root_sq_mul ha) hdisc
    · have hZ : (TwistedSpace.ofAut τ).centralizer y.point =
          (TwistedSpace.ofAut τ).centralizer y'.point := by
        rw [hy.1]
        ext c
        change (TwistedSpace.ofAut τ).conj c y.point = y.point ↔
          (TwistedSpace.ofAut τ).conj c (z.val * y.point) = z.val * y.point
        rw [conj_shift, mul_right_inj]
      obtain ⟨s, hs, hsμ⟩ := equal_subgroup_transport (M := M) y.measure y'.measure hZ hy.2.2
      refine ⟨(s.trans e).trans d, ?_, hdμ.comp (heμ.comp hsμ)⟩
      intro c
      rw [ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.trans_apply, hd, heval, hs]

end Langlands.Endoscopy.Classification.PrincipalCuts.Descent
